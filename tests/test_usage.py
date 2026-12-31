"""Usage telemetry: reads are recorded as references, never as text; telemetry can neither change a reply nor touch knowledge."""
import base64
import datetime
import functools
import json
import threading
import time
import uuid

import anyio
import psycopg
import pytest
from mcp.server.auth.provider import AccessToken

from cairn import db, graph, retrieval, server, usage, vectors

KNOWLEDGE = ("kg.event", "kg.change", "kg.fact", "kg.edge", "kg.node", "kg.head", "public.facts")


@pytest.fixture
def who(store, monkeypatch):
    usage.flush()
    me = {"name": "alice"}
    monkeypatch.setattr(server, "get_access_token", lambda: AccessToken(token="t", client_id=me["name"], scopes=["read", "write"]))
    return me


def call(fn, **kw):
    return anyio.run(functools.partial(fn, **kw))


def q(sql, *a):
    with db.connect() as c:
        return c.execute(sql, a).fetchall()


def logged(rid):
    assert usage.flush()
    r = q("SELECT * FROM usage.retrieval WHERE id = %s", rid)
    return (r[0] if r else None), q("SELECT * FROM usage.retrieval_fact WHERE retrieval_id = %s ORDER BY rank", rid)


def last(tool):
    assert usage.flush()
    r = q("SELECT * FROM usage.retrieval WHERE tool = %s ORDER BY at DESC LIMIT 1", tool)[0]
    return r, q("SELECT * FROM usage.retrieval_fact WHERE retrieval_id = %s ORDER BY rank", r["id"])


def fingerprint():
    with db.connect() as c:
        return {t: c.execute(f"SELECT md5(coalesce(string_agg(x::text, '|' ORDER BY x::text), '')) h FROM {t} x").fetchone()["h"] for t in KNOWLEDGE}


def version(fact):
    return q("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id = f.node_id WHERE n.ref = %s", fact)[0]["event_id"]


def seed():
    return graph.commit([
        {"op": "assert", "entity": "project:acme", "key": "ask.prices", "type": "action", "state": "open", "waiting_on": "project", "topic": "prices",
         "value": "Prices for the oak chair", "sources": [{"kind": "email", "ref": "m1@acme.example"}]},
        {"op": "assert", "entity": "project:acme", "key": "send.quote", "type": "action", "state": "done", "waiting_on": "us", "value": "Sent the quote"},
        {"op": "assert", "entity": "project:acme", "key": "terms", "value": "Payment 30% deposit"},
        {"op": "assert", "entity": "project:beta", "key": "terms", "value": "Payment for acme oak copies 50% deposit"},
    ], "alice", task="seed")


# 1, 2: what is logged is exactly what the reply shows; replies are unchanged apart from additive keys
def test_get_state_logs_the_reply_not_the_counted_finished_work(who):
    seed()
    out = call(server.get_state, entity="project:acme")
    rid = out.pop("retrieval_id")
    assert out == db.to_jsonable(retrieval.lean_state("project:acme")) and out["finished_left_out"] == 1
    r, facts = logged(rid)
    assert (r["tool"], r["user_name"], r["ok"], r["scope_requested"], r["scope_resolved"], r["historical"]) == \
        ("get_state", "alice", True, ["project:acme"], ["project:acme"], False)
    full = {x["key"]: x for x in retrieval.get_state("project:acme")}
    assert [f["rev_id"] for f in facts] == [full[k]["id"] for k in ("ask.prices", "terms")]
    nodes = {x["ref"]: x["id"] for x in q("SELECT id, ref FROM kg.node WHERE kind='fact'")}
    assert [f["fact_id"] for f in facts] == [nodes["project:acme/ask.prices"], nodes["project:acme/terms"]]
    assert r["reply_chars"] == len(json.dumps({**out, "retrieval_id": rid}, default=str, ensure_ascii=False)) and r["latency_ms"] >= 0

    full_reply = call(server.get_state, entity="project:acme", view="full")
    assert full_reply == db.to_jsonable(retrieval.get_state("project:acme"))  # a list: unchanged, no id
    r, facts = last("get_state")
    assert len(facts) == 3


def test_unknown_entity_is_logged_without_a_resolved_scope(who):
    with pytest.raises(Exception, match="unknown entity"):  # unknown is an error, never an empty entity
        call(server.get_state, entity="project:nobody")
    r, facts = last("get_state")
    assert r["scope_requested"] == ["project:nobody"] and r["scope_resolved"] is None and not facts and r["ok"] is False


def test_find_facts_lean_and_full_log_revisions_and_scope(who):
    seed()
    for view in ("lean", "full"):
        out = call(server.find_facts, entity="project:acme", entity_prefix="project:", view=view)
        rid = out.pop("retrieval_id")
        page = retrieval.find_facts({"entity": "project:acme", "entity_prefix": "project:"})
        assert out == db.to_jsonable(page if view == "full" else retrieval.lean_page(page))
        r, facts = logged(rid)
        assert r["scope_requested"] == ["project:acme", "prefix:project:"] and r["scope_resolved"] == ["project:acme"]
        assert r["as_of_event"] == page["as_of_event"] and r["query_id"] == r["id"]
        assert [f["rev_id"] for f in facts] == [x["id"] for x in page["results"]] and all(f["current"] for f in facts)
    out = call(server.find_facts, entity_prefix="project:", entities_only=True)
    r, facts = logged(out["retrieval_id"])
    assert not facts and r["scope_resolved"] == ["project:acme", "project:beta"]


def test_a_state_change_keeps_the_logged_revision(who):
    seed()
    rev = retrieval.find_facts({"entity": "project:acme", "key": "ask.prices"})["results"][0]["id"]
    graph.commit([{"op": "set", "fact": "project:acme/ask.prices", "expected_version": version("project:acme/ask.prices"), "topic": "pricing"}], "alice")
    lean = call(server.get_state, entity="project:acme")
    assert {f["key"]: f["version"] for f in lean["facts"]}["ask.prices"] != rev  # lean version is an event, not a revision
    for out in (lean, call(server.find_facts, entity="project:acme", key="ask.prices")):
        assert rev in [f["rev_id"] for f in logged(out["retrieval_id"])[1]]


def test_context_logs_its_snapshot_and_anchor(who):
    seed()
    out = call(server.context, ref="project:acme")
    rid = out.pop("retrieval_id")
    head = q("SELECT event_id FROM kg.head")[0]["event_id"]
    assert out.pop("as_of_event") == head
    ref = retrieval.context("project:acme"); ref.pop("as_of_event")
    assert out == db.to_jsonable(ref)
    r, facts = logged(rid)
    assert r["as_of_event"] == head and r["scope_resolved"] == ["project:acme"] and len(facts) == 3 and all(f["current"] for f in facts)
    out = call(server.context, ref="evidence:email:m1@acme.example")
    r, facts = logged(out["retrieval_id"])
    assert r["scope_requested"] == ["evidence:email:m1@acme.example"] and r["scope_resolved"] is None and len(facts) == 1


def test_context_on_a_retracted_fact_is_historical(who):
    seed()
    graph.commit([{"op": "retract", "fact": "project:acme/terms", "expected_version": version("project:acme/terms"), "reason": "wrong"}], "alice")
    out = call(server.context, ref="project:acme/terms")
    r, facts = logged(out["retrieval_id"])
    assert r["historical"] and [f["current"] for f in facts if f["rank"] == 0] == [False]


# 6, 14, 17: search provenance comes from the search itself
def test_search_logs_routing_apart_from_what_was_returned(who):
    seed()
    out = call(server.search, query="acme oak payment")
    assert isinstance(out, list) and not any("retrieval_id" in x for x in out)
    r, facts = last("search")
    assert r["scope_routed"] == "project:acme" and r["scope_resolved"] == ["project:acme", "project:beta"]
    assert r["vectors_used"] and r["embed_config"] and r["config_version"].startswith(usage.CONFIG_VERSION + "+tune:") and not r["historical"]
    assert {f["rev_id"] for f in facts} == {int(x["ref_id"]) for x in out if x["kind"] == "fact"}
    call(server.search, query="oak", entity="project:")
    assert last("search")[0]["scope_requested"] == ["project:"]


def test_a_message_id_search_is_historical_even_without_hits(who):
    seed()
    call(server.search, query="m1@acme.example", kind="doc")
    r, facts = last("search")
    assert r["historical"] and not facts and r["vectors_used"]


def test_search_records_the_config_of_the_routed_pass(who, monkeypatch):
    seed()
    real, n = vectors.query_vector, {"calls": 0}

    def switching(text, c):
        n["calls"] += 1; cid, v = real(text, c)
        return (cid if n["calls"] == 1 else "other-setup"), v
    monkeypatch.setattr(vectors, "query_vector", switching)
    call(server.search, query="acme oak payment")
    assert last("search")[0]["embed_config"].endswith("|routed:other-setup")


def test_a_historical_search_logs_every_revision(who):
    seed()
    graph.commit([{"op": "revise", "fact": "project:acme/terms", "expected_version": version("project:acme/terms"), "value": "Payment 40% deposit"}], "alice")
    out = call(server.search, query="payment deposit", entity="project:acme", include_history=True, view="full")
    terms = [int(x["ref_id"]) for x in out if x["kind"] == "fact" and x["title"].endswith("terms")]
    r, facts = last("search")
    assert len(terms) == 2 and set(terms) <= {f["rev_id"] for f in facts} and r["historical"]
    assert {f["current"] for f in facts if f["rev_id"] in terms} == {True, False}


# 5, 16: pages of one query are grouped, and a group id cannot be forged
def test_pages_share_the_first_page_id(who):
    seed()
    p1 = call(server.find_facts, entity_prefix="project:", limit=1)
    p2 = call(server.find_facts, entity_prefix="project:", limit=1, cursor=p1["next_cursor"])
    p3 = call(server.find_facts, entity_prefix="project:", limit=1, cursor=p2["next_cursor"])
    assert {logged(p["retrieval_id"])[0]["query_id"] for p in (p1, p2, p3)} == {uuid.UUID(p1["retrieval_id"])}

    def forge(cur, group=None):
        parts = json.loads(base64.urlsafe_b64decode(cur))[:3] + ([group] if group else [])
        return base64.urlsafe_b64encode(json.dumps(parts).encode()).decode()
    legacy = call(server.find_facts, entity_prefix="project:", limit=1, cursor=forge(p1["next_cursor"]))
    assert logged(legacy["retrieval_id"])[0]["query_id"] is None and "retrieval_id" in legacy
    who["name"] = "bob"
    bobs = call(server.find_facts, entity_prefix="project:", limit=1)
    who["name"] = "alice"
    for g in (bobs["retrieval_id"], str(uuid.uuid4()), "not-a-uuid"):
        out = call(server.find_facts, entity_prefix="project:", limit=1, cursor=forge(p1["next_cursor"], g))
        assert logged(out["retrieval_id"])[0]["query_id"] is None
        assert {k: v for k, v in out.items() if k not in ("retrieval_id", "next_cursor")} == \
            {k: v for k, v in p2.items() if k not in ("retrieval_id", "next_cursor")}


def test_a_restart_ends_the_group(who):
    seed()
    p1 = call(server.find_facts, entity_prefix="project:", limit=1)
    graph.commit([{"op": "assert", "entity": "project:acme", "key": "new", "value": "x"}], "alice")
    p2 = call(server.find_facts, entity_prefix="project:", limit=1, cursor=p1["next_cursor"])
    assert p2["restart"] and p2.get("next_cursor") is None
    p3 = call(server.find_facts, entity_prefix="project:", limit=1)
    assert logged(p3["retrieval_id"])[0]["query_id"] == uuid.UUID(p3["retrieval_id"])


# 6, 13: historical reads and read-time `current`
def test_valid_at_logs_current_per_row_as_read(who, monkeypatch):
    soon = (datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(seconds=2)).isoformat()
    graph.commit([{"op": "assert", "entity": "project:acme", "key": "promo", "value": "Promo price", "valid_to": soon},
                  {"op": "assert", "entity": "project:acme", "key": "terms", "value": "Payment 30% deposit"}], "alice")
    gate = threading.Event(); real = usage._write_read
    monkeypatch.setattr(usage, "_write_read", lambda c, r: (gate.wait(10), real(c, r)))
    before = datetime.datetime.now(datetime.timezone.utc)
    live = call(server.find_facts, entity="project:acme")  # both current when read; promo expires before the item is written
    time.sleep(2.5)
    released = datetime.datetime.now(datetime.timezone.utc); gate.set()
    r, facts = logged(live["retrieval_id"])
    assert before <= r["at"] < released - datetime.timedelta(seconds=2)  # the read's time, not the insertion's
    assert [(f["rev_id"], f["current"]) for f in facts] == [(x["id"], True) for x in sorted(retrieval.find_facts({"entity": "project:acme", "valid_at": before.isoformat()})["results"], key=lambda x: x["key"])]
    at = datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(seconds=1)
    past = call(server.find_facts, entity="project:acme", valid_at=at.isoformat())
    r, facts = logged(past["retrieval_id"])
    assert r["historical"] and sorted(f["current"] for f in facts) == [False, True]
    assert logged(live["retrieval_id"])[0]["at"] < r["at"]


# 3, 12: telemetry can fail in every way without touching a reply or a commit
def test_telemetry_failures_never_reach_the_caller(who, monkeypatch):
    seed()
    expect = db.to_jsonable(retrieval.lean_state("project:acme"))
    with db.connect() as c:
        c.execute("DROP TABLE usage.retrieval CASCADE"); c.commit()
    assert {k: v for k, v in call(server.get_state, entity="project:acme").items() if k != "retrieval_id"} == expect
    usage.flush()
    monkeypatch.setattr(server, "_entities", lambda rows: 1 / 0)
    call(server.find_facts, entity="project:acme"); call(server.search, query="oak")
    monkeypatch.setattr(usage, "submit", lambda *a: 1 / 0)
    assert {k: v for k, v in call(server.get_state, entity="project:acme").items() if k != "retrieval_id"} == expect
    call(server.context, ref="project:acme")
    with pytest.raises(Exception, match="unknown node"):
        call(server.context, ref="project:acme/none")
    out = call(server.commit_task, ops=[{"op": "assert", "entity": "project:acme", "key": "k", "value": "v"}], retrieval_ids=[str(uuid.uuid4())])
    assert out["event_id"] and q("SELECT 1 FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref='project:acme/k'")


def test_a_stalled_worker_and_a_full_queue_cost_the_caller_nothing(who, monkeypatch):
    seed()
    calls = [lambda: call(server.get_state, entity="project:acme"), lambda: call(server.find_facts, entity="project:acme"),
             lambda: call(server.context, ref="project:acme"), lambda: call(server.search, query="oak"),
             lambda: call(server.commit_task, ops=[{"op": "assert", "entity": "project:acme", "key": f"k{uuid.uuid4().hex[:6]}", "value": "v"}],
                          retrieval_ids=[str(uuid.uuid4())])]
    base = []
    for f in calls:
        t = time.monotonic(); f(); base.append(time.monotonic() - t)
    usage.flush()
    gate, stalled, real = threading.Event(), threading.Event(), usage._write_read
    monkeypatch.setattr(usage._q, "maxsize", 2)  # the worker keeps reading the same queue
    monkeypatch.setattr(usage, "_write_read", lambda c, r: (stalled.set(), gate.wait(30)))
    calls[0]()
    assert stalled.wait(5)  # the worker now holds an item and waits
    for _ in range(3):
        for f, b in zip(calls, base):
            t = time.monotonic(); f()
            assert time.monotonic() - t < b + 1
    dropped = usage._dropped
    assert dropped >= 10
    monkeypatch.setattr(usage, "_write_read", real); gate.set()
    assert usage.flush()  # everything queued is written before the recovery read
    out = calls[0]()
    assert logged(out["retrieval_id"])[0]
    assert q("SELECT n FROM kg.counter WHERE name = 'usage_dropped'")[0]["n"] >= dropped


def test_a_refused_connection_costs_the_caller_nothing(who, monkeypatch):
    seed()
    expect, real = db.to_jsonable(retrieval.lean_state("project:acme")), usage._connect
    monkeypatch.setattr(usage, "_connect", lambda: psycopg.connect("host=/nonexistent dbname=x", connect_timeout=1))
    out = call(server.get_state, entity="project:acme")
    assert {k: v for k, v in out.items() if k != "retrieval_id"} == expect
    call(server.commit_task, ops=[{"op": "assert", "entity": "project:acme", "key": "k", "value": "v"}], retrieval_ids=[out["retrieval_id"]])
    assert usage.flush()
    monkeypatch.setattr(usage, "_connect", real)
    assert logged(out["retrieval_id"])[0] is None


def test_a_failing_read_start_never_reaches_the_caller(who, monkeypatch):
    seed()
    monkeypatch.setattr(uuid, "uuid4", lambda: 1 / 0)
    out = call(server.get_state, entity="project:acme")
    assert out["retrieval_id"] is None and out["facts"]
    with pytest.raises(Exception, match="unknown node"):
        call(server.context, ref="project:acme/none")


def test_a_locked_table_and_a_failing_fact_row_lose_only_that_item(who):
    seed()
    with psycopg.connect(db.DSN) as lock:
        lock.execute("LOCK TABLE usage.retrieval IN ACCESS EXCLUSIVE MODE")
        t = time.monotonic(); out = call(server.get_state, entity="project:acme")
        assert time.monotonic() - t < 1
        usage.flush()
    assert logged(out["retrieval_id"])[0] is None  # the worker gave up on the lock; the reader never waited
    rid = str(uuid.uuid4())
    usage.submit("read", {"id": rid, "at": datetime.datetime.now(datetime.timezone.utc), "user": "alice", "tool": "get_state", "historical": False,
                          "config_version": "x", "latency_ms": 1, "ok": True, "facts": [(1, None, True)]})  # rank NULL: the fact row fails
    assert logged(rid)[0] is None


# 4: reads write nothing to knowledge, apart from what settle() would record anyway
def test_reads_write_nothing_outside_usage(who):
    seed()
    before = fingerprint()
    call(server.get_state, entity="project:acme"); call(server.find_facts, entity_prefix="project:"); call(server.context, ref="project:acme")
    call(server.search, query="oak payment"); usage.flush()
    assert fingerprint() == before


def test_a_due_boundary_is_settled_the_same_with_or_without_telemetry(who, monkeypatch):
    soon = lambda: (datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(seconds=1)).isoformat()
    graph.commit([{"op": "assert", "entity": "project:acme", "key": "a", "value": "x", "valid_to": soon()}], "alice")
    time.sleep(1.5); n0 = q("SELECT count(*) n FROM kg.event")[0]["n"]
    call(server.get_state, entity="project:acme"); usage.flush()
    with_telemetry = [e["type"] for e in q("SELECT type FROM kg.event WHERE id > %s ORDER BY id", n0)]
    graph.commit([{"op": "assert", "entity": "project:acme", "key": "b", "value": "x", "valid_to": soon()}], "alice")
    time.sleep(1.5); n1 = q("SELECT count(*) n FROM kg.event")[0]["n"]
    monkeypatch.setattr(usage, "submit", lambda *a: None)
    call(server.get_state, entity="project:acme")
    without = [e["type"] for e in q("SELECT type FROM kg.event WHERE id > %s ORDER BY id", n1)]
    assert with_telemetry == without and len(without) == 1


# 7: task links are verified, and a replay adds none
def test_retrieval_ids_link_only_the_callers_reads(who):
    seed()
    mine = call(server.get_state, entity="project:acme")["retrieval_id"]
    who["name"] = "bob"; bobs = call(server.get_state, entity="project:acme")["retrieval_id"]; who["name"] = "alice"
    ops = [{"op": "assert", "entity": "project:acme", "key": "k", "value": "v"}]
    out = call(server.commit_task, ops=ops, idempotency_key="t1", retrieval_ids=[f"urn:uuid:{mine}", bobs, str(uuid.uuid4()), "not-a-uuid"])
    usage.flush()
    links = q("SELECT retrieval_id::text r, event_id FROM usage.retrieval_task")
    assert links == [{"r": mine, "event_id": out["event_id"]}]
    other = call(server.get_state, entity="project:beta")["retrieval_id"]
    again = call(server.commit_task, ops=ops, idempotency_key="t1", retrieval_ids=[other])
    usage.flush()
    assert again["replayed"] and q("SELECT count(*) n FROM usage.retrieval_task")[0]["n"] == 1


# 10: a failed read
def test_a_failed_read_is_logged_without_facts(who):
    with pytest.raises(Exception, match="unknown node"):
        call(server.context, ref="project:acme/none")
    r, facts = last("context")
    assert not r["ok"] and r["error"] and not facts and r["scope_requested"] == ["project:acme/none"]


# 8, 15: retention
def test_expiry_deletes_old_reads_with_their_rows_oldest_first(who):
    seed()
    knowledge = fingerprint()
    with db.connect() as c:
        c.execute("""INSERT INTO usage.retrieval (id, at, user_name, tool, historical, config_version, latency_ms, ok)
                     SELECT gen_random_uuid(), now() - interval '100 days' + g * interval '1 second', 'u', 'get_state', false, 'x', 1, true
                     FROM generate_series(1, 2500) g""")
        old = c.execute("SELECT id FROM usage.retrieval ORDER BY at LIMIT 1").fetchone()["id"]
        c.execute("INSERT INTO usage.retrieval_fact VALUES (%s, 1, NULL, 0, true, false)", (old,))
        c.execute("INSERT INTO usage.retrieval_task (retrieval_id, event_id, at) VALUES (%s, 1, now())", (old,))  # a young link to an old read
        c.execute("INSERT INTO usage.retrieval_feedback (retrieval_id, rev_id, kind, user_name, via) VALUES (%s, 1, 'needed', 'u', 'review')", (old,))
        c.commit()
    keep = call(server.get_state, entity="project:acme")["retrieval_id"]; usage.flush()
    assert usage.expire(90, batch=1000, batches=1) == 1000
    assert not q("SELECT 1 FROM usage.retrieval_task") and not q("SELECT 1 FROM usage.retrieval_feedback")
    assert not q("SELECT 1 FROM usage.retrieval_fact WHERE retrieval_id = %s", old)
    assert usage.expire(90, batch=1000, batches=1) == 1000 and usage.expire(90, batch=1000, batches=1) == 500
    assert [r["id"] for r in q("SELECT id::text FROM usage.retrieval")] == [keep] and fingerprint() == knowledge


def test_expiry_gives_up_quickly_on_a_lock_and_bad_settings_fall_back(who, monkeypatch):
    with psycopg.connect(db.DSN) as lock:
        lock.execute("LOCK TABLE usage.retrieval IN ACCESS EXCLUSIVE MODE")
        t = time.monotonic()
        with pytest.raises(psycopg.Error):
            usage.expire(90)
        assert time.monotonic() - t < 5
    for v, d in (("30", 30), ("0", 90), ("-5", 90), ("abc", 90), ("", 90)):
        monkeypatch.setenv("CAIRN_USAGE_RETENTION_DAYS", v)
        assert usage.retention_days() == d


# 9: upgrade of a populated store, and the monitor role cannot read usage
def test_upgrade_keeps_knowledge_and_the_monitor_role_cannot_read_usage(who, monkeypatch):
    seed()
    with db.connect() as c:
        c.execute("DROP SCHEMA usage CASCADE"); c.commit()
    assert not q("SELECT 1 FROM pg_namespace WHERE nspname = 'usage'")
    before = fingerprint()
    db.migrate(); db.migrate()
    assert fingerprint() == before and q("SELECT 1 FROM pg_namespace WHERE nspname = 'usage'")
    monkeypatch.setenv("CAIRN_MONITOR_PASSWORD", "x"); db.ensure_monitor_role()
    with db.connect() as c:
        c.autocommit = True; c.execute("SET ROLE cairn_monitor")
        c.execute("SELECT * FROM mon.metric").fetchall()
        for t in ("retrieval", "retrieval_fact", "retrieval_task", "retrieval_feedback"):
            with pytest.raises(psycopg.errors.InsufficientPrivilege):
                c.execute(f"SELECT * FROM usage.{t}")


# 11: a revision between the read and the log
def test_a_revision_before_the_log_keeps_what_the_reply_showed(who, monkeypatch):
    seed()
    gate = threading.Event(); real = usage._write_read
    monkeypatch.setattr(usage, "_write_read", lambda c, r: (gate.wait(10), real(c, r)))
    out = call(server.get_state, entity="project:acme")
    shown = {f["key"]: f for f in retrieval.get_state("project:acme")}["terms"]["id"]
    graph.commit([{"op": "revise", "fact": "project:acme/terms", "expected_version": version("project:acme/terms"), "value": "Payment 40% deposit"}], "alice")
    gate.set()
    node = q("SELECT id FROM kg.node WHERE ref = 'project:acme/terms'")[0]["id"]
    assert {(f["rev_id"], f["fact_id"]) for f in logged(out["retrieval_id"])[1]} >= {(shown, node)}


def test_a_failing_expiry_does_not_stop_a_housekeeping_pass(who, monkeypatch):
    ran, sleeps = [], {"n": 0}

    def sleep(_):
        sleeps["n"] += 1
        if sleeps["n"] >= 1:
            raise KeyboardInterrupt  # end the endless loop after one pass
    monkeypatch.setattr(time, "sleep", sleep)
    monkeypatch.setattr(graph, "expire_due", lambda: ran.append("expire_due"))
    monkeypatch.setattr(retrieval, "check_consistency", lambda: ran.append("check") or {})
    monkeypatch.setattr(usage, "expire", lambda days: 1 / 0)
    monkeypatch.setattr(vectors, "fill_pending", lambda: ran.append("fill_pending"))
    monkeypatch.setattr(server, "_first_index", lambda: None)
    with pytest.raises(KeyboardInterrupt):
        server._housekeeping()
    assert ran == ["expire_due", "check", "fill_pending"]


def test_context_and_search_keep_what_they_saw_while_queued(who, monkeypatch):
    soon = (datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(seconds=2)).isoformat()
    graph.commit([{"op": "assert", "entity": "project:acme", "key": "promo", "value": "Promo oak price", "valid_to": soon}], "alice")
    gate, real, ctx_sql = threading.Event(), usage._write_read, retrieval.context
    monkeypatch.setattr(usage, "_write_read", lambda c, r: (gate.wait(10), real(c, r)))
    # promo expires after context's SQL selected it and before the server prepares the telemetry item
    monkeypatch.setattr(retrieval, "context", lambda *a, **kw: (ctx_sql(*a, **kw), time.sleep(2.5))[0])
    ctx = call(server.context, ref="project:acme")
    assert q("SELECT 1 FROM kg.fact WHERE valid_to <= now()")  # the boundary has passed
    call(server.search, query="promo oak", entity="project:acme")
    # another embedding setup becomes active before either item is written
    monkeypatch.setattr(vectors, "active", lambda c: "another-setup")
    gate.set()
    r, facts = logged(ctx["retrieval_id"])
    assert len(facts) == 1 and facts[0]["current"] and not r["historical"]
    s, _ = last("search")
    assert s["embed_config"] and s["embed_config"] != "another-setup"


# confirmed-needed feedback: explicit, attributed, deduplicated, never inferred
def test_cited_facts_become_needed_feedback_for_the_reads_that_returned_them(who):
    seed()
    state = call(server.get_state, entity="project:acme")["retrieval_id"]
    page = call(server.find_facts, entity="project:acme", key="terms")["retrieval_id"]
    who["name"] = "bob"; bobs = call(server.get_state, entity="project:acme")["retrieval_id"]; who["name"] = "alice"
    revs = {x["key"]: x["id"] for x in retrieval.get_state("project:acme")}
    ops = [{"op": "assert", "entity": "project:acme", "key": "k", "value": "v"}]
    out = call(server.commit_task, ops=ops, idempotency_key="c1", retrieval_ids=[state, page, bobs],
               cited=["project:acme/terms", "project:acme/send.quote", "project:beta/terms", 7])
    usage.flush()
    rows = q("SELECT retrieval_id::text r, rev_id, kind, via, user_name, event_id FROM usage.retrieval_feedback ORDER BY 1")
    # terms: returned by both of alice's reads. send.quote was only counted (finished), project:beta/terms never returned, bob's read is not hers.
    assert sorted((r["r"], r["rev_id"]) for r in rows) == sorted([(state, revs["terms"]), (page, revs["terms"])])
    assert {(r["kind"], r["via"], r["user_name"], r["event_id"]) for r in rows} == {("needed", "tool", "alice", out["event_id"])}
    # a replay citing another fact the reads returned (ask.prices) adds nothing, even after terms got a new revision
    graph.commit([{"op": "revise", "fact": "project:acme/terms", "value": "Payment 40% deposit", "expected_version": version("project:acme/terms")}], "alice")
    call(server.commit_task, ops=ops, idempotency_key="c1", retrieval_ids=[state, page], cited=["project:acme/terms", "project:acme/ask.prices"])
    usage.flush()
    assert q("SELECT count(*) n FROM usage.retrieval_feedback")[0]["n"] == 2
    # a new task citing terms after its revision: feedback carries the revision each read returned, not the current one
    out2 = call(server.commit_task, ops=[{"op": "assert", "entity": "project:acme", "key": "k2", "value": "v"}], retrieval_ids=[state], cited=["project:acme/terms"])
    usage.flush()
    assert [r["rev_id"] for r in q("SELECT rev_id FROM usage.retrieval_feedback WHERE event_id = %s", out2["event_id"])] == [revs["terms"]]
    assert retrieval.get_state("project:acme") and revs["terms"] not in {x["id"] for x in retrieval.get_state("project:acme")}
    with db.connect() as c:  # the same report written twice is stored once
        c.execute("""INSERT INTO usage.retrieval_feedback (retrieval_id, rev_id, kind, user_name, via, event_id)
                     VALUES (%s, %s, 'needed', 'alice', 'tool', %s) ON CONFLICT DO NOTHING""", (state, revs["terms"], out["event_id"])); c.commit()
    assert q("SELECT count(*) n FROM usage.retrieval_feedback")[0]["n"] == 3


def test_without_citations_nothing_is_inferred_and_a_failure_keeps_the_commit(who, monkeypatch):
    seed()
    rid = call(server.get_state, entity="project:acme")["retrieval_id"]
    call(server.commit_task, ops=[{"op": "assert", "entity": "project:acme", "key": "a", "value": "v"}], retrieval_ids=[rid])
    usage.flush()
    assert q("SELECT count(*) n FROM usage.retrieval_task")[0]["n"] == 1 and not q("SELECT 1 FROM usage.retrieval_feedback")
    monkeypatch.setattr(usage, "_write_link", lambda c, link: 1 / 0)
    out = call(server.commit_task, ops=[{"op": "assert", "entity": "project:acme", "key": "b", "value": "v"}], retrieval_ids=[rid], cited=["project:acme/terms"])
    usage.flush()
    assert out["event_id"] and q("SELECT 1 FROM kg.node WHERE ref = 'project:acme/b'") and not q("SELECT 1 FROM usage.retrieval_feedback")
    assert call(server.commit_task, ops=[{"op": "assert", "entity": "project:acme", "key": "c", "value": "v"}], cited=["project:acme/terms"])["event_id"]


def test_producers_never_start_the_worker_or_log(who, monkeypatch):
    started = []
    monkeypatch.setattr(usage.threading, "Thread", lambda *a, **kw: started.append(1))
    monkeypatch.setattr(usage, "_worker", None)
    before = usage._dropped
    usage.submit("read", {"id": str(uuid.uuid4())})
    assert usage._dropped == before + 1 and not started
    monkeypatch.setattr(usage.log, "warning", lambda *a, **kw: started.append("log"))
    usage.failed("get_state", ZeroDivisionError("x"))
    assert usage._failures >= 1 and not started


def test_flush_keeps_one_deadline(who, monkeypatch):
    first, second, stalled = threading.Event(), threading.Event(), threading.Event()
    gates = iter([first, second])
    monkeypatch.setattr(usage._q, "maxsize", 1)
    monkeypatch.setattr(usage, "_write_read", lambda c, r: (stalled.set(), next(gates).wait(30)))
    usage.submit("read", {"id": str(uuid.uuid4())}); assert stalled.wait(10)
    usage.submit("read", {"id": str(uuid.uuid4())})  # fills the queue
    threading.Timer(0.7, first.set).start()  # room for the marker after 0.7 s; the next item stalls again
    t = time.monotonic()
    assert usage.flush(1) is False
    assert time.monotonic() - t < 1.3  # one deadline: not 0.7 s waiting for room plus a full second for the marker
    second.set()
