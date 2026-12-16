"""Behaviour of the knowledge graph. Every test also replays its history and compares it with current state (see conftest.store)."""
import datetime as dt
import threading

import psycopg
import pytest

from cairn import db, graph, retrieval, vectors
from cairn.db import Conflict
from cairn.graph import Invalid

A = "org:acme"
MAIL = [{"kind": "email", "ref": "<m1@acme.example>"}]


def add(key, value="text", entity=A, **kw):
    r = graph.commit([{"op": "assert", "entity": entity, "key": key, "value": value, **kw}], "alice")
    return r["event_id"]


def ask(key, topic, who="them", entity=A, **kw):
    return add(key, f"{entity} {topic}", entity, type="action", topic=topic, waiting_on=who, **kw)


def facts(entity=A):
    return {f["key"]: f for f in retrieval.get_state(entity)}


def ver(key, entity=A):
    return facts(entity)[key]["version"]


def n(sql, *p):
    with db.connect() as c:
        return next(iter(c.execute(sql, p).fetchone().values()))


# ---------- facts and revisions
def test_updating_one_fact_preserves_all_others(store):
    for k in "abc":
        add(k, f"value {k}")
    before = facts()
    r = graph.commit([{"op": "revise", "fact": f"{A}/b", "expected_version": ver("b"), "value": "new b"}], "bob")
    after = facts()
    assert after["a"] == before["a"] and after["c"] == before["c"]
    assert after["b"]["value"] == "new b" and after["b"]["supersedes_id"] == before["b"]["id"]
    assert n("SELECT count(*) FROM facts") == 4 and len(retrieval.events(since_event=r["previous_event_id"])["events"][0]["changes"]) == 1


def test_history_keeps_every_revision(store):
    add("a", "one")
    for v in ("two", "three"):
        graph.commit([{"op": "revise", "fact": f"{A}/a", "expected_version": ver("a"), "value": v}], "u")
    assert [h["value"] for h in db.history(A, "a")] == ["three", "two", "one"]


def test_history_cannot_be_rewritten(store):
    add("a")
    for sql in ("UPDATE facts SET value='x'", "DELETE FROM facts", "UPDATE kg.event SET type='x'", "DELETE FROM kg.change"):
        with db.connect() as c, pytest.raises(psycopg.errors.RaiseException, match="append-only"):
            c.execute(sql)


def test_current_state_needs_no_history(store):
    """Current reads give the same answer when all superseded rows and the whole event log are unreadable."""
    add("a", "old"); graph.commit([{"op": "revise", "fact": f"{A}/a", "expected_version": ver("a"), "value": "now"}], "u"); ask("ask.x", "budget")
    with db.connect() as c:
        c.execute("CREATE ROLE cairn_test_reader") if not c.execute("SELECT 1 FROM pg_roles WHERE rolname='cairn_test_reader'").fetchone() else None
        c.execute("ALTER TABLE facts ENABLE ROW LEVEL SECURITY"); c.execute("CREATE POLICY p ON facts TO cairn_test_reader USING (id IN (SELECT rev_id FROM kg.fact))")
        c.execute("GRANT USAGE ON SCHEMA kg TO cairn_test_reader"); c.execute("GRANT SELECT ON facts, kg.fact, kg.node, kg.current TO cairn_test_reader")
        c.commit(); c.execute("SET ROLE cairn_test_reader")
        rows = c.execute("SELECT r.value FROM kg.current f JOIN facts r ON r.id=f.rev_id ORDER BY 1").fetchall()
        assert [r["value"] for r in rows] == ["now", "org:acme budget"]
        with pytest.raises(psycopg.errors.InsufficientPrivilege):
            c.execute("SELECT * FROM kg.event")


def test_unchanged_value_makes_no_revision_and_no_embedding(store, embed):
    add("a", "same"); done = embed.texts
    r = graph.commit([{"op": "revise", "fact": f"{A}/a", "expected_version": ver("a"), "value": "same", "sources": MAIL}], "u")
    assert r["results"][0]["unchanged"] and n("SELECT count(*) FROM facts") == 1 and embed.texts == done
    assert retrieval.find_facts({"source": "m1@acme.example"})["total"] == 1


def test_typed_facts_must_be_atomic(store):
    for bad in ("x" * 601, "asks:\n- budget\n- access", "now this.\n\nEarlier: that"):
        with pytest.raises(Invalid, match="one thing"):
            add("ask", bad, type="action")
    add("legacy", "a\n- b\n- c")  # a note may hold free text
    with pytest.raises(Invalid):  # and cannot simply be relabelled with new text
        graph.commit([{"op": "revise", "fact": f"{A}/legacy", "expected_version": ver("legacy"), "type": "decision", "value": "a\n- b\n- c"}], "u")


def test_retract_then_establish_again(store):
    add("a", "wrong"); graph.commit([{"op": "retract", "fact": f"{A}/a", "expected_version": ver("a"), "reason": "typo"}], "u")
    assert "a" not in facts() and db.history(A, "a")
    add("a", "right")
    assert facts()["a"]["value"] == "right" and [h["value"] for h in db.history(A, "a")] == ["right", "wrong"]


def test_expiry(store):
    soon = dt.datetime.now(dt.timezone.utc) + dt.timedelta(milliseconds=400)
    add("estimate", "USD 10", valid_to=soon.isoformat()); add("plan", "plan at USD 10", type="conclusion", depends_on=[f"{A}/estimate"])
    assert facts()["plan"]["truth"] == "recorded"
    threading.Event().wait(.6)
    assert "estimate" not in facts()                      # excluded the moment it ends, before any job runs
    assert retrieval.events()["events"][0]["type"] == "expiry" and graph.expire_due() is None  # the read itself recorded it
    assert facts()["plan"]["truth"] == "needs_verification"


def test_late_information_does_not_replace_newer(store):
    add("cost", "USD 12", occurred_at="2026-12-10")
    r = graph.commit([{"op": "revise", "fact": f"{A}/cost", "expected_version": ver("cost"), "value": "USD 9", "occurred_at": "2026-12-01", "sources": MAIL}], "u")
    assert r["results"][0]["late"] and facts()["cost"]["value"] == "USD 12" and len(facts()) == 1
    ctx = retrieval.context(f"fact:{A}/cost", include_history=True)
    assert any(x.get("value") == "USD 9" and x["invalid"] == "late" for x in ctx["nodes"])


def test_recorded_is_not_verified(store):
    add("a"); assert facts()["a"]["verified_at"] is None
    with pytest.raises(Invalid, match="sources"):
        graph.commit([{"op": "verify", "fact": f"{A}/a", "expected_version": ver("a")}], "u")
    graph.commit([{"op": "verify", "fact": f"{A}/a", "expected_version": ver("a"), "sources": MAIL}], "carol")
    assert facts()["a"]["verified_by"] == "carol" and retrieval.find_facts({"unverified_since": "2020-01-01"})["total"] == 0
    graph.commit([{"op": "revise", "fact": f"{A}/a", "expected_version": ver("a"), "value": "changed"}], "u")
    assert facts()["a"]["verified_at"] is None          # a new text was not checked yet


# ---------- actions
def test_evidence_resolves_one_request_and_rewrites_nothing(store, embed):
    ask("ask.budget", "budget"); ask("ask.access", "access"); ask("reply.plan", "schedule", "us"); add("profile", "makes maps")
    revs, texts, before = n("SELECT count(*) FROM facts"), embed.texts, facts()
    graph.commit([{"op": "set", "fact": f"{A}/ask.access", "expected_version": ver("ask.access"), "state": "done", "sources": MAIL}], "u", task="t1")
    after = facts()
    assert n("SELECT count(*) FROM facts") == revs and embed.texts == texts
    assert after["ask.access"]["state"] == "done" and all(after[k] == before[k] for k in after if k != "ask.access")
    assert {f["key"] for f in retrieval.find_facts({"state": "open", "type": "action"})["results"]} == {"ask.budget", "reply.plan"}
    links = retrieval.context(f"fact:{A}/ask.access")["relationships"]
    assert {"src": "evidence:email:m1@acme.example", "rel": "RESOLVES", "dst": f"fact:{A}/ask.access"} in links


def test_state_rules(store):
    with pytest.raises(Invalid):
        add("a", state="open")
    with pytest.raises(Invalid):
        add("a", type="action", state="finished")


# ---------- dependencies
def test_dependents_are_flagged_and_others_are_not(store):
    add("cert", "certified", type="attribute"); add("other", "x", type="attribute")
    add("sell", "can be released", type="conclusion", depends_on=[f"{A}/cert"]); add("plan", "release in January", type="decision", depends_on=[f"{A}/sell"])
    add("free", "unrelated", type="conclusion", depends_on=[f"{A}/other"])
    r = graph.commit([{"op": "revise", "fact": f"{A}/cert", "expected_version": ver("cert"), "value": "certificate withdrawn"}], "u")
    f = facts()
    assert (f["sell"]["truth"], f["plan"]["truth"], f["free"]["truth"], f["other"]["truth"]) == ("needs_verification", "needs_verification", "recorded", "recorded")
    assert [a["fact"] for a in r["affected"]] == [f"{A}/plan", f"{A}/sell"] and f["sell"]["value"] == "can be released"


def test_restating_a_conclusion_in_the_same_change_set(store):
    add("cert", "yes"); add("sell", "ok", type="conclusion", depends_on=[f"{A}/cert"])
    graph.commit([{"op": "revise", "fact": f"{A}/cert", "expected_version": ver("cert"), "value": "no"},
                  {"op": "revise", "fact": f"{A}/sell", "expected_version": ver("sell"), "value": "not ok"}], "u")
    assert facts()["sell"]["truth"] == "recorded"
    graph.commit([{"op": "revise", "fact": f"{A}/cert", "expected_version": ver("cert"), "value": "yes again"},
                  {"op": "set", "fact": f"{A}/sell", "expected_version": ver("sell"), "topic": "release"}], "u")
    assert facts()["sell"]["truth"] == "needs_verification"  # touching a label is not a restatement


def test_rule_conclusions_are_recomputed(store):
    ask("p", "budget"); ask("i", "access")
    add("ready", "pending", type="conclusion", rule="all_closed", depends_on=[f"{A}/p", f"{A}/i"])
    assert facts()["ready"]["data"] == {"result": False, "open": [f"{A}/i", f"{A}/p"]}
    for k in "pi":
        graph.commit([{"op": "set", "fact": f"{A}/{k}", "expected_version": ver(k), "state": "done"}], "u")
    assert facts()["ready"]["data"]["result"] is True and facts()["ready"]["recorded_by"] == "cairn:rule"
    graph.commit([{"op": "set", "fact": f"{A}/p", "expected_version": ver("p"), "state": "open"}], "u")
    assert facts()["ready"]["data"] == {"result": False, "open": [f"{A}/p"]}


def test_unknown_is_not_false(store):
    add("ready", "pending", type="conclusion", rule="all_closed", depends_on=[]); add("x", "no state")
    graph.commit([{"op": "link", "src": f"fact:{A}/ready", "rel": "DEPENDS_ON", "dst": f"fact:{A}/x"}], "u")
    assert facts()["ready"]["truth"] == "needs_verification"


def test_cycles_are_refused(store):
    for k in "abc":
        add(k)
    L = lambda s, d: {"op": "link", "src": f"fact:{A}/{s}", "rel": "DEPENDS_ON", "dst": f"fact:{A}/{d}"}
    graph.commit([L("a", "b"), L("b", "c")], "u")
    with pytest.raises(Invalid, match="cycle"):
        graph.commit([L("c", "a")], "u")
    with pytest.raises(Invalid, match="itself"):
        graph.commit([L("a", "a")], "u")


def test_too_many_dependents_is_refused_not_truncated(store, monkeypatch):
    add("root")
    for i in range(6):
        add(f"d{i}", type="conclusion", depends_on=[f"{A}/root"])
    monkeypatch.setattr(graph, "MAX_AFFECTED", 5)
    with pytest.raises(Invalid, match="nothing was written"):
        graph.commit([{"op": "revise", "fact": f"{A}/root", "expected_version": ver("root"), "value": "new"}], "u")
    assert facts()["root"]["value"] == "text" and all(f["truth"] == "recorded" for f in facts().values())


def test_conflicting_evidence_stays_visible(store):
    add("cost.sheet", "USD 43.30"); add("cost.mail", "USD 38.30"); add("estimate", "estimate at 43.30", type="conclusion", depends_on=[f"{A}/cost.sheet"])
    graph.commit([{"op": "contradict", "a": f"{A}/cost.sheet", "b": f"{A}/cost.mail", "reason": "two figures"}], "u")
    f = facts()
    assert f["cost.sheet"]["truth"] == f["cost.mail"]["truth"] == "contradicted" and f["estimate"]["truth"] == "needs_verification"
    with pytest.raises(Invalid, match="contradicted"):
        graph.commit([{"op": "verify", "fact": f"{A}/cost.sheet", "expected_version": ver("cost.sheet"), "sources": MAIL}], "u")
    graph.commit([{"op": "retract", "fact": f"{A}/cost.mail", "expected_version": ver("cost.mail"), "reason": "old sheet", "sources": MAIL}], "u")
    assert facts()["cost.sheet"]["truth"] == "needs_verification"  # surviving is not the same as verified
    graph.commit([{"op": "verify", "fact": f"{A}/cost.sheet", "expected_version": ver("cost.sheet"), "sources": MAIL}], "u")
    assert facts()["cost.sheet"]["truth"] == "recorded"


# ---------- relationships
def test_relationships_are_typed_and_temporal(store):
    add("a"); add("b")
    with pytest.raises(Invalid, match="unknown relationship"):
        graph.commit([{"op": "link", "src": f"fact:{A}/a", "rel": "LIKES", "dst": f"fact:{A}/b"}], "u")
    with pytest.raises(Invalid, match="cannot go from"):
        graph.commit([{"op": "link", "src": f"entity:{A}", "rel": "DEPENDS_ON", "dst": f"fact:{A}/b"}], "u")
    op = {"op": "link", "src": f"fact:{A}/a", "rel": "BLOCKS", "dst": f"fact:{A}/b"}
    graph.commit([op], "u"); assert graph.commit([op], "u")["results"][0]["existing"]
    rel = lambda **k: [r for r in retrieval.context(f"fact:{A}/a", **k)["relationships"] if r["rel"] == "BLOCKS"]
    assert len(rel()) == 1
    graph.commit([{**op, "op": "unlink"}], "u"); assert not rel() and len(rel(include_history=True)) == 1
    graph.commit([op], "u"); assert len(rel()) == 1 and n("SELECT count(*) FROM kg.edge WHERE rel='BLOCKS'") == 2
    graph.commit([{"op": "link", "src": f"fact:{A}/b", "rel": "RELATED_TO", "dst": f"fact:{A}/a", "valid_to": "2020-01-01"}], "u")
    assert not [r for r in retrieval.context(f"fact:{A}/a")["relationships"] if r["rel"] == "RELATED_TO"]  # no longer holds
    graph.expire_due(); assert n("SELECT count(*) FROM kg.edge WHERE rel='RELATED_TO' AND closed_by IS NOT NULL") == 1


def test_context_is_bounded_and_says_so(store):
    for i in range(30):
        add(f"k{i:02}", "v" * 100, sources=[{"kind": "user", "ref": "same instruction"}])
    add("other", entity="org:far", sources=[{"kind": "user", "ref": "same instruction"}])
    r = retrieval.context(f"entity:{A}", max_nodes=10); assert len(r["nodes"]) == 10 and r["omitted_nodes"] == 21 and not r["complete"]
    r = retrieval.context(f"entity:{A}", max_chars=250); assert r["texts_cut"] and sum(len(x.get("value", "")) for x in r["nodes"]) == 250
    r = retrieval.context(f"entity:{A}", depth=3, hub_limit=20, max_nodes=200)
    assert r["hubs_not_expanded"] == ["evidence:user:same instruction"] and not any("far" in x["ref"] for x in r["nodes"])
    r = retrieval.context(f"entity:{A}", relations=["BLOCKS"]); assert len(r["nodes"]) == 1 and r["complete"]


def test_context_multi_hop(store):
    add("ask", type="action", topic="budget", sources=MAIL); add("estimate", type="conclusion", depends_on=[f"{A}/ask"], entity="group:10")
    r = retrieval.context("evidence:email:m1@acme.example", depth=2)
    assert {x["ref"]: x["distance"] for x in r["nodes"]}["group:10/estimate"] == 2


# ---------- filters
def test_filters_are_complete_and_stable(store):
    for i in range(57):
        ask("ask.budget", "budget", "them" if i % 3 else "us", entity=f"org:v{i:03}")
    want = {f"org:v{i:03}" for i in range(57) if i % 3}
    got, cur, pages = [], None, 0
    while True:
        r = retrieval.find_facts({"type": "action", "state": "open", "waiting_on": "Them"}, limit=10, cursor=cur)
        assert r["total"] == 38 and (r["complete"] is False); got += [x["entity"] for x in r["results"]]; pages += 1; cur = r["next_cursor"]
        if not cur:
            break
    assert pages == 4 and len(got) == 38 and set(got) == want and got == sorted(got) and r["last_page"]
    r = retrieval.find_facts({"topic": "budget", "waiting_on": "them"}, entities_only=True); assert r["complete"] and {x["entity"] for x in r["results"]} == want
    with pytest.raises(Invalid, match="different query"):
        retrieval.find_facts({"topic": "x"}, cursor=retrieval.find_facts({"topic": "budget"}, limit=1)["next_cursor"])
    with pytest.raises(Invalid, match="unknown filters"):
        retrieval.find_facts({"mood": "x"})


def test_paging_reports_a_concurrent_change(store):
    for i in range(4):
        add(f"k{i}")
    r = retrieval.find_facts({}, limit=2); add("k9")
    assert retrieval.find_facts({}, limit=9, cursor=r["next_cursor"])["changed_since_first_page"]


def test_filters_work_without_embeddings(store, embed):
    embed.up = False
    r = graph.commit([{"op": "assert", "entity": A, "key": "ask", "value": "access of ABC-4821", "type": "action", "topic": "access", "due_on": "2026-12-20"}], "u")
    assert r["indexing"] == "pending" and retrieval.find_facts({"due_before": "2026-12-21"})["total"] == 1
    s = retrieval.search("ABC-4821"); assert s[0]["matched"] == ["code", "words"]
    embed.up = True; assert vectors.fill_pending() == 1 and vectors.fill_pending() == 0
    assert "meaning" in retrieval.search("access")[0]["matched"] and n("SELECT count(*) FROM kg.passage WHERE input_hash IS NULL") == 0


# ---------- atomicity, idempotency, concurrency
def test_failed_change_set_leaves_no_trace(store):
    add("a"); ask("p", "budget")
    tables = ["facts", "episodes", "kg.node", "kg.fact", "kg.edge", "kg.event", "kg.change", "kg.support", "kg.document", "kg.passage", "kg.head"]
    snap = lambda: [n(f"SELECT coalesce(md5(string_agg(t::text, '|' ORDER BY t::text)), '') FROM {t} t") for t in tables]
    before = snap()
    with pytest.raises(Conflict):
        graph.commit([{"op": "assert", "entity": A, "key": "new", "value": "x", "sources": MAIL}, {"op": "set", "fact": f"{A}/p", "expected_version": ver("p"), "state": "done", "sources": MAIL},
                      {"op": "episode", "task": "t", "summary": "s", "entities": [A]}, {"op": "document", "ref": "d1", "kind": "doc", "title": "t", "content": "c"},
                      {"op": "link", "src": f"fact:{A}/a", "rel": "BLOCKS", "dst": f"fact:{A}/p"}, {"op": "revise", "fact": f"{A}/a", "expected_version": 999, "value": "stale"}], "u")
    assert snap() == before


def test_replay_does_not_duplicate(store, embed):
    ops = [{"op": "assert", "entity": A, "key": "a", "value": "x", "sources": MAIL}, {"op": "episode", "task": "t", "summary": "s"}]
    r1 = graph.commit(ops, "u", idempotency_key="k1"); texts = embed.texts
    r2 = graph.commit(ops, "u", idempotency_key="k1")
    assert r2["replayed"] and r2["event_id"] == r1["event_id"] and embed.texts == texts
    assert (n("SELECT count(*) FROM facts"), n("SELECT count(*) FROM episodes"), n("SELECT count(*) FROM kg.event")) == (1, 1, 1)
    with pytest.raises(Conflict, match="different change set"):
        graph.commit(ops[:1], "u", idempotency_key="k1")


def _race(workers, fn):
    errs, gate = [], threading.Barrier(workers)

    def run(i):
        gate.wait()
        try:
            fn(i)
        except Exception as e:
            errs.append(e)
    t = [threading.Thread(target=run, args=(i,)) for i in range(workers)]; [x.start() for x in t]; [x.join() for x in t]
    return errs


def test_concurrent_creation_of_one_fact_has_one_winner(store):
    for j in range(10):
        errs = _race(8, lambda i: add("same", f"from {i}", entity=f"org:r{j}"))
        assert len(errs) == 7 and all(isinstance(e, Conflict) for e in errs) and n("SELECT count(*) FROM kg.node WHERE ref=%s", f"org:r{j}/same") == 1


def test_concurrent_updates_lose_nothing(store):
    """8 writers x 25 increments. A conflict is explicit and retryable."""
    add("ctr", "0")

    def work(i):
        for _ in range(25):
            while True:
                f = facts()["ctr"]
                try:
                    graph.commit([{"op": "revise", "fact": f"{A}/ctr", "expected_version": f["version"], "value": str(int(f["value"]) + 1)}], f"w{i}"); break
                except Conflict:
                    pass
    assert not _race(8, work)
    assert facts()["ctr"]["value"] == "200" and len(db.history(A, "ctr", 500)) == 201
    assert n("SELECT count(*) FROM kg.event e WHERE id > 1 AND prev_id <> id - 1") == 0 and n("SELECT max(id) FROM kg.event") == 201


def test_concurrent_independent_writers_all_succeed(store):
    assert not _race(8, lambda i: [add(f"k{j}", entity=f"org:w{i}") for j in range(10)]) and n("SELECT count(*) FROM kg.event") == 80


def test_a_writer_that_waits_for_the_lock_still_succeeds(store):
    with db.connect() as c:
        c.execute("SELECT 1 FROM kg.head FOR UPDATE")
        t = threading.Thread(target=add, args=("slow",)); t.start(); threading.Event().wait(.4); c.commit()
    t.join(); assert "slow" in facts() and n("SELECT n FROM kg.counter WHERE name='head_wait_over_100ms'") == 1


def test_same_idempotency_key_in_parallel(store):
    out = []
    assert not _race(6, lambda i: out.append(graph.commit([{"op": "assert", "entity": A, "key": "a", "value": "x"}], "u", idempotency_key="k")))
    assert sorted(r["replayed"] for r in out) == [False] + [True] * 5 and n("SELECT count(*) FROM facts") == 1


# ---------- history
def test_state_at_any_point(store):
    e1 = add("a", "one"); e2 = ask("p", "budget"); graph.commit([{"op": "revise", "fact": f"{A}/a", "expected_version": e1, "value": "two"}], "u")
    graph.commit([{"op": "set", "fact": f"{A}/p", "expected_version": e2, "state": "done"}, {"op": "retract", "fact": f"{A}/a", "expected_version": 3, "reason": "r"}], "u")
    at = lambda e: {s["ref"].split("/")[1]: (s["value"], s["state"]) for s in retrieval.state_at(e)}
    assert at(1) == {"a": ("one", None)} and at(2) == {"a": ("one", None), "p": ("org:acme budget", "open")}
    assert at(3)["a"] == ("two", None) and at(4) == {"p": ("org:acme budget", "done")} and at(0) == {}


def test_task_outcome(store):
    add("a", "old")
    graph.commit([{"op": "revise", "fact": f"{A}/a", "expected_version": 1, "value": "new", "sources": MAIL}, {"op": "episode", "task": "mail", "summary": "read one mail"}], "u", task="t7", occurred_at="2026-12-14")
    graph.commit([{"op": "revise", "fact": f"{A}/a", "expected_version": 2, "value": "newest"}], "u", task="t8")
    o = retrieval.task_outcome("t7"); ch = o["events"][0]["changes"][0]
    assert (ch["before"], ch["after"], ch["still_current"]) == ("old", "new", False) and ch["sources"] == MAIL and o["episodes"][0]["summary"] == "read one mail"
    assert not retrieval.task_outcome("nope")["found"]


def test_events_by_cursor(store):
    for k in "abcde":
        add(k)
    assert [e["id"] for e in retrieval.events(limit=2)["events"]] == [5, 4]
    r = retrieval.events(since_event=1, limit=2); assert [e["id"] for e in r["events"]] == [2, 3] and r["cursor"] == 3 and not r["complete"]
    assert [e["id"] for e in retrieval.events(fact=f"{A}/c")["events"]] == [3]


def test_messages_and_cursors(store):
    add("a", sources=MAIL); graph.commit([{"op": "evidence", "ref": "<m2@acme.example>", "responds_to": "m1@acme.example"}], "u")
    assert retrieval.check_sources(["m1@acme.example", "<m2@acme.example>", "m3@x"]) == {"known": ["m1@acme.example", "<m2@acme.example>"], "unknown": ["m3@x"]}
    retrieval.sync_cursor("mail", "alice", {"uid": 5}); assert retrieval.sync_cursor("mail", "alice")["cursor"] == {"uid": 5} and retrieval.sync_cursor("mail", "bob")["cursor"] is None


# ---------- vectors
def test_unchanged_text_is_not_embedded_again(store, embed):
    ask("p", "budget"); add("b", "x"); texts = embed.texts
    graph.commit([{"op": "link", "src": f"fact:{A}/p", "rel": "BLOCKS", "dst": f"fact:{A}/b"}, {"op": "set", "fact": f"{A}/p", "expected_version": ver("p"), "state": "done"}], "u")
    graph.commit([{"op": "retract", "fact": f"{A}/b", "expected_version": ver("b"), "reason": "r"}], "u"); add("b", "x")
    assert embed.texts == texts


def test_other_model_is_never_mixed(store, embed):
    add("a", "walnut kite"); embed.config_id = "fake-2"
    r = retrieval.search("walnut kite"); assert r and all("meaning" not in x["matched"] for x in r)          # words only, not wrong vectors
    assert graph.commit([{"op": "assert", "entity": A, "key": "b", "value": "oak bridge"}], "u")["indexing"] == "pending"
    with pytest.raises(ValueError, match="missing"):
        with db.connect() as c:
            c.execute("INSERT INTO kg.embed_config (id, spec) VALUES ('fake-2','{}')"); c.commit()
        vectors.activate("fake-2")
    vectors.activate(vectors.reindex()["config_id"])
    assert "meaning" in retrieval.search("oak bridge")[0]["matched"] and {r["ref_id"] for r in retrieval.search("walnut kite oak bridge")} == {"1", "2"}
    embed.config_id = "fake-1"; vectors.activate(vectors.reindex()["config_id"]); assert "meaning" in retrieval.search("oak bridge")[0]["matched"]  # and back


def test_search_features(store):
    add("a", "asked for QRX-4401 access", sources=MAIL); add("b", "asked for QRX-44011 access"); add("profile", "makes lamps", entity="org:blue-heron"); add("x", "profile of lamps", entity="org:zeta")
    s = retrieval.search("QRX-4401"); assert s[0]["title"] == f"{A} / a" and "code" in s[0]["matched"] and all("code" not in x["matched"] for x in s[1:])
    r = retrieval.search("<m1@acme.example>")[0]; assert r["title"] == f"{A} / a" and "message" in r["matched"]
    assert retrieval.search("lamps from Blue Heron")[0]["entity"] == "org:blue-heron"
    graph.commit([{"op": "retract", "fact": f"{A}/a", "expected_version": ver("a"), "reason": "r"}], "u")
    assert all(x["title"] != f"{A} / a" for x in retrieval.search("QRX-4401")) and any(not x["is_current"] for x in retrieval.search("QRX-4401", include_history=True))


def test_long_documents_do_not_crowd_out_facts(store):
    d = db.add_document("dump", "\n\n".join(f"response time row {i} kite" for i in range(800)), "u")
    add("terms", "response time 75 days"); r = retrieval.search("response time")
    assert d["chunks"] > 20 and [x["kind"] for x in r].count("doc") == 1 and any(x["kind"] == "fact" for x in r)
    assert db.get_document(d["ref"])["content"].endswith("row 799 kite")


# ---------- simple interface
def test_record_contract(store):
    r1 = db.record(A, "open_asks", "one", "alice", None, MAIL); r2 = db.record(A, "open_asks", "two", "bob", r1["id"])
    assert r1["supersedes_id"] is None and r2["supersedes_id"] == r1["id"]
    for bad, says in ((None, f"expected_head {r2['id']}"), (r1["id"], "head of")):
        with pytest.raises(Conflict, match=says):
            db.record(A, "open_asks", "x", "alice", bad)
    st = db.get_state(A); assert st[0]["recorded_by"] == "bob" and {"id", "key", "value", "data", "recorded_at", "recorded_by", "sources", "supersedes_id"} <= set(st[0])
    assert "repeats" in db.record(A, "open_asks", "three. Earlier: " + "two " * 60, "a", r2["id"]).get("warning", "repeats")


# ---------- fields an operation does not use
def written():
    return n("SELECT count(*) FROM kg.event"), n("SELECT count(*) FROM facts"), n("SELECT count(*) FROM kg.support"), n("SELECT count(*) FROM kg.node"), n("SELECT event_id FROM kg.head")


@pytest.mark.parametrize("field, says", [("value", "use revise to change text"), ("data", "use revise to change data")])
def test_set_refuses_text_and_stores_nothing(store, field, says):
    ask("ask.x", "budget"); before = written()
    with pytest.raises(Invalid, match=says):
        graph.commit([{"op": "assert", "entity": A, "key": "other", "value": "fine on its own"},
                      {"op": "set", "fact": f"{A}/ask.x", "expected_version": ver("ask.x"), "state": "done", field: "lost", "sources": MAIL}], "u")
    assert written() == before and facts()["ask.x"]["state"] == "open"


def full_ops():
    """Every operation with every field it documents. Built in order: later ones use what earlier ones wrote."""
    when = {"occurred_at": "2026-12-15T09:00:00Z", "valid_from": "2026-12-01", "valid_to": "2099-01-01"}
    state = {"type": "action", "state": "open", "waiting_on": "them", "owner": "alice", "topic": "budget", "due_on": "2026-12-20", **when}
    f = f"{A}/full"
    return [lambda: {"op": "assert", "entity": A, "key": "full", "value": "one", "data": {"a": 1}, "sources": MAIL, "depends_on": [f"{A}/base"], "verified": True, **state},
            lambda: {"op": "assert", "entity": A, "key": "ruled", "value": "pending", "type": "conclusion", "rule": "all_closed", "depends_on": [f]},
            lambda: {"op": "revise", "fact": f, "expected_version": ver("full"), "value": "two", "data": {"a": 2}, "sources": MAIL, "verified": True, "reason": "r", **state},
            lambda: {"op": "revise", "fact": f, "expected_head": facts()["full"]["id"], "value": "three"},
            lambda: {"op": "set", "fact": f, "expected_version": ver("full"), "sources": MAIL, "reason": "r", **state, "state": "done"},
            lambda: {"op": "set", "fact": f, "expected_head": facts()["full"]["id"], "state": "open"},
            lambda: {"op": "verify", "fact": f, "expected_version": ver("full"), "sources": MAIL},
            lambda: {"op": "contradict", "a": f, "b": f"{A}/base", "reason": "r"},
            lambda: {"op": "unlink", "src": f"fact:{f}", "rel": "CONTRADICTS", "dst": f"fact:{A}/base", "reason": "r"},
            lambda: {"op": "link", "src": f"fact:{f}", "rel": "RELATED_TO", "dst": f"fact:{A}/base", "note": "n", "valid_from": "2026-12-01", "valid_to": "2099-01-01"},
            lambda: {"op": "unlink", "src": f"fact:{f}", "rel": "RELATED_TO", "dst": f"fact:{A}/base", "note": "n"},
            lambda: {"op": "retract", "fact": f, "expected_version": ver("full"), "reason": "r", "sources": MAIL},
            lambda: {"op": "evidence", "ref": "m2@x", "kind": "email", "responds_to": "m1@acme.example", "note": "n"},
            lambda: {"op": "episode", "task": "t", "summary": "s", "entities": [A], "refs": MAIL},
            lambda: {"op": "document", "ref": "d1", "kind": "doc", "entity": A, "title": "t", "content": "c", "sources": MAIL}]


def test_documented_fields_work_and_a_misspelled_one_fails_on_every_operation(store):
    add("base"); seen = set()
    for make in full_ops():
        op = make(); before = written()
        with pytest.raises(Invalid, match="does not take 'sorces'; "):
            graph.commit([{**op, "sorces": MAIL}], "u")
        assert written() == before, op["op"]
        graph.commit([op], "u"); seen.add(op["op"])
    assert seen == set(graph.OPS) == set(graph.ALLOWED)


def test_misspelled_field_names_the_right_one(store):
    with pytest.raises(Invalid, match="operation 2: assert does not take 'waiting'; did you mean waiting_on"):
        graph.commit([{"op": "evidence", "ref": "m"}, {"op": "assert", "entity": A, "key": "k", "value": "v", "waiting": "them"}], "u")


@pytest.mark.parametrize("sent", [{}, {"expected_version": 925}, {"expected_head": 1}])
def test_assert_on_an_existing_fact_says_what_to_call_next(store, sent):
    import re
    add("status", "old"); add("noise")
    with pytest.raises(Conflict) as e:
        graph.commit([{"op": "assert", "entity": A, "key": "status", "value": "new", **sent}], "u")
    told = str(e.value); assert "already exists" in told and "not None" not in told
    fact, version = re.search(r'op "revise" with fact "([^"]+)" and expected_version (\d+)', told).groups()  # nothing but the message is used
    graph.commit([{"op": "revise", "fact": fact, "expected_version": int(version), "value": "new"}], "u")
    assert facts()["status"]["value"] == "new"


def test_assert_of_a_new_fact_takes_no_version(store):
    before = written()
    with pytest.raises(Invalid, match="does not exist now"):
        graph.commit([{"op": "assert", "entity": A, "key": "k", "value": "v", "expected_version": 5}], "u")
    assert written() == before
    graph.commit([{"op": "assert", "entity": A, "key": "k", "value": "v", "expected_head": None}], "u")


def test_a_retry_of_a_task_written_before_the_check_still_answers(store, monkeypatch):
    op = {"op": "assert", "entity": A, "key": "k", "value": "v", "note": "ignored by older servers"}
    with monkeypatch.context() as m:
        m.setattr(graph, "check_fields", lambda ops: None)
        first = graph.commit([op], "u", idempotency_key="m1")
    assert graph.commit([op], "u", idempotency_key="m1")["event_id"] == first["event_id"]


def test_a_long_note_is_kept_but_the_writer_is_told(store):
    long = "one request after another. " * 40
    r = db.record(A, "remarks", long, "u", None); assert "its own typed fact" in r["warning"] and facts()["remarks"]["value"] == long.strip()
    out = graph.commit([{"op": "revise", "fact": f"{A}/remarks", "expected_version": ver("remarks"), "value": "Split into ask.* facts."}], "u")
    assert "warning" not in out["results"][0]


# ---------- details of a link that already exists
def edges(rel):
    with db.connect() as c:
        return c.execute("SELECT note, (valid_to AT TIME ZONE 'UTC')::date::text AS until, closed_by IS NULL AS current FROM kg.edge WHERE rel=%s ORDER BY id", (rel,)).fetchall()


def test_new_details_for_an_existing_link_are_refused_not_dropped(store):
    add("a"); add("b"); op = {"op": "link", "src": f"fact:{A}/a", "rel": "BLOCKS", "dst": f"fact:{A}/b"}
    graph.commit([{**op, "note": "why", "valid_to": "2099-01-01"}], "u"); before = written()
    for new, says in (({"note": "other"}, "note 'why'"), ({"valid_to": "2098-01-01"}, "valid_to 2099-01-01T00:00Z"), ({"valid_from": "2020-01-01"}, "no valid_from")):
        with pytest.raises(Conflict, match=says):
            graph.commit([{"op": "assert", "entity": A, "key": "other", "value": "x"}, {**op, **new}], "u")
    assert written() == before and edges("BLOCKS") == [{"note": "why", "until": "2099-01-01", "current": True}]


def test_repeating_a_link_is_harmless(store):
    add("a"); add("b"); op = {"op": "link", "src": f"fact:{A}/a", "rel": "BLOCKS", "dst": f"fact:{A}/b", "note": "why", "valid_from": "2020-01-01", "valid_to": "2099-01-01"}
    graph.commit([op], "u")
    for same in (op, {k: op[k] for k in ("op", "src", "rel", "dst")}, {**op, "note": None}):
        assert graph.commit([same], "u")["results"][0]["existing"]
    assert len(edges("BLOCKS")) == 1


def test_link_details_change_in_one_task_and_the_old_link_stays_in_history(store):
    add("a"); add("b"); op = {"op": "link", "src": f"fact:{A}/a", "rel": "BLOCKS", "dst": f"fact:{A}/b"}
    graph.commit([op], "u"); graph.commit([{**op, "op": "unlink", "reason": "now dated"}, {**op, "note": "why", "valid_to": "2099-01-01"}], "u")
    assert edges("BLOCKS") == [{"note": None, "until": None, "current": False}, {"note": "why", "until": "2099-01-01", "current": True}]


def test_a_second_reason_for_the_same_contradiction_is_refused(store):
    add("a"); add("b"); graph.commit([{"op": "contradict", "a": f"{A}/a", "b": f"{A}/b", "reason": "mail against list"}], "u")
    graph.commit([{"op": "contradict", "a": f"{A}/b", "b": f"{A}/a"}], "u")  # the same pair, in either order
    with pytest.raises(Conflict, match="mail against list"):
        graph.commit([{"op": "contradict", "a": f"{A}/b", "b": f"{A}/a", "reason": "another"}], "u")
    assert len(edges("CONTRADICTS")) == 1
