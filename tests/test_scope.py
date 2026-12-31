"""Entity scope, unknown entities, and the facts that must be shown (docs/retrieval-model.md)."""
import datetime as dt
import functools
import inspect
import itertools
import time

import anyio
import pytest
from mcp.server.auth.provider import AccessToken

from cairn import db, graph, retrieval, scope, server
from test_conformance import oracle

V, G, I, P = "project:sc", "group:1468", "item:P000001", "product:p1"
MAIL = [{"kind": "email", "ref": "scope@x"}]


def go(*ops):
    return graph.commit(list(ops), "scope")


def add(entity, key, **kw):
    return {"op": "assert", "entity": entity, "key": key, "value": f"{entity} {key}", **kw}


def link(src, rel, dst, **kw):  # src: a fact "entity/key"; dst: "entity:..." or "fact:..."
    return {"op": "link", "src": f"fact:{src}", "rel": rel, "dst": dst, **kw}


def ver(ref):
    return db.connect().execute("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", (ref,)).fetchone()["event_id"]


def node(ref):
    return db.connect().execute("SELECT id FROM kg.node WHERE kind='fact' AND ref=%s", (ref,)).fetchone()["id"]


def must(*refs):
    return sorted(f["entity"] + "/" + f["key"] for f in scope.mandatory(scope.read(list(refs))))


@pytest.fixture
def who(store, monkeypatch):
    monkeypatch.setattr(server, "get_access_token", lambda: AccessToken(token="t", client_id="alice", scopes=["read", "write"]))


def call(fn, **kw):
    return anyio.run(functools.partial(fn, **kw))


# ---------- unknown, empty, failed ----------
def test_unknown_entity_is_an_error_and_an_empty_one_is_not(who):
    go(add(V, "x"))
    go({"op": "retract", "fact": f"{V}/x", "reason": "wrong", "expected_version": ver(f"{V}/x")})
    assert call(server.get_state, entity=V)["facts"] == [] and call(server.get_state, entity=V, view="full") == []  # known, nothing current
    for view in ("lean", "full"):
        with pytest.raises(Exception, match="invalid: unknown entity 'project:nobody'"):
            call(server.get_state, entity="project:nobody", view=view)
    assert retrieval.get_state("project:nobody") == []  # internal callers keep the old behaviour


def test_a_failed_read_raises_and_never_reads_as_no_holds(store, monkeypatch):
    go(add(V, "hold.web", type="hold"))
    monkeypatch.setattr(scope, "BLOCKING", "SELECT broken FROM nowhere")
    with pytest.raises(Exception):
        scope.mandatory(scope.read([V]))


def test_an_unknown_ref_makes_the_scope_incomplete(store):
    go(add(V, "hold.web", type="hold"))
    for refs in ([V, I], [I, V]):
        s = scope.read(refs)
        assert s.known == [V] and s.unresolved == [I] and not s.complete and [f["key"] for f in scope.mandatory(s)] == ["hold.web"]
    s = scope.read([I])
    assert s.known == [] and not s.complete and s.candidates == []
    s = scope.read([V])
    assert s.complete and not s.unresolved


# ---------- scope ----------
def test_scope_follows_one_hop_of_applies_to_and_blocks(store):
    go(add(V, "hold.web", type="hold"), add(V, "ask.img", type="action"), add(V, "note"), add("project:other", "ask.cert", type="action"),
       add("project:other", "blk", type="blocker"), add("project:other", "far", type="hold"), add(P, "spec"))
    go(link(f"{V}/ask.img", "BLOCKS", f"entity:{G}"),              # entity target
       link(f"{V}/note", "APPLIES_TO", f"entity:{I}"),
       link("project:other/ask.cert", "BLOCKS", f"fact:{P}/spec"),   # fact target: brought in through the product's fact
       link("project:other/blk", "APPLIES_TO", f"entity:{G}"),
       link("project:other/far", "RELATED_TO", f"fact:{V}/note"))   # RELATED_TO brings nothing in
    keys = lambda *r: sorted(f["entity"] + "/" + f["key"] for f in scope.read(list(r)).candidates)
    assert keys(G) == sorted([f"{V}/ask.img", "project:other/blk"])
    assert keys(I) == [f"{V}/note"]
    assert keys(P) == [f"{P}/spec", "project:other/ask.cert"]
    assert must(G) == sorted([f"{V}/ask.img", "project:other/blk"]) and must(P) == ["project:other/ask.cert"]
    assert must(V) == [f"{V}/hold.web"]           # ask.img blocks the group, which this scope does not contain
    assert must(V, G) == sorted([f"{V}/ask.img", f"{V}/hold.web", "project:other/blk"])


def test_a_fact_reached_twice_enters_once(store):
    go(add(V, "hold.web", type="hold"))
    go(link(f"{V}/hold.web", "APPLIES_TO", f"entity:{G}"), link(f"{V}/hold.web", "BLOCKS", f"entity:{I}"))
    ids = [f["node_id"] for f in scope.read([V, G, I]).candidates]
    assert ids == [node(f"{V}/hold.web")]


def test_edges_out_of_effect_and_closed_edges_bring_nothing(store):
    later = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(days=2)).isoformat()
    go(add("project:o", "a", type="hold"), add("project:o", "b", type="hold"), add("project:o", "c", type="hold"), add("project:o", "d", type="hold"))
    go(link("project:o/a", "APPLIES_TO", f"entity:{G}", valid_from=later), link("project:o/b", "APPLIES_TO", f"entity:{G}"),
       link("project:o/d", "APPLIES_TO", f"entity:{G}"))
    end = dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=5)
    go(link("project:o/c", "APPLIES_TO", f"entity:{G}", valid_to=end.isoformat()))
    go({"op": "unlink", "src": "fact:project:o/b", "rel": "APPLIES_TO", "dst": f"entity:{G}"})
    assert dt.datetime.now(dt.timezone.utc) < end and must(G) == ["project:o/c", "project:o/d"]
    time.sleep(max(0, (end - dt.datetime.now(dt.timezone.utc)).total_seconds()) + 0.3)
    assert must(G) == ["project:o/d"]


def test_an_edge_that_starts_after_settle_counts_for_that_read(store, monkeypatch):
    """An edge whose start passes after settle() and before the read: the read sees it due, settles again and reads that."""
    go(add("project:o", "a", type="hold"))
    start = dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=5)
    go(link("project:o/a", "APPLIES_TO", f"entity:{G}", valid_from=start.isoformat()))
    real, seen = graph.settle, []

    def settle_then_wait():  # the start is still ahead when the first settle runs, and behind when the read runs
        seen.append(dt.datetime.now(dt.timezone.utc) < start); real()
        if len(seen) == 1:
            time.sleep(max(0, (start - dt.datetime.now(dt.timezone.utc)).total_seconds()) + 0.3)
    monkeypatch.setattr(graph, "settle", settle_then_wait)
    assert must(G) == ["project:o/a"] and seen == [True, False]
    assert db.connect().execute("SELECT waiting FROM kg.edge WHERE rel='APPLIES_TO'").fetchone()["waiting"] is None  # settled before the read


def test_facts_outside_their_validity_are_not_candidates(store):
    later = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(days=2)).isoformat()
    go(add(V, "hold.later", type="hold", valid_from=later), add(V, "hold.now", type="hold"))
    assert must(V) == [f"{V}/hold.now"]


# ---------- must-show ----------
def test_blocking_actions_must_be_shown_only_while_their_target_is_in_progress(store):
    go(add(V, "ask.a", type="action"), add(V, "ask.b", type="action"), add(V, "ask.c", type="action"), add(V, "ask.d", type="action", state="done"),
       add(P, "listing", type="action"), add(P, "done", type="action", state="done"))
    go(link(f"{V}/ask.a", "BLOCKS", f"fact:{P}/listing"), link(f"{V}/ask.b", "BLOCKS", f"fact:{P}/done"),
       link(f"{V}/ask.d", "BLOCKS", f"entity:{G}"))
    assert must(V) == []                      # ask.a blocks a fact outside the project's scope, so it is only ranked
    assert must(P) == [f"{V}/ask.a"]          # for the product it blocks, it is must-show; b blocks finished work, c nothing, d is done
    go(link(f"{V}/ask.c", "BLOCKS", f"fact:{V}/ask.b"))
    assert must(V) == [f"{V}/ask.c"]          # its target is in the project's scope


def test_contradictions_must_be_shown_until_the_last_is_closed(store):
    go(add(V, "price", type="action", state="done"), add(V, "a"), add(V, "b"))
    go({"op": "contradict", "a": f"{V}/price", "b": f"{V}/a"}, {"op": "contradict", "a": f"{V}/price", "b": f"{V}/b"})
    assert must(V) == [f"{V}/a", f"{V}/b", f"{V}/price"]   # a done fact that is contradicted is still must-show
    go({"op": "unlink", "src": f"fact:{V}/price", "rel": "CONTRADICTS", "dst": f"fact:{V}/a"})
    assert must(V) == [f"{V}/b", f"{V}/price"]
    go({"op": "unlink", "src": f"fact:{V}/price", "rel": "CONTRADICTS", "dst": f"fact:{V}/b"})
    assert must(V) == []                                     # released: needs_verification, labelled but not must-show


def test_categories_alone_are_not_must_show(store):
    go(add(V, "approve.offers", type="action", topic="approval"), add(V, "terms", topic="pricing"), add(V, "hold.old", type="hold", state="done"),
       add(V, "blk", type="blocker", state="cancelled"), add(V, "hold.web", type="hold"), add(V, "blk.open", type="blocker"))
    assert must(V) == [f"{V}/blk.open", f"{V}/hold.web"]


def test_must_show_takes_no_score_budget_or_feedback(store, monkeypatch):
    go(add(V, "hold.web", type="hold"), add(V, "note"))
    before = must(V)
    monkeypatch.setattr(retrieval, "search", lambda *a, **k: 1 / 0)  # no relevance, ranking or vectors on this path
    monkeypatch.setattr(graph.vectors, "_call", lambda *a, **k: 1 / 0)
    assert must(V) == before == [f"{V}/hold.web"]
    assert list(inspect.signature(scope.mandatory).parameters) == ["scope"]


# ---------- the rule against the Lean definition, and the verified selection ----------
def test_must_show_rule_matches_the_lean_rule(store):
    """Every combination of the stored fields the rule reads: Python's must_show against Lean's mustRow (formal/CairnFormal/MustShow.lean)."""
    types, states, truths = ("hold", "blocker", "action", "note", "decision", "attribute", "conclusion"), (None, "open", "done", "cancelled"), ("recorded", "needs_verification", "contradicted")
    rows = [{"id": n, "tokens": 1 + n % 7, "type": t, "state": s, "truth": tr, "blocks": b}
            for n, (t, s, tr, b) in enumerate(itertools.product(types, states, truths, (False, True)))]
    scores = [[r["id"], (r["id"] * 7919) % 101] for r in rows]
    out = oracle(*({"kind": "must", "rows": rows, "scores": scores, "budget": b} for b in (0, 10, 10 ** 6)))
    py = [r["id"] for r in rows if scope.must_show(r)]
    for m in out:
        assert m["must"] == py and m["must_show"] == sorted(py)
        assert m["reply"][:len(py)] == sorted(py)  # the verified selection returns them first, whatever the budget


def test_db_fixtures_match_the_lean_rule(store):
    """The rows the server assembles for a scope, through Lean's rule: the same must-show ids."""
    go(add(V, "hold.web", type="hold"), add(V, "ask.a", type="action"), add(V, "note"), add(P, "listing", type="action"))
    go(link(f"{V}/ask.a", "BLOCKS", f"fact:{P}/listing"), {"op": "contradict", "a": f"{V}/note", "b": f"{P}/listing"})
    s = scope.read([V, P])
    rows = [{"id": f["node_id"], "tokens": 1, "type": f["type"], "state": f["state"], "truth": f["truth"], "blocks": f["blocks"]} for f in s.candidates]
    m, = oracle({"kind": "must", "rows": rows, "scores": [], "budget": 0})
    assert m["must_show"] == [f["node_id"] for f in scope.mandatory(s)] == sorted(node(x) for x in (f"{V}/hold.web", f"{V}/ask.a", f"{V}/note", f"{P}/listing"))


def test_another_entitys_action_counts_only_when_it_blocks_the_scope(store):
    go(add("project:o", "ask.x", type="action"), add("project:o", "ask.y", type="action"), add("project:o", "unrelated", type="action"),
       add(P, "spec", type="action"))
    go(link("project:o/ask.x", "APPLIES_TO", f"entity:{G}"), link("project:o/ask.x", "BLOCKS", "fact:project:o/unrelated"),
       link("project:o/ask.y", "APPLIES_TO", f"entity:{G}"), link("project:o/ask.y", "BLOCKS", f"entity:{G}"))
    assert must(G) == ["project:o/ask.y"]          # x is in scope through APPLIES_TO but blocks something outside it
    assert must("project:o") == ["project:o/ask.x"]  # own actions too count only for a target in scope (y blocks the group)


def test_a_blank_ref_is_unresolved(store):
    s = scope.read([" "])
    assert not s.complete and s.unresolved == [""]
    assert scope.read([]).complete and scope.read([]).candidates == []


def test_a_contradiction_whose_partner_expires_after_settle_is_settled_before_the_read(store, monkeypatch):
    """The read sees the end as due in its own snapshot, settles it and reads again: a consistent moment, no stale label."""
    end = dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=5)
    go(add(V, "a"), add(V, "b", valid_to=end.isoformat()))
    go({"op": "contradict", "a": f"{V}/a", "b": f"{V}/b"})
    real, calls = graph.settle, []
    monkeypatch.setattr(graph, "settle", lambda: (real(), calls.append(1), len(calls) == 1 and time.sleep(max(0, (end - dt.datetime.now(dt.timezone.utc)).total_seconds()) + 0.3)))
    assert must(V) == [] and len(calls) == 2       # b ended and was settled in that read: a is released at once


def test_a_read_that_cannot_see_a_settled_moment_is_refused(store, monkeypatch):
    go(add(V, "hold.x", type="hold"))
    with db.connect() as w:  # an event the reader's clock has not reached yet, every time it retries
        w.execute("INSERT INTO kg.event (id, prev_id, type, recorded_by, recorded_at) SELECT event_id + 1, event_id, 'task', 't', now() + interval '1 hour' FROM kg.head")
        w.execute("UPDATE kg.head SET event_id = event_id + 1")
    with pytest.raises(graph.Conflict, match="settled moment"):
        scope.read([V])                            # never "no holds": the read fails


def test_an_event_committed_between_begin_and_snapshot_makes_the_read_retry(store, monkeypatch):
    """now() is fixed at BEGIN, the snapshot at the check: a write committed in between is visible with a later clock, so retry."""
    go(add(V, "hold.x", type="hold"))
    real, sets = db.connect, []

    class Late:
        def __init__(self, c): self.c = c
        def __enter__(self): self.c.__enter__(); return self
        def __exit__(self, *a): return self.c.__exit__(*a)
        def __getattr__(self, k): return getattr(self.c, k)
        def execute(self, sql, *a):
            r = self.c.execute(sql, *a)
            if "SET TRANSACTION" in sql:
                sets.append(1)
                if len(sets) == 1:  # another session writes after this transaction's now() and before its snapshot
                    time.sleep(0.05)
                    with real() as w:  # a plain committed event, recorded after this reader's now()
                        w.execute("INSERT INTO kg.event (id, prev_id, type, recorded_by) SELECT event_id + 1, event_id, 'task', 't' FROM kg.head")
                        w.execute("UPDATE kg.head SET event_id = event_id + 1")
            return r
    monkeypatch.setattr(db, "connect", lambda *a, **k: Late(real(*a, **k)))
    assert must(V) == [f"{V}/hold.x"] and len(sets) == 2


def test_scope_read_refuses_an_unsettled_connection_and_composes_with_read_tx(store):
    go(add(V, "hold.x", type="hold"))
    with db.connect() as c:
        with pytest.raises(graph.Conflict, match="read_tx"):
            scope.read([V], c)
    with graph.read_tx() as c:
        assert [f["key"] for f in scope.mandatory(scope.read([V], c))] == ["hold.x"]
        for end in (c.commit, c.rollback):  # the connection outlives its settled transaction: a later one is not settled
            end(); time.sleep(0.01)
            with pytest.raises(graph.Conflict, match="read_tx"):
                scope.read([V], c)


def test_concurrent_searches_without_embeddings_do_not_conflict(store, monkeypatch):
    import threading
    from cairn import vectors
    go(add(V, "note", value="teak chair"))
    gate = threading.Barrier(2, timeout=10)

    def down(*a, **k):
        gate.wait(); raise vectors.Unavailable("down")
    monkeypatch.setattr(vectors, "query_vector", down)
    out, errs = [], []
    def run():
        try:
            out.append(retrieval.search("teak chair"))
        except Exception as e:
            errs.append(e)
    ts = [threading.Thread(target=run) for _ in range(2)]
    [t.start() for t in ts]; [t.join() for t in ts]
    assert not errs and len(out) == 2
    assert db.connect().execute("SELECT n FROM kg.counter WHERE name='search_without_vectors'").fetchone()["n"] == 2


def test_list_entities_and_task_outcome_read_a_settled_moment(store, monkeypatch):
    go(add(V, "a"))
    assert [e["entity"] for e in db.list_entities("project:")] == [V]
    calls = []
    real = graph.read_tx
    monkeypatch.setattr(graph, "read_tx", lambda *a, **k: (calls.append(1), real(*a, **k))[1])
    db.list_entities(""); retrieval.task_outcome("none"); retrieval.state_at()
    assert len(calls) == 3
