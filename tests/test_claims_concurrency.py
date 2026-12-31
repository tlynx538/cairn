"""Work claims and multi-agent consistency (docs/retrieval-model.md).
Claims use only existing operations (claims.py). Reads under concurrent writes must describe one snapshot: facts, must-show and the
learned-weight version all from the same moment."""
import datetime as dt
import threading
import time
from concurrent.futures import ThreadPoolExecutor

import pytest
from fractions import Fraction as Q

from cairn import brief as B, claims, db, graph, learn, rank, retrieval
# Mechanics tests publish hand-made counts: they state a genuine provenance and a benchmark reference explicitly so the pointer can move.
MECH = ({"genuine_only": True},)
MECH_PROV = ({"showings": {"agent": 1}}, "test-benchmark")

V = "project:cc"


def ver(ref):
    with db.connect() as c:
        return c.execute("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", (ref,)).fetchone()["event_id"]


def events():
    with db.connect() as c:
        return c.execute("SELECT count(*) n FROM kg.event").fetchone()["n"]


# ---------- claims ----------
def test_one_of_many_concurrent_claims_wins(store):
    graph.commit([{"op": "assert", "entity": V, "key": "status", "value": "active"}], "x")
    def take(n):
        try:
            return claims.claim(V, "reply", f"agent{n}", 30, f"agent{n}")["owner"]
        except db.Conflict as e:
            return str(e)
    n0 = events()
    with ThreadPoolExecutor(8) as p:
        got = list(p.map(take, range(8)))
    winners = [g for g in got if g.startswith("agent")]
    assert len(winners) == 1 and events() == n0 + 1
    assert all(f"claimed by {winners[0]}" in g for g in got if g not in winners)
    assert claims.holder(V, "reply")["owner"] == winners[0]


def test_an_idempotent_retry_of_a_claim_is_one_event(store):
    n0, until = events(), dt.datetime.now(dt.timezone.utc) + dt.timedelta(minutes=30)
    with ThreadPoolExecutor(4) as p:
        got = list(p.map(lambda _: claims.claim(V, "chase", "a", 30, "a", idempotency_key="claim-1", until=until)["version"], range(4)))
    assert len(set(got)) == 1 and events() == n0 + 1


def test_expired_claims_are_free_and_history_keeps_both(store):
    soon = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=1)).isoformat()
    graph.commit([{"op": "assert", "entity": V, "key": "claim.photos", "type": "action", "state": "open", "topic": "claim", "owner": "a",
                   "valid_to": soon, "value": "a is handling photos"}], "a")
    with pytest.raises(db.Conflict, match="claimed by a"):
        claims.claim(V, "photos", "b", 30, "b")
    time.sleep(1.5)
    assert claims.holder(V, "photos") is None
    assert claims.claim(V, "photos", "b", 30, "b")["owner"] == "b"
    with db.connect() as c:
        revs = c.execute("SELECT value FROM facts WHERE entity=%s AND key='claim.photos' ORDER BY id", (V,)).fetchall()
    assert [r["value"].split()[0] for r in revs] == ["a", "b"]                                     # append-only history


def test_renew_and_release_need_the_holder_and_the_current_version(store):
    c = claims.claim(V, "reply", "a", 30, "a")
    with pytest.raises(db.Conflict):
        claims.renew(V, "reply", "b", 30, c["version"], "b")                                       # not the holder
    r = claims.renew(V, "reply", "a", 60, c["version"], "a")
    with pytest.raises(db.Conflict):
        claims.release(V, "reply", "a", c["version"], "a")                                         # stale version
    claims.release(V, "reply", "a", r["version"], "a")
    assert claims.holder(V, "reply") is None and claims.claim(V, "reply", "b", 30, "b")["owner"] == "b"


def test_owner_is_normalised_and_required(store):
    assert claims.claim(V, "reply", "  Agent1 ", 30, "a")["owner"] == "agent1" == claims.holder(V, "reply")["owner"]
    with pytest.raises(graph.Invalid):
        claims.claim(V, "chase", " ", 30, "a")
    with pytest.raises(graph.Invalid):
        claims.claim(V, "chase", "a", 30, "a", idempotency_key="k")                                  # keyed claim needs a fixed until


def test_an_ended_but_unsettled_claim_cannot_be_renewed_or_set(store, monkeypatch):
    soon = dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=1)
    v = graph.commit([{"op": "assert", "entity": V, "key": "claim.photos", "type": "action", "state": "open", "topic": "claim", "owner": "a",
                       "valid_to": soon.isoformat(), "value": "a is handling photos"}], "a")["event_id"]
    time.sleep(1.5)
    monkeypatch.setattr(graph, "settle", lambda: None)                                            # the end passed after settle()
    with pytest.raises(db.Conflict):
        claims.renew(V, "photos", "a", 30, v, "a")
    with pytest.raises(db.Conflict, match="ended"):                                               # the plain MCP path too
        graph.commit([{"op": "set", "fact": f"{V}/claim.photos", "valid_to": (soon + dt.timedelta(hours=1)).isoformat(), "expected_version": v}], "a")


def test_a_keyed_retry_after_the_lease_passed_still_replays(store):
    until = dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=2)
    first = claims.claim(V, "chase", "a", None, "a", idempotency_key="k1", until=until)
    time.sleep(2.5)
    assert claims.claim(V, "chase", "a", None, "a", idempotency_key="k1", until=until)["version"] == first["version"]


def test_two_renewals_from_one_read_cannot_both_win(store):
    c = claims.claim(V, "reply", "a", 30, "a")
    def go(_):
        try:
            claims.renew(V, "reply", "a", 45, c["version"], "a"); return True
        except db.Conflict:
            return False
    with ThreadPoolExecutor(4) as p:
        assert sum(p.map(go, range(4))) == 1


# ---------- reads during concurrent writes ----------
FILLER = [{"op": "assert", "entity": V, "key": f"note.{n}", "value": f"Visit {n}: sample {100 + n}, carton option {n}.", "topic": "visit"}
          for n in range(12)]


def test_brief_describes_one_snapshot_while_others_write(store):
    graph.commit([{"op": "assert", "entity": V, "key": "hold.web", "type": "hold", "state": "open", "value": "Do not publish."}, *FILLER], "x")
    stop, errors, seen, wrote = threading.Event(), [], [], [0]

    def writer():
        n = 0
        try:
            while not stop.is_set():
                n += 1
                graph.commit([{"op": "revise", "fact": f"{V}/note.{n % 12}", "value": f"Visit {n}: revised {n}.", "expected_version": ver(f"{V}/note.{n % 12}")},
                              {"op": "set", "fact": f"{V}/hold.web", "state": "done" if n % 2 else "open", "expected_version": ver(f"{V}/hold.web")}], "w")
                wrote[0] += 1  # one writer: a version conflict would be a failure
        except Exception as e:
            errors.append(e)

    def reader():
        try:
            while not stop.is_set():
                for budget in (0, 20000):
                    seen.append((budget, B.brief(V, "carton", "answer", budget)))
        except Exception as e:
            errors.append(e)
    ts = [threading.Thread(target=writer), threading.Thread(target=reader), threading.Thread(target=reader)]
    [t.start() for t in ts]; time.sleep(4); stop.set(); [t.join() for t in ts]
    assert not errors and wrote[0] >= 10 and len({o["as_of_event"] for _, o in seen}) >= 5      # reads really interleaved with writes
    for budget, out in seen:
        at = {r["ref"]: r for r in retrieval.state_at(at_event=out["as_of_event"], entity=V)}
        for f in out["facts"]:
            r = at[f"{V}/{f['key']}"]
            assert (f["version"], f["value"], f.get("state")) == (r["version"], r["value"], r["state"])   # every fact as of that event
        hold_open = at[f"{V}/hold.web"]["state"] == "open"
        assert any(f["key"] == "hold.web" and f.get("must_show") for f in out["facts"]) == hold_open      # must-show of that moment
        if budget == 20000:                                                                               # everything unfinished then
            assert {f["key"] for f in out["facts"]} == {r["ref"].split("/", 1)[1] for r in at.values() if r["state"] not in ("done", "cancelled")}


def test_brief_never_mixes_weight_versions(store):
    graph.commit(FILLER + [{"op": "assert", "entity": V, "key": "ask.p", "type": "action", "state": "open", "topic": "images", "value": "Ask for photos of sample 105."}], "x")
    v1 = learn.publish([["action", "images", "answer", 2, 2, 4, 2], ["note", "visit", "answer", 2, 0, 4, 2]], "test", False, *MECH, 1, *MECH_PROV)  # mechanics only
    v2 = learn.publish([["action", "images", "answer", 2, 0, 4, 2], ["note", "visit", "answer", 2, 2, 4, 2]], "test", False, *MECH, 2, *MECH_PROV)
    with db.connect() as c:
        ask = c.execute("SELECT id FROM kg.node WHERE ref=%s", (f"{V}/ask.p",)).fetchone()["id"]
    base = {}; B.brief(V, "sample carton", "answer", 30, info=base)
    Lp, Ln = rank.learned(2, 2, 4, 2), rank.learned(2, 0, 4, 2)
    want = {None: lambda i: Q(0), v1: lambda i: Lp if i == ask else Ln, v2: lambda i: Ln if i == ask else Lp}
    stop, seen, errors, rev = threading.Event(), [], [], [0]

    def toggler():
        try:
            k = 0
            while not stop.is_set():
                k += 1; rev[0] = learn.activate([None, v1, v2][k % 3], rev[0], "test", True)
        except Exception as e:
            errors.append(e)

    def reader():
        try:
            while not stop.is_set():
                info = {}; B.brief(V, "sample carton", "answer", 30, info=info); seen.append(info)
        except Exception as e:
            errors.append(e)
    ts = [threading.Thread(target=toggler), threading.Thread(target=reader), threading.Thread(target=reader)]
    [t.start() for t in ts]; time.sleep(3); stop.set(); [t.join() for t in ts]
    assert not errors and {i["weights_version"] for i in seen} == {None, v1, v2}
    for info in seen:                                                                             # per fact, exactly that version's L
        assert all(info["scores"][i] - base["scores"][i] == want[info["weights_version"]](i) for i in base["scores"])


# ---------- deterministic interleaving: a write lands in the middle of one read ----------
def test_a_write_in_the_middle_of_a_read_is_not_seen_by_it(store, monkeypatch):
    graph.commit([{"op": "assert", "entity": V, "key": "hold.web", "type": "hold", "state": "open", "value": "Do not publish."}, *FILLER], "x")
    real, done = B.scope.read, []

    def read_then_write(refs, c=None):
        out = real(refs, c)
        if not done:  # after the scope is read, before rows and scores: another agent closes the hold and revises a note
            graph.commit([{"op": "set", "fact": f"{V}/hold.web", "state": "done", "expected_version": ver(f"{V}/hold.web")},
                          {"op": "revise", "fact": f"{V}/note.3", "value": "Visit 3: changed.", "expected_version": ver(f"{V}/note.3")}], "w")
            done.append(1)
        return out
    monkeypatch.setattr(B.scope, "read", read_then_write)
    out = B.brief(V, "carton", "answer", 20000)
    assert done and out["as_of_event"] < ver(f"{V}/hold.web")
    f = {x["key"]: x for x in out["facts"]}
    assert f["hold.web"]["must_show"] and f["hold.web"]["state"] == "open" and f["note.3"]["value"].startswith("Visit 3: sample")


def test_an_activation_in_the_middle_of_a_read_is_not_seen_by_it(store, monkeypatch):
    graph.commit(FILLER + [{"op": "assert", "entity": V, "key": "ask.p", "type": "action", "state": "open", "topic": "images", "value": "Ask for photos of sample 105."}], "x")
    v1 = learn.publish([["action", "images", "answer", 2, 2, 4, 2], ["note", "visit", "answer", 2, 0, 4, 2]], "test", False, *MECH, 1, *MECH_PROV)  # mechanics only
    base = {}; B.brief(V, "sample carton", "answer", 30, info=base)
    real, done = B.scope.read, []

    def read_then_activate(refs, c=None):
        out = real(refs, c)
        if not done:  # the weights were read in this snapshot just before; now someone activates v1
            learn.activate(v1, 0, "test", True); done.append(1)
        return out
    monkeypatch.setattr(B.scope, "read", read_then_activate)
    info = {}; B.brief(V, "sample carton", "answer", 30, info=info)
    assert done and info["weights_version"] is None and info["scores"] == base["scores"]      # the read's own (old) version, whole
    info2 = {}; B.brief(V, "sample carton", "answer", 30, info=info2)
    assert info2["weights_version"] == v1 and info2["scores"] != base["scores"]
