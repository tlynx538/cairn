"""Learned weights, offline and off by default (docs/retrieval-model.md, formal/ Learn.lean C7, C8).
Every observation here is synthetic, written into a throwaway database; nothing is learned from or written to production."""
import datetime as dt
import random
import uuid
from fractions import Fraction as Q

import pytest

from cairn import brief as B, db, graph, learn, rank
from test_conformance import oracle
# Mechanics tests publish hand-made counts: they state a genuine provenance and a benchmark reference explicitly so the pointer can move.
MECH = ({"genuine_only": True},)
MECH_PROV = ({"showings": {"agent": 1}}, "test-benchmark")

R = lambda x: [Q(x).numerator, Q(x).denominator]


def ok_counts(rng):
    n = rng.randint(0, 30); u = rng.randint(0, n)
    nI = n + rng.randint(0, 60); uI = u + rng.randint(0, nI - n)
    return n, u, nI, uI


def test_learned_matches_cairn_and_its_guards():
    rng = random.Random(8)
    cases = [ok_counts(rng) for _ in range(300)] + [(0, 0, 0, 0), (0, 0, 10, 3), (40, 20, 40, 20), (41, 41, 41, 41), (40, 40, 40, 40)]
    priors = [(rank.S0, rank.R0, rank.S_KIND), (Q(20), Q(1, 5), Q(20))]
    reqs = [{"kind": "learned", "s0": R(p[0]), "r0": R(p[1]), "s": R(p[2]), "lmax": R(rank.LMAX), "n": n, "u": u, "nI": nI, "uI": uI}
            for p in priors for n, u, nI, uI in cases]
    got = oracle(*reqs)
    for r, o in zip(reqs, got, strict=True):
        L = rank.learned(r["n"], r["u"], r["nI"], r["uI"], Q(*r["s0"]), Q(*r["r0"]), Q(*r["s"]))
        assert R(L) == o["L"]
    assert rank.learned(40, 20, 40, 20, Q(20), Q(1, 5), Q(20)) == Q(1, 260)                     # Learn.lean #guard
    assert rank.learned(41, 41, 41, 41, 20, Q(1, 5), 20) < rank.learned(40, 40, 40, 40, 20, Q(1, 5), 20)


def test_c7_and_c8_hold_on_generated_counts():
    rng = random.Random(7)
    for _ in range(2000):
        n, u, nI, uI = ok_counts(rng)
        L = rank.learned(n, u, nI, uI)
        assert abs(L) < rank.LMAX                                                                # C7 bound
        if n == 0:
            assert L == 0                                                                        # C7 zero
        else:
            mean = (uI + rank.S0 * rank.R0) / (nI + rank.S0)
            assert (L > 0) == (mean < Q(u, n))                                                   # C7 sign
        if u < n and uI - u + n <= nI:                                                           # C8_total: one more needed showing
            assert rank.learned(n, u + 1, nI, uI + 1) > L
        if u < n and u + 1 <= uI:                                                                # C8: u up, totals fixed
            assert rank.learned(n, u + 1, nI, uI) > L


@pytest.mark.parametrize("bad", [(1, 2, 5, 3), (2, 1, 5, 0), (3, 1, 3, 2), (-1, 0, 0, 0), (1.0, 0, 1, 0), (True, 0, 1, 0)])
def test_inconsistent_counts_are_refused(bad):
    with pytest.raises(graph.Invalid):
        rank.learned(*bad)


# ---------- counting the usage log (synthetic observations) ----------
T0 = dt.datetime(2030, 1, 1, tzinfo=dt.timezone.utc)


def fact(key, **kw):
    graph.commit([{"op": "assert", "entity": "project:lx", "key": key, "value": f"text {key}", **kw}], "learn")
    with db.connect() as c:
        return c.execute("SELECT f.node_id, f.rev_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", (f"project:lx/{key}",)).fetchone()


def read(facts, intent="answer", tool="brief", historical=False, ok=True, at=T0, source=None):
    rid = str(uuid.uuid4())
    with db.connect() as c:
        c.execute("""INSERT INTO usage.retrieval (id, at, user_name, tool, historical, intent, config_version, latency_ms, ok, observation_source)
                     VALUES (%s,%s,'syn',%s,%s,%s,'test',1,%s,%s)""", (rid, at, tool, historical, intent, ok, source))
        for n, (f, must) in enumerate(facts):
            c.execute("INSERT INTO usage.retrieval_fact (retrieval_id, rev_id, fact_id, rank, current, mandatory) VALUES (%s,%s,%s,%s,true,%s)",
                      (rid, f["rev_id"], f["node_id"], n, must))
    return rid


def feedback(rid, f, kind, via="tool", source=None):
    with db.connect() as c:
        c.execute("""INSERT INTO usage.retrieval_feedback (retrieval_id, rev_id, fact_id, kind, user_name, via, observation_source)
                     VALUES (%s,%s,%s,%s,'syn',%s,%s)""", (rid, f["rev_id"], f["node_id"], kind, via, source))


def test_counting_rules(store):
    a, h, x = fact("ask.a", type="action", state="open", topic="images"), fact("hold.h", type="hold", state="open"), fact("note.x")
    r1 = read([(h, True), (a, False), (x, False)])
    feedback(r1, a, "needed"); feedback(r1, h, "needed")                     # must-show: never counted
    r2 = read([(a, False), (x, False)])
    feedback(r2, a, "needed"); feedback(r2, x, "needed"); feedback(r2, x, "corrected_irrelevant", via="review")   # a person overrules
    r3 = read([(a, False)], historical=True); feedback(r3, a, "needed")      # historical: not counted
    read([(x, False)], tool="get_state")                                    # no intent, not brief: not counted
    read([(x, False)], ok=False)
    r4 = read([(x, False)], at=T0 + dt.timedelta(days=40)); feedback(r4, x, "needed")   # outside the window
    r5 = read([(a, False)], intent="reply"); feedback(r5, x, "fetched_after")           # fetched after: neither n nor u
    feedback(r5, a, "corrected_needed", via="tool")                                      # a tool's "correction" is no person's judgement
    cs = learn.counts(T0, T0 + dt.timedelta(days=30), genuine=False)
    assert cs == [["action", "images", "answer", 2, 2, 4, 2], ["action", "images", "reply", 1, 0, 1, 0], ["note", "", "answer", 2, 0, 4, 2]]
    w = {tuple(r[:3]): r[3] for r in learn.compute(cs)}
    assert w[("action", "images", "answer")] > 0 > w[("note", "", "answer")] and w[("action", "images", "reply")] < 0


def test_versions_are_numbered_activation_is_compare_and_set_and_synthetic_never_activates(store):
    cs = [["action", "images", "answer", 2, 2, 4, 2]]
    assert learn.publish(cs, "test", True, {}, 1) == 1
    with pytest.raises(db.Conflict):
        learn.publish(cs, "test", True, {}, 1)                               # two publishers: one wins
    with pytest.raises(graph.Invalid, match="synthetic"):
        learn.activate(1, 0, "test", True)
    with pytest.raises(graph.Invalid):
        learn.activate(9, 0, "test", True)
    with db.connect() as c:
        assert learn.active(c) == (None, {})                                 # off by default


def test_brief_uses_only_the_active_version_and_logs_it(store):
    for n in range(12):
        fact(f"note.{n}", topic="visit")
    fact("ask.p", type="action", state="open", topic="images")
    B.brief("project:lx", "text", "answer", 30, info=(off := {}))
    assert off["weights_version"] is None
    # mechanics only: a version marked non-synthetic in this throwaway database, so the pointer accepts it
    v = learn.publish([["action", "images", "answer", 2, 2, 4, 2], ["note", "visit", "answer", 2, 0, 4, 2]], "test", False, *MECH, 1, *MECH_PROV)
    rev = learn.activate(v, 0, "test", True)
    B.brief("project:lx", "text", "answer", 30, info=(on := {}))
    Lp, Ln = rank.learned(2, 2, 4, 2), rank.learned(2, 0, 4, 2)
    assert on["weights_version"] == 1 and all(
        on["scores"][i] - off["scores"][i] == (Lp if i == max(off["scores"]) else Ln) for i in off["scores"])
    out = B.brief("project:lx", "text", "reply", 30, info=(other := {}))
    assert out["weights_version"] == 1 and other["scores"] == off["scores"]  # no weights for this intent: L = 0
    with pytest.raises(db.Conflict):
        learn.activate(None, 0, "test", True)                                       # stale revision
    learn.activate(None, rev, "test", True)                                         # rollback: one pointer change
    B.brief("project:lx", "text", "answer", 30, info=(back := {}))
    assert back["scores"] == off["scores"] and back["weights_version"] is None


def test_a_reviewed_correction_counts_as_needed(store):
    a = fact("ask.a", type="action", state="open", topic="images")
    r = read([(a, False)], source="agent"); feedback(r, a, "corrected_needed", via="review")   # a person's correction, unlabelled
    assert learn.counts(T0, T0 + dt.timedelta(days=1)) == [["action", "images", "answer", 1, 1, 1, 1]]        # the default, genuine-only path


def test_genuine_counts_take_only_agent_and_human_observations(store):
    a = fact("ask.a", type="action", state="open", topic="images")
    for src in ("agent", "generated_test", "synthetic_benchmark", None):
        r = read([(a, False)], source=src); feedback(r, a, "needed", source=src)
    w = (T0, T0 + dt.timedelta(days=1))
    assert learn.counts(*w) == [["action", "images", "answer", 1, 1, 1, 1]]
    assert learn.counts(*w, genuine=False) == [["action", "images", "answer", 4, 4, 4, 4]]
    prov = learn.provenance(*w)
    assert prov["showings"] == {"agent": 1, "generated_test": 1, "synthetic_benchmark": 1, "unclassified": 1} and not learn.genuine_only(prov)
    assert not learn.genuine_only({}) and not learn.genuine_only({"showings": {}}) and learn.genuine_only({"showings": {"agent": 1, "human": 2}})
    assert not learn.genuine_only({"showings": {"agent": 0}}) and not learn.genuine_only({"showings": {"agent": True}})
    r = read([(a, False)], source="generated_test"); feedback(r, a, "corrected_needed", via="review", source="generated_test")
    assert learn.counts(*w) == [["action", "images", "answer", 1, 1, 1, 1]]                 # a labelled test correction stays out
