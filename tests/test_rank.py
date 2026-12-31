"""Score and selection (cairn/rank.py) against Cairn's executable definitions (`meaning`, `relevance`, `support`,
`Terms.score`, `reply`, `leftOut`), run by tests/conformance/Oracle.lean. Tested conformance on these inputs, not a proof about Python.
Claims exercised: C1-C4, C5 (boundary), C6 (L = 0 order), C9-C13. Learning (C7, C8): tests/test_learn.py."""
import random
from fractions import Fraction as Q

import pytest

from cairn import rank
from cairn.graph import Invalid
from test_conformance import oracle

R = lambda x: [Q(x).numerator, Q(x).denominator]
F = lambda p: Q(p[0], p[1])


def rq(rng, lo=0, hi=1, den=(1, 2, 3, 4, 5, 7, 10, 20)):
    d = rng.choice(den)
    return Q(rng.randint(lo * d, hi * d), d)


# ---------- score ----------
def score_case(rng):
    links = [(rng.randint(0, 4), rq(rng)) for _ in range(rng.randint(0, 7))]  # duplicate keys, more than three links, 0 and 1
    cos = None if rng.random() < 0.2 else rq(rng, -1, 1)
    c0 = rq(rng, -1, 0); c1 = c0 + rq(rng, 0, 1) + Q(1, 100)
    return {"cos": cos, "c0": c0, "c1": c1, "b": rq(rng), "X": rq(rng), "links": links,
            "P": rq(rng, -1, 1) * rank.PMAX, "L": rq(rng, -1, 1) * rank.LMAX}


def test_score_matches_cairn():
    rng = random.Random(5)
    cases = [score_case(rng) for _ in range(300)]
    cases += [{**cases[0], "P": rank.PMAX, "L": -rank.LMAX}, {**cases[1], "P": -rank.PMAX, "L": rank.LMAX}]  # signed caps
    reqs = [{"kind": "score", "a": R(rank.A), "pmax": R(rank.PMAX), "lmax": R(rank.LMAX), "X": R(c["X"]), "b": R(c["b"]),
             "c0": R(c["c0"]), "c1": R(c["c1"]), "cos": None if c["cos"] is None else R(c["cos"]),
             "links": [[k, R(x)] for k, x in c["links"]], "P": R(c["P"]), "L": R(c["L"])} for c in cases]
    for c, o in zip(cases, oracle(*reqs), strict=True):
        V = None if c["cos"] is None else rank.meaning(c["c0"], c["c1"], c["cos"])
        D, N = rank.relevance(c["b"], V, c["X"]), rank.support(c["links"])
        assert (V, D, N) == (None if o["V"] is None else F(o["V"]), F(o["D"]), F(o["N"]))
        assert rank.score(D, N, c["P"], c["L"]) == F(o["S"]) and 0 <= N <= 1                                 # C1
        assert -rank.PMAX - rank.LMAX <= rank.score(D, N, c["P"], c["L"]) <= 1 + rank.A + rank.PMAX + rank.LMAX  # C4


def test_support_monotone_and_order_free():
    rng = random.Random(2)
    for _ in range(300):
        ls = [(rng.randint(0, 4), rq(rng)) for _ in range(rng.randint(0, 6))]
        base = rank.support(ls)
        assert rank.support(rng.sample(ls, len(ls))) == base                                                   # C3
        assert rank.support(ls + [(rng.randint(0, 6), rq(rng))]) >= base                                       # C2: a new link
        if ls:
            i = rng.randrange(len(ls)); k, x = ls[i]
            assert rank.support(ls[:i] + [(k, x + (1 - x) * rq(rng))] + ls[i + 1:]) >= base                     # C2: a stronger link
    assert rank.support([(k, Q(1, 20)) for k in range(50)]) == 1 - Q(19, 20) ** 3                               # 50 weak links: top 3


def test_c5_boundary_and_zero_learning_keeps_order():
    gap = rank.A + 2 * (rank.PMAX + rank.LMAX)
    assert gap == Q(1, 2)
    lo = rank.score(0, 1, rank.PMAX, rank.LMAX); hi = rank.score(gap, 0, -rank.PMAX, -rank.LMAX)
    assert hi == lo                                                                                            # a gap of exactly 1/2 can tie
    assert rank.score(gap + Q(1, 1000), 0, -rank.PMAX, -rank.LMAX) > lo                                        # a larger gap wins
    rng = random.Random(6)
    ts = [(rq(rng), rq(rng), rq(rng, -1, 1) * rank.PMAX) for _ in range(50)]
    assert sorted(range(50), key=lambda i: -rank.score(*ts[i])) == sorted(range(50), key=lambda i: -(ts[i][0] + rank.A * ts[i][1] + ts[i][2]))


def test_contributions_follow_the_profile():
    w = {("DEPENDS_ON", "out", "chase"): Q(9, 10), ("DEPENDS_ON", "in", "chase"): Q(3, 10), ("RELATED_TO", "out", "chase"): Q(1, 10),
         ("SHARED", "out", "chase"): Q(1, 20), ("DEPENDS_ON", "out", "answer"): Q(1, 2)}
    p = rank.Profile("t", neighbours=True, w=w)
    n = lambda rel, d, D, key, **k: {"rel": rel, "direction": d, "D": D, "source_key": key, **k}
    ns = [n("DEPENDS_ON", "out", Q(4, 5), ("src", "m1")), n("DEPENDS_ON", "in", Q(4, 5), ("fact", 7)),
          n("RELATED_TO", "out", 1, ("fact", 8)), n("SHARED", "out", 1, ("fact", 9)),
          n("CONTRADICTS", "out", 1, ("fact", 10)), n("BELONGS_TO", "in", 1, ("fact", 11)), n("SUPPORTED_BY", "out", 1, ("fact", 12)),
          n("DEPENDS_ON", "out", 1, ("fact", 13), truth="contradicted"), n("DEPENDS_ON", "out", 1, ("fact", 14), truth="needs_verification"),
          n("DEPENDS_ON", "out", 1, ("fact", 15), invalid="retracted")]
    assert rank.contributions(ns, p, "chase") == [(("src", "m1"), Q(18, 25)), (("fact", 7), Q(6, 25)), (("fact", 8), Q(1, 10)), (("fact", 9), Q(1, 20))]
    assert rank.contributions(ns[:1], p, "answer") == [(("src", "m1"), Q(2, 5))]                               # intent changes the weight
    with pytest.raises(Invalid, match="no link strength"):
        rank.contributions(ns[2:3], p, "answer")                                                                # missing entry is not 0
    assert rank.contributions(ns, rank.DIRECT, "chase") == []                                                   # explicit variant: N = 0
    # cycle a <-> b with fixed D: one pass on D, no score feeds back
    Da, Db = Q(1, 2), Q(1, 4)
    Na = rank.support(rank.contributions([n("RELATED_TO", "out", Db, ("fact", 2))], p, "chase"))
    Nb = rank.support(rank.contributions([n("RELATED_TO", "out", Da, ("fact", 1))], p, "chase"))
    assert (Na, Nb) == (Q(1, 40), Q(1, 20))
    assert rank.prior(rank.DIRECT, "action", "pricing", "chase") == 0
    with pytest.raises(Invalid, match="no prior"):
        rank.prior(rank.Profile("p", prior=True, P={("action", "pricing", "chase"): Q(1, 10)}), "note", None, "chase")


@pytest.mark.parametrize("bad", [
    lambda: rank.meaning(1, 1, 0), lambda: rank.relevance(2, 0, 0), lambda: rank.relevance(0, None, Q(3, 2)), lambda: rank.score(Q(11, 10), 0),
    lambda: rank.score(0, 0, Q(2, 10)), lambda: rank.score(0, 0, 0, Q(1, 10)), lambda: rank.score(0, 0, a=-1), lambda: rank.q(float("nan")),
    lambda: rank.Profile("x", w={("BELONGS_TO", "out", "i"): 1}), lambda: rank.Profile("x", w={("RELATED_TO", "out", "i"): 2}),
    lambda: rank.Profile("x", P={("a", None, "i"): Q(1, 5)}),
    lambda: rank.select([{"id": 1, "tokens": 1, "must": False}] * 2, lambda f: 0, 5), lambda: rank.select([{"id": -1, "tokens": 1, "must": False}], lambda f: 0, 5),
    lambda: rank.select([{"id": 1, "tokens": -1, "must": False}], lambda f: 0, 5), lambda: rank.select([], lambda f: 0, 1.5)])
def test_boundaries_refuse_what_the_model_assumes_away(bad):
    with pytest.raises(Invalid):
        bad()


# ---------- selection ----------
def select_case(rng):
    ids = rng.sample(range(40), rng.randint(0, 12))
    items = [{"id": i, "tokens": rng.choice([0, 1, 3, 5, 8, 13]), "must": rng.random() < 0.25} for i in ids]
    scores = {i: rng.choice([Q(0), Q(1, 2), Q(1, 3), Q(7, 10), rq(rng, -1, 2)]) for i in ids}                  # many ties
    return items, scores, rng.choice([-10, -1, 0, 1, 5, 12, 30, 200])


def test_select_matches_cairn():
    rng = random.Random(9)
    cases = [select_case(rng) for _ in range(400)]
    cases.append(([{"id": 5, "tokens": 9, "must": True}, {"id": 2, "tokens": 9, "must": True}, {"id": 3, "tokens": 0, "must": False},
                   {"id": 4, "tokens": 1, "must": False}], {3: Q(0), 4: Q(1)}, -5))                              # unsorted must, 0-token optional
    reqs = [{"kind": "select", "budget": b, "items": [{**f, "score": R(s.get(f["id"], 0))} for f in items]} for items, s, b in cases]
    for (items, s, b), o in zip(cases, oracle(*reqs), strict=True):
        def score_of(f):
            assert not f["must"], "score read for a must-show item"
            return s[f["id"]]
        reply, left, over = rank.select(items, score_of, b)
        assert [f["id"] for f in reply] == o["reply"] and [f["id"] for f in left] == o["left_out"]
        must = [f for f in items if f["must"]]
        assert over == (sum(f["tokens"] for f in must) > b) and o["must_tokens"] == sum(f["tokens"] for f in must)
        assert all(f in reply for f in must)                                                                    # C9
        assert sum(f["tokens"] for f in reply if not f["must"]) <= max(0, b - o["must_tokens"])                 # C10
        if sum(f["tokens"] for f in items) <= b:
            assert left == []                                                                                   # C11
        assert sorted(f["id"] for f in reply + left) == sorted(f["id"] for f in items)                         # C12
        for perm in (items[::-1], random.Random(len(items) + b).sample(items, len(items))):                     # C13
            assert rank.select(list(perm), score_of, b) == (reply, left, over)
    assert cases[-1] and [f["id"] for f in rank.select(cases[-1][0], lambda f: cases[-1][1][f["id"]], -5)[0]] == [2, 5, 3]


def test_adapter_end_to_end_against_cairn_with_the_approved_profiles():
    """Contributions from the starting strengths, written out by hand here, fed to Cairn; V, D, N, S compared."""
    n = lambda rel, d, D, key: {"rel": rel, "direction": d, "D": D, "source_key": key}
    ns = [n("DEPENDS_ON", "out", Q(1, 2), ("src", "m")), n("DEPENDS_ON", "in", 1, ("src", "m")), n("BLOCKS", "in", Q(3, 4), ("fact", 3)),
          n("RESOLVES", "out", 1, ("fact", 4)), n("RELATED_TO", "in", 1, ("fact", 5)), n("SHARED", "out", 1, ("fact", 6))]
    by_hand = [(("src", "m"), Q(4, 5) * Q(1, 2)), (("src", "m"), Q(2, 5)), (("fact", 3), Q(4, 5) * Q(3, 4)), (("fact", 4), Q(2, 5)),
               (("fact", 5), Q(1, 5)), (("fact", 6), Q(1, 10))]
    assert rank.contributions(ns, rank.BOTH, "chase") == by_hand == rank.contributions(ns, rank.LINKED, "answer")   # same for every intent
    keys = {k: i for i, k in enumerate(dict.fromkeys(k for k, _ in by_hand))}
    P = rank.prior(rank.BOTH, "action", "approval", "chase")
    assert P == rank.PMAX and rank.prior(rank.PRIORED, "note", "pricing", "answer") == 0 and rank.prior(rank.LINKED, "action", None, "x") == 0
    [o] = oracle({"kind": "score", "a": R(rank.A), "pmax": R(rank.PMAX), "lmax": R(rank.LMAX), "X": R(Q(1, 3)), "b": R(rank.B),
                  "c0": R(Q(1, 5)), "c1": R(Q(4, 5)), "cos": R(Q(1, 2)), "links": [[keys[k], R(x)] for k, x in by_hand], "P": R(P), "L": R(0)})
    V = rank.meaning(Q(1, 5), Q(4, 5), Q(1, 2)); D = rank.relevance(rank.B, V, Q(1, 3)); N = rank.support(rank.contributions(ns, rank.BOTH, "chase"))
    assert (V, D, N, rank.score(D, N, P)) == (F(o["V"]), F(o["D"]), F(o["N"]), F(o["S"]))


def test_profiles_are_frozen_copies_and_must_is_a_boolean():
    w = {("RELATED_TO", "out", "*"): Q(1, 5)}
    p = rank.Profile("f", neighbours=True, w=w)
    w[("RELATED_TO", "out", "*")] = 2
    assert p.strength("RELATED_TO", "out", "any") == Q(1, 5)
    with pytest.raises(TypeError):
        p.w[("RELATED_TO", "out", "*")] = 2
    P = {("action", "*", "*"): Q(1, 10), ("*", "*", "*"): 0}
    pp = rank.Profile("p", prior=True, P=P); P[("action", "*", "*")] = 1
    assert pp.prior_of("action", "x", "y") == Q(1, 10)
    with pytest.raises(TypeError):
        pp.P[("*", "*", "*")] = 1
    with pytest.raises(Invalid, match="boolean"):
        rank.select([{"id": 1, "tokens": 1, "must": "false"}], lambda f: 0, 5)
    assert rank.select(iter([{"id": 1, "tokens": 1, "must": False}]), lambda f: 0, 5)[0] == [{"id": 1, "tokens": 1, "must": False}]
