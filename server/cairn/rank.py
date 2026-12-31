"""Score and budgeted selection (docs/retrieval-model.md), as defined in formal/ (`Score.lean`, `Support.lean`, `Learn.lean`,
`Select.lean`). Pure functions on exact fractions: no SQL, no I/O. `brief` gathers the inputs.

S = D + a N + P + L.  D = b V + (1 - b) X, V = clip01((cos - c0) / (c1 - c0)).  N = 1 - prod(1 - x) over the three largest x, one per
source key, x = w[rel, direction, intent] * D(neighbour).  Learning is off here: L = 0 unless a caller passes a validated value.

Values the design leaves open (link strengths w, priors P, c0, c1, b, the weighting of X) are not chosen here. They come in a `Profile`;
a component that is on needs an entry for every key it is asked for, and a missing entry is an error, never 0. The only built-in profile is
`DIRECT` (no neighbours, no prior): S = D. Tests: tests/test_rank.py, against Cairn's own definitions.
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field
from fractions import Fraction as Q
from types import MappingProxyType

from .graph import Invalid

A, PMAX, LMAX = Q(1, 5), Q(1, 10), Q(1, 20)  # starting caps; a D gap of more than 1/2 always wins (Cairn C5)
B = Q(1, 2)  # blend of meaning and words in D: balanced to start; c0 and c1 are measured (benchmarks/brief/calibrate.py)
SUPPORTING = ("DEPENDS_ON", "BLOCKS", "RESOLVES", "RELATED_TO", "SHARED")  # SHARED: about the same entity of a shared type (settings), derived, never stored
NO_SUPPORT = ("BELONGS_TO", "SUPPORTED_BY", "CONTRADICTS", "APPLIES_TO")
DIRECTIONS = ("out", "in")  # out: this fact -> neighbour (what it depends on); in: neighbour -> this fact


def q(x, name="value") -> Q:
    """Exact fraction; a float (e.g. a cosine from pgvector) converts exactly. NaN and infinities are refused."""
    if isinstance(x, bool) or x is None:
        raise Invalid(f"{name} must be a number")
    if isinstance(x, float) and not math.isfinite(x):
        raise Invalid(f"{name} must be finite")
    return Q(x)


def _unit(x, name) -> Q:
    x = q(x, name)
    if not 0 <= x <= 1:
        raise Invalid(f"{name} must be in [0, 1]")
    return x


def clip01(x: Q) -> Q:
    return max(Q(0), min(x, Q(1)))


def meaning(c0, c1, cos) -> Q:
    """V. c0: typical cosine of unrelated pairs, c1: of matching pairs (from a development set; not fixed here)."""
    c0, c1, cos = q(c0, "c0"), q(c1, "c1"), q(cos, "cos")
    if not c0 < c1:
        raise Invalid("c0 must be below c1")
    return clip01((cos - c0) / (c1 - c0))


def relevance(b, V, X) -> Q:
    """D. V None (no embedding): D = X, which is relevance(0, 0, X); the caller says that it fell back to words and codes."""
    X = _unit(X, "X")
    if V is None:
        return X
    b = _unit(b, "b")
    return b * _unit(V, "V") + (1 - b) * X


def combine(a: Q, b: Q) -> Q:
    return 1 - (1 - a) * (1 - b)


def support(links) -> Q:
    """N from (source_key, x) pairs: the largest x per key, the three largest of those, 1 - prod(1 - x). No cutoff by degree."""
    best = {}
    for k, x in links:
        x = _unit(x, "x")
        best[k] = max(best.get(k, Q(0)), x)
    out = Q(0)
    for x in reversed(sorted(best.values(), reverse=True)[:3]):  # Cairn folds from the right; combine is order-free anyway
        out = combine(x, out)
    return out


@dataclass(frozen=True)
class Profile:
    """Which components are on, and their hand-set values. A named choice, logged with each read."""
    name: str
    neighbours: bool = False
    prior: bool = False
    w: dict = field(default_factory=dict)  # (rel, direction, intent) -> [0, 1]; intent "*": every intent
    P: dict = field(default_factory=dict)  # (type, topic, intent) -> [-PMAX, PMAX]; "*" in topic and intent: any

    def __post_init__(self):
        w, P = {}, {}
        for k, v in dict(self.w).items():
            rel, d, _ = k
            if rel not in SUPPORTING or d not in DIRECTIONS:
                raise Invalid(f"no link strength for {rel} {d}: only {SUPPORTING}, {DIRECTIONS}")
            w[k] = _unit(v, f"w[{rel}, {d}]")
        for k, v in dict(self.P).items():
            P[k] = q(v, f"P{k}")
            if not -PMAX <= P[k] <= PMAX:
                raise Invalid(f"P{k} must be within ±{PMAX}")
        object.__setattr__(self, "w", MappingProxyType(w)); object.__setattr__(self, "P", MappingProxyType(P))  # validated copies, read-only

    def strength(self, rel, d, intent) -> Q:
        for k in ((rel, d, intent), (rel, d, "*")):
            if k in self.w:
                return self.w[k]
        raise Invalid(f"profile {self.name} has no link strength for {(rel, d, intent)}")

    def prior_of(self, typ, topic, intent) -> Q:
        for k in ((typ, topic, intent), (typ, "*", "*"), ("*", "*", "*")):
            if k in self.P:
                return self.P[k]
        raise Invalid(f"profile {self.name} has no prior for {(typ, topic, intent)}")


# Hand-set starting values, the same for every intent until a benchmark shows otherwise. Directions as seen from the
# scored fact: DEPENDS_ON out = towards its prerequisite; BLOCKS out = towards what it blocks; RESOLVES out = towards what it resolves.
W = {("DEPENDS_ON", "out", "*"): Q(4, 5), ("DEPENDS_ON", "in", "*"): Q(2, 5),
     ("BLOCKS", "in", "*"): Q(4, 5), ("BLOCKS", "out", "*"): Q(2, 5),
     ("RESOLVES", "in", "*"): Q(4, 5), ("RESOLVES", "out", "*"): Q(2, 5),
     ("RELATED_TO", "out", "*"): Q(1, 5), ("RELATED_TO", "in", "*"): Q(1, 5),
     ("SHARED", "out", "*"): Q(1, 10), ("SHARED", "in", "*"): Q(1, 10)}
# Prior variant: +0.10 for open actions (finished actions never reach ranking), 0 otherwise.
PRIOR = {("action", "*", "*"): PMAX, ("*", "*", "*"): Q(0)}
DIRECT = Profile("direct")                                       # neutral reference: S = D (P = 0, L = 0)
PRIORED = Profile("prior", prior=True, P=PRIOR)
LINKED = Profile("neighbours", neighbours=True, w=W)
BOTH = Profile("prior+neighbours", neighbours=True, prior=True, w=W, P=PRIOR)
PROFILES = {p.name: p for p in (DIRECT, PRIORED, LINKED, BOTH)}


def contributions(neighbours, profile: Profile, intent: str):
    """(source_key, x) for each neighbour that may support. A neighbour: {rel, direction, D, truth, invalid, source_key}. Its own D only,
    never its score, so nothing circulates. Contradicted, unverified or no longer valid neighbours give nothing."""
    if not profile.neighbours:
        return []
    out = []
    for n in neighbours:
        if n["rel"] in NO_SUPPORT:
            continue
        if n["rel"] not in SUPPORTING or n["direction"] not in DIRECTIONS:
            raise Invalid(f"unknown link {n['rel']} {n['direction']}")
        if n.get("invalid") or n.get("truth", "recorded") != "recorded":
            continue
        out.append((n["source_key"], profile.strength(n["rel"], n["direction"], intent) * _unit(n["D"], "neighbour D")))
    return out


def prior(profile: Profile, typ, topic, intent) -> Q:
    return profile.prior_of(typ, topic, intent) if profile.prior else Q(0)


def score(D, N, P=0, L=0, a=A, pmax=PMAX, lmax=LMAX) -> Q:
    """S, with every term checked against its range (Cairn Terms.Ok)."""
    a, pmax, lmax = q(a, "a"), q(pmax, "Pmax"), q(lmax, "Lmax")
    if min(a, pmax, lmax) < 0:
        raise Invalid("caps must be non-negative")
    D, N, P, L = _unit(D, "D"), _unit(N, "N"), q(P, "P"), q(L, "L")
    if abs(P) > pmax or abs(L) > lmax:
        raise Invalid("P or L outside its cap")
    return D + a * N + P + L


# Learning prior: the intent's mean starts at a / (a + b) = 1/5 with weight a + b = 5; a kind's rate
# is pulled towards the mean with weight s = 20. In Cairn's terms: Prior(s0 = 5, r0 = 1/5, s = 20).
S0, R0, S_KIND = Q(5), Q(1, 5), Q(20)


def learned(n: int, u: int, nI: int, uI: int, s0=S0, r0=R0, s=S_KIND, lmax=LMAX) -> Q:
    """Cairn `learned` (Learn.lean): L = Lmax (rate - mean) / (rate + mean). n, u: this kind shown / needed for the intent; nI, uI: all
    kinds of the intent. Exactly 0 without data (C7), strictly inside ±Lmax, rising with u (C8). Counts must be consistent (Counts.Ok)."""
    for x in (n, u, nI, uI):
        if not isinstance(x, int) or isinstance(x, bool) or x < 0:
            raise Invalid("counts must be non-negative integers")
    if not (u <= n and u <= uI and uI + n <= nI + u):
        raise Invalid("inconsistent counts: needed more often than shown")
    s0, r0, s, lmax = q(s0, "s0"), q(r0, "r0"), q(s, "s"), q(lmax, "Lmax")
    if not (s0 > 0 and 0 < r0 < 1 and s > 0 and lmax >= 0):
        raise Invalid("prior out of range")
    mean = (uI + s0 * r0) / (nI + s0)
    rate = (u + s * mean) / (n + s)
    return lmax * ((rate - mean) / (rate + mean))


def select(items, score_of, budget: int):
    """Cairn `reply` and `leftOut`. items: {id, tokens, must}; ids unique, ids and tokens non-negative ints. score_of(item) is called only
    for optional items. Returns (reply, left_out, over_budget): must-show by id, then what fit, in score order (ties: smaller id)."""
    if not isinstance(budget, int) or isinstance(budget, bool):
        raise Invalid("budget must be an integer")
    items = list(items)
    ids = [f["id"] for f in items]
    for f in items:
        if not isinstance(f["must"], bool):
            raise Invalid("must must be a boolean")
        for k in ("id", "tokens"):
            if not isinstance(f[k], int) or isinstance(f[k], bool) or f[k] < 0:
                raise Invalid(f"{k} must be a non-negative integer")
    if len(set(ids)) != len(ids):
        raise Invalid("item ids must be unique")
    must = sorted((f for f in items if f["must"]), key=lambda f: f["id"])
    scored = [(q(score_of(f), "score"), f) for f in items if not f["must"]]
    optional = [f for s, f in sorted(scored, key=lambda p: (-p[0], p[1]["id"]))]
    must_tokens = sum(f["tokens"] for f in must)
    room, taken, left = max(0, budget - must_tokens), [], []
    for f in optional:
        if f["tokens"] <= room:
            taken.append(f); room -= f["tokens"]
        else:
            left.append(f)
    return must + taken, left, must_tokens > budget
