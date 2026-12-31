"""Learned weights per kind of fact and intent (docs/retrieval-model.md, formal/ Learn.lean). Offline only.

counts() reads the usage log: a showing is a fact `brief` returned that was not must-show, in a current (not historical), successful read
with an intent; it was needed when explicit feedback says so (`needed`, or `corrected_needed` via review: only that route is a person's judgement) and no person marked it
irrelevant. Facts fetched after being left out are not showings of that read, so they count in neither n nor u. Kind = the fact's current
(type, topic). compute() applies rank.learned; publish() stores a new numbered version; activate() moves the one pointer with a
compare-and-set. Provenance: counts() uses only genuine observations by default (observation_source 'agent' or 'human');
generated-test, synthetic-benchmark and unclassified (pre-column) rows are excluded and only reported by provenance(); feedback with
via 'review' (a person's correction) and no label counts as 'human'. A version built with any excluded row is synthetic and can never be activated; activation also needs a person's reviewed_provenance and a
benchmark reference. The software labels sources; it does not prove that any event is genuine. Nothing here runs by itself, and learning stays off until a person activates a version built from real observations.
"""
from __future__ import annotations

import json
from fractions import Fraction as Q

from . import db, rank
from .graph import Invalid

COUNTS = """
WITH shown AS (
  SELECT rf.retrieval_id, rf.rev_id, rf.fact_id, r.intent FROM usage.retrieval_fact rf JOIN usage.retrieval r ON r.id = rf.retrieval_id
  WHERE r.tool = 'brief' AND r.ok AND NOT r.historical AND NOT rf.mandatory AND r.intent IS NOT NULL
    AND r.at >= %(since)s AND r.at < %(until)s AND (NOT %(genuine)s OR r.observation_source IN ('agent', 'human'))),
fb AS (SELECT retrieval_id, rev_id, bool_or(kind = 'needed' OR (kind = 'corrected_needed' AND via = 'review')) AS needed,
              bool_or(kind = 'corrected_irrelevant' AND via = 'review') AS irrelevant
       FROM usage.retrieval_feedback WHERE NOT %(genuine)s OR coalesce(observation_source, CASE WHEN via = 'review' THEN 'human' END)
                                                                IN ('agent', 'human') GROUP BY 1, 2)
SELECT f.type, coalesce(f.topic, '') AS topic, s.intent, count(*) AS n,
       count(*) FILTER (WHERE fb.needed AND NOT fb.irrelevant) AS u
FROM shown s JOIN kg.fact f ON f.node_id = s.fact_id LEFT JOIN fb ON fb.retrieval_id = s.retrieval_id AND fb.rev_id = s.rev_id
GROUP BY 1, 2, 3 ORDER BY 1, 2, 3"""


GENUINE = ("agent", "human")
PROVENANCE = """
SELECT 'showings' AS what, coalesce(r.observation_source, 'unclassified') AS source, count(*) AS n
  FROM usage.retrieval_fact rf JOIN usage.retrieval r ON r.id = rf.retrieval_id
 WHERE r.tool = 'brief' AND r.ok AND NOT r.historical AND NOT rf.mandatory AND r.intent IS NOT NULL AND r.at >= %(since)s AND r.at < %(until)s
 GROUP BY 1, 2
UNION ALL
SELECT 'feedback:' || fb.kind || ':' || fb.via, coalesce(fb.observation_source, CASE WHEN fb.via = 'review' THEN 'human' END, 'unclassified'), count(*)
  FROM usage.retrieval_feedback fb JOIN usage.retrieval r ON r.id = fb.retrieval_id
 WHERE r.tool = 'brief' AND r.at >= %(since)s AND r.at < %(until)s GROUP BY 1, 2 ORDER BY 1, 2"""


def provenance(since, until, c=None) -> dict:
    """{what: {source: count}} for the window: showings and each feedback kind by observation source (unclassified = before labels)."""
    if c is None:
        with db.connect() as c:
            return provenance(since, until, c)
    out = {}
    for r in c.execute(PROVENANCE, {"since": since, "until": until}):
        out.setdefault(r["what"], {})[r["source"]] = r["n"]
    return out


def genuine_only(prov) -> bool:
    """True only with evidence: some showings, and every source of every counted observation is agent or human."""
    if not isinstance(prov, dict) or not isinstance(prov.get("showings"), dict):
        return False
    n = lambda x: isinstance(x, int) and not isinstance(x, bool) and x > 0
    return any(n(x) for x in prov["showings"].values()) and \
        all(isinstance(v, dict) and all(src in GENUINE and n(x) for src, x in v.items()) for v in prov.values())


def counts(since, until, c=None, genuine: bool = True) -> list[list]:
    """[[type, topic, intent, n, u, nI, uI], ...] for reads in [since, until): the moving window. genuine=False includes every source
    (tests, benchmarks): a version built that way must be published as synthetic."""
    if c is None:
        with db.connect() as c:
            return counts(since, until, c, genuine)
    rows = c.execute(COUNTS, {"since": since, "until": until, "genuine": genuine}).fetchall()
    tot = {}
    for r in rows:
        t = tot.setdefault(r["intent"], [0, 0]); t[0] += r["n"]; t[1] += r["u"]
    return [[r["type"], r["topic"], r["intent"], r["n"], r["u"], *tot[r["intent"]]] for r in rows]


def compute(cs: list[list]) -> list[list]:
    """[[type, topic, intent, L], ...], L exact (rank.learned with its prior and Lmax)."""
    return [[t, p, i, rank.learned(n, u, nI, uI)] for t, p, i, n, u, nI, uI in cs]


def _R(x: Q) -> list[int]:
    return [x.numerator, x.denominator]


def publish(cs: list[list], by: str, synthetic: bool, params: dict, expected_version: int, provenance: dict | None = None,
            benchmark_ref: str | None = None) -> int:
    """Store a new version; expected_version is the number it must get (the last one + 1), so two publishers cannot both succeed.
    provenance: what the counts were computed from (provenance()). Counts that include non-genuine sources make the version synthetic,
    whatever the caller says; unknown provenance also does."""
    if provenance is None or not genuine_only(provenance) or not params.get("genuine_only", False):
        synthetic = True
    w = compute(cs)
    with db.connect() as c:
        last = c.execute("SELECT coalesce(max(version), 0) AS v FROM usage.weights").fetchone()["v"]
        if expected_version != last + 1:
            raise db.Conflict(f"the next version is {last + 1}, not {expected_version}")
        c.execute("""INSERT INTO usage.weights (version, created_by, synthetic, params, counts, weights, provenance, benchmark_ref)
                     VALUES (%s,%s,%s,%s,%s,%s,%s,%s)""",
                  (expected_version, by, synthetic, json.dumps({**params, "s0": str(rank.S0), "r0": str(rank.R0), "s": str(rank.S_KIND),
                                                                "lmax": str(rank.LMAX)}, default=str),
                   json.dumps(cs), json.dumps([[t, p, i, _R(L)] for t, p, i, L in w]), json.dumps(provenance), benchmark_ref))
        return expected_version


def activate(version: int | None, expected_revision: int, by: str, reviewed_provenance: bool = False) -> int:
    """Point brief at a version (None: learning off). Compare-and-set on the pointer's revision; a synthetic version is refused, always.
    Turning a version on also needs reviewed_provenance (a person reviewed its provenance and benchmark) and a benchmark reference on it.
    A person's decision: no tool or schedule calls this."""
    with db.connect() as c:
        cur = c.execute("SELECT * FROM usage.weights_active FOR UPDATE").fetchone()
        if cur["revision"] != expected_revision:
            raise db.Conflict(f"the pointer is at revision {cur['revision']}, not {expected_revision}")
        if version is not None:
            v = c.execute("SELECT synthetic, provenance, benchmark_ref FROM usage.weights WHERE version=%s", (version,)).fetchone()
            if v is None:
                raise Invalid(f"no weights version {version}")
            if v["synthetic"]:
                raise Invalid(f"weights version {version} comes from synthetic observations and cannot be activated")
            if v["provenance"] is None or not genuine_only(v["provenance"]):
                raise Invalid(f"weights version {version} has no genuine-only provenance and cannot be activated")
            if not v["benchmark_ref"]:
                raise Invalid(f"weights version {version} names no benchmark result to review")
            if not reviewed_provenance:
                raise Invalid("activation needs reviewed_provenance: a person reviewed this version's observation sources and benchmark")
        c.execute("UPDATE usage.weights_active SET version=%s, revision=revision+1, changed_at=now(), changed_by=%s", (version, by))
        return expected_revision + 1


def active(c) -> tuple[int | None, dict]:
    """In the caller's snapshot: (version, {(type, topic, intent): L}); (None, {}) when learning is off."""
    r = c.execute("SELECT a.version, w.weights FROM usage.weights_active a LEFT JOIN usage.weights w ON w.version = a.version").fetchone()
    if not r or r["version"] is None:
        return None, {}
    return r["version"], {(t, p, i): Q(n, d) for t, p, i, (n, d) in r["weights"]}
