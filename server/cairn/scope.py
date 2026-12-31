"""Entity scope and the facts that must be shown (docs/retrieval-model.md).

What must be shown is decided from stored type, state, truth and links only: never from relevance, weights, links' strengths, a budget
or feedback. It can only protect what was recorded with the right type and links. A scope with a reference Cairn does not know is
incomplete, and says so: it never reads as "no holds". Any failure raises.
"""
from __future__ import annotations

from dataclasses import dataclass, field

from . import graph
from .graph import IN_EFFECT, read_tx

# Candidates, each fact once (by its node id): (1) facts of a known entity; (2) sources of an in-effect APPLIES_TO or BLOCKS edge to a
# known entity; (3) sources of an in-effect BLOCKS edge to a fact from (1) or (2). One hop. kg.current: not invalid, within its validity now.
CANDIDATES = f"""
WITH ent AS (SELECT id FROM kg.node WHERE kind='entity' AND ref = ANY(%(refs)s)),
base AS (SELECT f.node_id FROM kg.current f WHERE f.entity_id IN (SELECT id FROM ent)
         UNION SELECT e.src FROM kg.edge e JOIN kg.current f ON f.node_id=e.src
         WHERE e.rel IN ('APPLIES_TO','BLOCKS') AND e.dst IN (SELECT id FROM ent) AND {IN_EFFECT})
SELECT node_id FROM base
UNION SELECT e.src FROM kg.edge e JOIN kg.current f ON f.node_id=e.src
WHERE e.rel='BLOCKS' AND e.dst IN (SELECT node_id FROM base) AND {IN_EFFECT}"""

# An open action that stops something in the scope: an in-effect BLOCKS edge to a requested entity, or to a
# candidate fact that is not done or cancelled. The same for the scope's own actions and for actions of other entities: an action that
# blocks something outside the scope is ranked like any other fact, not must-show.
BLOCKING = f"""
SELECT DISTINCT e.src FROM kg.edge e JOIN kg.node t ON t.id=e.dst LEFT JOIN kg.current tf ON tf.node_id=e.dst 
WHERE e.rel='BLOCKS' AND e.src = ANY(%(ids)s) AND {IN_EFFECT}
  AND (t.kind='entity' OR (tf.node_id IS NOT NULL AND tf.state IS DISTINCT FROM 'done' AND tf.state IS DISTINCT FROM 'cancelled'))
  AND ((t.kind='entity' AND t.ref = ANY(%(refs)s)) OR e.dst = ANY(%(ids)s))"""


@dataclass
class Scope:
    refs: list[str]
    known: list[str]
    unresolved: list[str]                       # requested, but Cairn has no such entity
    candidates: list[dict] = field(default_factory=list)   # current facts: node_id, entity, key, type, state, truth, blocks
    as_of_event: int | None = None

    @property
    def complete(self) -> bool:
        """False when a requested entity is unknown: never read that as "no holds"."""
        return not self.unresolved


def must_show(f: dict) -> bool:
    """The rule, on one candidate's stored fields. `blocks`: it is the source of an in-effect BLOCKS edge to something in progress."""
    return ((f["type"] in ("hold", "blocker") and f["state"] == "open") or f["truth"] == "contradicted"
            or (f["type"] == "action" and f["state"] == "open" and bool(f["blocks"])))


def read(refs: list[str], c=None) -> Scope:
    """The scope of these entity refs in one snapshot. Pass `c` to read inside a caller's transaction (`brief`); it must come from
    graph.read_tx, else the read is refused.
    The snapshot is settled at its own moment (graph.read_tx): no date has passed in it that an event has not yet recorded."""
    refs = list(dict.fromkeys(str(r).strip() for r in refs))  # a blank ref stays: it is unresolved, never silently dropped
    if c is None:
        with read_tx() as c:
            return read(refs, c)
    if not graph.settled(c):
        raise graph.Conflict("scope.read needs a connection from graph.read_tx (a settled snapshot)")
    known = {r["ref"] for r in c.execute("SELECT ref FROM kg.node WHERE kind='entity' AND ref = ANY(%s)", (refs,))}
    scoped = sorted(known)
    ids = [r["node_id"] for r in c.execute(CANDIDATES, {"refs": scoped})]
    blocks = {r["src"] for r in c.execute(BLOCKING, {"ids": ids, "refs": scoped})}
    rows = c.execute("""SELECT f.node_id, f.entity, f.key, f.type, f.state, f.truth, f.rev_id FROM kg.current f
                        WHERE f.node_id = ANY(%s) ORDER BY f.node_id""", (ids,)).fetchall()
    head = c.execute("SELECT event_id FROM kg.head").fetchone()["event_id"]
    return Scope(refs, [r for r in refs if r in known], [r for r in refs if r not in known],
                 [{**r, "blocks": r["node_id"] in blocks} for r in rows], head)


def mandatory(scope: Scope) -> list[dict]:
    """Must-show candidates, by node id. Takes the scope only: no score, weight, relevance, budget or feedback can reach it."""
    return [f for f in scope.candidates if must_show(f)]
