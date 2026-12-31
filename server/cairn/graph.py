"""Cairn knowledge graph: atomic change sets, truth maintenance and event history.

Every write is one call to commit(): it locks HEAD, checks versions, applies all operations, updates dependent
conclusions, appends one event and moves HEAD, in one transaction. Nothing is visible until all of it is.
Text lives once, in public.facts (revisions), public.episodes and kg.document. The graph refers to it.
"""
from __future__ import annotations

import contextlib
import datetime as dt
import difflib
import hashlib
import json
import re
import time
import weakref

from psycopg.types.json import Jsonb

from . import db, linking, vectors
from .db import Conflict

TYPES = {"note", "attribute", "action", "blocker", "hold", "decision", "conclusion"}
STATEFUL = {"action", "blocker", "hold"}
FIELDS = ("type", "state", "waiting_on", "owner", "topic", "due_on", "rule", "occurred_at", "valid_from", "valid_to")
TRACKED = FIELDS + ("waiting", "rev_id", "truth", "invalid", "verified_at", "verified_by")
MAX_ATOMIC = 600    # characters. Longer text is a document, or several facts; only a 'note' may be longer
MAX_AFFECTED = 2000  # more dependents than this is a modelling error: the change set is refused, never cut short
KEY_RE = re.compile(r"[^\s/][^/\n]{0,119}")


class Invalid(ValueError):
    """The request is wrong and nothing was written."""


def norm_ref(kind: str, ref: str) -> str:
    """Canonical identity of a piece of evidence. Message-ids lose '<>' so every spelling is one node."""
    ref = " ".join(str(ref).split())
    return f"{kind}:{ref.strip('<>') if kind == 'email' else ref}"


def _time(v, name):
    if v is None or isinstance(v, dt.datetime):
        return v
    try:
        t = dt.datetime.fromisoformat(str(v).replace("Z", "+00:00"))
    except ValueError as e:
        raise Invalid(f"{name}: not an ISO date or time: {v}") from e
    return t if t.tzinfo else t.replace(tzinfo=dt.timezone.utc)


def _plain(v):
    return v.isoformat() if isinstance(v, (dt.datetime, dt.date)) else v


IN_EFFECT = "e.closed_by IS NULL AND (e.valid_from IS NULL OR e.valid_from <= now()) AND (e.valid_to IS NULL OR e.valid_to > now())"  # of kg.edge e


class Tx:
    """One open change set. Use only inside commit()."""

    def __init__(self, c, event_id: int, user: str, occurred_at):
        self.c, self.event, self.user, self.occurred_at = c, event_id, user, occurred_at
        self.ord, self.result, self.touched, self.new_text = 0, [], {}, []
        self.recompute, self.restated = set(), set()  # conclusions to recompute; facts this change set itself confirmed
        self.rebased, self.limited = set(), True      # conclusions whose dependencies started or ended by date; enforce MAX_AFFECTED
        self.now = c.execute("SELECT now() AS t").fetchone()["t"]

    # ----- helpers
    def node(self, kind, ref):
        r = self.c.execute("INSERT INTO kg.node (kind, ref) VALUES (%s,%s) ON CONFLICT (kind, ref) DO NOTHING RETURNING id", (kind, ref)).fetchone()
        return (r or self.c.execute("SELECT id FROM kg.node WHERE kind=%s AND ref=%s", (kind, ref)).fetchone())["id"]

    def find(self, ref, create_evidence=False):
        """'fact:project:a/key', 'entity:project:a', 'evidence:email:<id>', 'document:<ref>', 'episode:<id>'."""
        kind, _, rest = str(ref).partition(":")
        if kind == "evidence":
            k, _, r = rest.partition(":"); rest = norm_ref(k, r)
            if create_evidence and r:
                return self.node("evidence", rest), kind
        if kind == "entity" and rest:
            return self.node("entity", rest), kind
        row = self.c.execute("SELECT id FROM kg.node WHERE kind=%s AND ref=%s", (kind, rest)).fetchone()
        if not row:
            raise Invalid(f"unknown node {ref!r}")
        return row["id"], kind

    def fact(self, ref):
        ref = str(ref).removeprefix("fact:")
        f = self.c.execute("SELECT f.*, n.ref FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.kind='fact' AND n.ref=%s", (ref,)).fetchone()
        if not f:
            raise Invalid(f"unknown fact {ref!r}")
        return f

    def fact_by_id(self, node_id):
        return self.c.execute("SELECT f.*, n.ref FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE f.node_id=%s", (node_id,)).fetchone()

    def log(self, op, node_id=None, edge_id=None, delta=None, reason=None):
        self.ord += 1
        self.c.execute("INSERT INTO kg.change (event_id, ord, op, node_id, edge_id, delta, reason) VALUES (%s,%s,%s,%s,%s,%s,%s)",
                       (self.event, self.ord, op, node_id, edge_id, Jsonb(delta or {}), reason))

    def check_version(self, f, op):
        """Facts this same change set already touched are ours; anything else must be unchanged since it was read."""
        if f["node_id"] in self.touched and self.touched[f["node_id"]] == "op":
            return
        if "expected_head" in op and "expected_version" not in op:  # record() callers know only the revision id
            if op["expected_head"] != f["rev_id"]:
                raise Conflict(f"head of {f['ref']} is {f['rev_id']}, not {op['expected_head']}; re-read with get_state/history and retry")
        elif op.get("expected_version") != f["event_id"]:
            raise Conflict(f"{f['ref']} is at version {f['event_id']}, not {op.get('expected_version')}; re-read and retry")

    def update(self, f, op, new: dict, reason=None, by="op"):
        delta = {k: [_plain(f[k]), _plain(v)] for k, v in new.items() if f[k] != v}
        if not delta:
            return False
        cols = ", ".join(f"{k}=%({k})s" for k in new)
        self.c.execute(f"UPDATE kg.fact SET {cols}, event_id=%(_e)s WHERE node_id=%(_n)s", {**new, "_e": self.event, "_n": f["node_id"]})
        self.log(op, f["node_id"], delta=delta, reason=reason)
        if self.touched.get(f["node_id"]) != "op":
            self.touched[f["node_id"]] = by
        return True

    def revision(self, entity, key, value, data, sources, supersedes):
        r = self.c.execute("""INSERT INTO facts (entity, key, value, data, supersedes_id, recorded_by, sources)
                              VALUES (%s,%s,%s,%s,%s,%s,%s) RETURNING id, recorded_at""",
                           (entity, key, value, Jsonb(data) if data is not None else None, supersedes, self.user, Jsonb(sources or []))).fetchone()
        return r

    def support(self, rev_id, sources):
        for s in sources or []:
            if not isinstance(s, dict) or not s.get("ref"):
                raise Invalid("each source needs at least a 'ref'")
            self.c.execute("INSERT INTO kg.support VALUES (%s,%s,%s) ON CONFLICT DO NOTHING",
                           (rev_id, self.node("evidence", norm_ref(s.get("kind") or "note", s["ref"])), self.event))

    def fields(self, op, base=None):
        new = {k: op[k] for k in FIELDS if k in op}
        for k in ("occurred_at", "valid_from", "valid_to"):
            if k in new:
                new[k] = _time(new[k], k)
        if new.get("due_on") and not isinstance(new["due_on"], dt.date):
            try:
                new["due_on"] = dt.date.fromisoformat(str(new["due_on"]))
            except ValueError as e:
                raise Invalid(f"due_on: not a date: {new['due_on']}") from e
        for k in ("waiting_on", "owner", "topic"):
            if new.get(k):
                new[k] = str(new[k]).strip().lower()
        typ = new.get("type", (base or {}).get("type", "note"))
        if typ not in TYPES:
            raise Invalid(f"type must be one of {sorted(TYPES)}")
        state = new.get("state", (base or {}).get("state"))
        if typ in STATEFUL and state is None:
            new["state"] = "open"
        elif typ in STATEFUL and state not in ("open", "done", "cancelled"):
            raise Invalid("state must be open, done or cancelled")
        elif typ not in STATEFUL and state is not None:
            raise Invalid(f"a {typ} has no state; use type action, blocker or hold")
        if new.get("rule") and (typ != "conclusion" or new["rule"] not in ("all_closed", "any_open")):
            raise Invalid("rule must be all_closed or any_open, on a conclusion")
        if "valid_from" in new:
            new["waiting"] = (new["valid_from"] is not None and new["valid_from"] > self.now) or None
            if new["waiting"] and base and not base["waiting"]:
                raise Invalid("this fact holds now, and a future valid_from would remove it until then: assert what comes later under its own key, and give this one a valid_to")
        return new

    @staticmethod
    def atomic(typ, value):
        """A typed fact says one thing. Blocks of text would bring back the problem this graph replaces."""
        if typ != "note" and (len(value) > MAX_ATOMIC or re.search(r"\n\s*(?:[-*]|\d+[.)])\s.*\n\s*(?:[-*]|\d+[.)])\s|\bEarlier:", value)):
            raise Invalid(f"a {typ} must state one thing in at most {MAX_ATOMIC} characters, without lists or pasted history: split it into several facts, or use a document")

    @staticmethod
    def long_note(typ, value):
        """A note may be long, but filters cannot see into it, so the writer is told."""
        if typ == "note" and len(value) > MAX_ATOMIC:
            return {"warning": f"saved as one note of {len(value)} characters, which no filter can see inside: record each open request, hold, decision or property "
                               f"as its own typed fact (at most {MAX_ATOMIC} characters), or long text as a document"}
        return {}

    # ----- operations
    def op_assert(self, op):
        entity, key, value = (str(op.get(k) or "").strip() for k in ("entity", "key", "value"))
        if not re.fullmatch(r"[a-z_]+:\S.*", entity) or "/" in entity or not KEY_RE.fullmatch(key) or not value:
            raise Invalid("assert needs entity 'type:name' (no '/'), a key without '/', and a value")
        new = self.fields(op)
        new.setdefault("type", "note"); new.setdefault("occurred_at", self.occurred_at)
        self.atomic(new["type"], value)
        ref = f"{entity}/{key}"
        node = self.node("fact", ref); f = self.fact_by_id(node)
        if f and f["invalid"] is None and (f["valid_to"] is None or f["valid_to"] > self.now):
            later = f" (it starts {f['valid_from']:%Y-%m-%d}; use another key for what holds until then)" if f["waiting"] else ""
            raise Conflict(f"{ref} already exists, at version {f['event_id']}{later}. Read it, then to change its text use op \"revise\" with "
                           f"fact \"{ref}\" and expected_version {f['event_id']} (record: expected_head {f['rev_id']}); to change only its state use op \"set\"")
        if op.get("expected_version") is not None or op.get("expected_head") is not None:
            raise Invalid(f"{ref} does not exist now, so there is no version to expect: leave out expected_version and expected_head to assert it")
        r = self.revision(entity, key, value, op.get("data"), op.get("sources"), f["rev_id"] if f else None)
        self.support(r["id"], op.get("sources"))
        if op.get("verified"):
            new.update(verified_at=dt.datetime.now(dt.timezone.utc), verified_by=self.user)
        if f:  # established again after being retracted or expired: same identity, next revision
            blank = {k: None for k in ("state", "waiting_on", "owner", "topic", "due_on", "rule", "valid_from", "valid_to", "waiting", "verified_at", "verified_by")}
            self.update(f, "reassert", {**blank, **new, "rev_id": r["id"], "truth": "recorded", "invalid": None})
        else:
            cols = {**new, "rev_id": r["id"], "entity_id": self.node("entity", entity)}
            self.c.execute(f"INSERT INTO kg.fact (node_id, key, event_id, {', '.join(cols)}) VALUES (%s,%s,%s{',%s' * len(cols)})",
                           (node, key, self.event, *cols.values()))
            self.log("assert", node, delta={k: [None, _plain(v)] for k, v in cols.items() if v is not None and k != "entity_id"})
            self.touched[node] = "op"
        self.new_text.append(("fact", node, r["id"], entity, key, value)); self.restated.add(node)
        self.relink(node)
        if new.get("rule"):
            self.recompute.add(node)
        for d in op.get("depends_on") or []:
            self.op_link({"src": f"fact:{ref}", "rel": "DEPENDS_ON", "dst": d if str(d).startswith("fact:") else f"fact:{d}"})
        return {"fact": ref, "id": r["id"], "supersedes_id": f["rev_id"] if f else None, "recorded_at": r["recorded_at"], **self.long_note(new["type"], value)}

    def op_revise(self, op):
        f = self.fact(op.get("fact")); self.check_version(f, op)
        if f["invalid"]:
            raise Conflict(f"{f['ref']} is {f['invalid']}; use assert to establish it again")
        value = str(op.get("value") or "").strip()
        if not value:
            raise Invalid("revise needs a value; use set to change only state, or retract")
        old = self.c.execute("SELECT * FROM facts WHERE id=%s", (f["rev_id"],)).fetchone()
        new = self.fields(op, f)
        self.atomic(new.get("type", f["type"]), value)
        when = new.get("occurred_at") or self.occurred_at
        if when:
            new["occurred_at"] = when
        if when and f["occurred_at"] and when < f["occurred_at"]:
            return self.late(f, old, op, value, when)
        self.restated.add(f["node_id"])
        data = op.get("data")
        same = value == old["value"] and ("data" not in op or data == old["data"])
        if same:  # nothing new to store: keep the revision, add the evidence
            self.support(f["rev_id"], op.get("sources"))
            self.update(f, "set", {k: v for k, v in new.items() if k != "occurred_at"})
            if new.get("rule") and not f["rule"]:  # now computed: its text no longer names what it is about
                self.relink(f["node_id"])
            return {"fact": f["ref"], "id": f["rev_id"], "supersedes_id": old["supersedes_id"], "recorded_at": old["recorded_at"], "unchanged": True}
        r = self.revision(old["entity"], old["key"], value, data, op.get("sources"), f["rev_id"])
        self.support(r["id"], op.get("sources"))
        new.update(rev_id=r["id"], truth="recorded", verified_at=None, verified_by=None)
        if op.get("verified"):
            new.update(verified_at=dt.datetime.now(dt.timezone.utc), verified_by=self.user)
        if f["truth"] == "contradicted":  # only clearing the contradiction itself resolves it
            new["truth"] = "contradicted"
        self.update(f, "revise", new, op.get("reason"))
        self.relink(f["node_id"])
        if new.get("rule") or f["rule"]:
            self.recompute.add(f["node_id"])
        self.new_text.append(("fact", f["node_id"], r["id"], old["entity"], old["key"], value))
        out = {"fact": f["ref"], "id": r["id"], "supersedes_id": f["rev_id"], "recorded_at": r["recorded_at"], **self.long_note(new.get("type", f["type"]), value)}
        if len(old["value"]) > 200 and old["value"] in value:
            out["warning"] = "the new value repeats the previous one in full; history is kept automatically, so record only what is true now"
        return out

    def late(self, f, old, op, value, when):
        """Older information arriving after newer: keep it as closed history and leave the current fact alone."""
        key = f"{old['key']}~late{self.event}.{self.ord + 1}"; ref = f"{old['entity']}/{key}"
        r = self.revision(old["entity"], key, value, op.get("data"), op.get("sources"), None); self.support(r["id"], op.get("sources"))
        node = self.node("fact", ref)
        self.c.execute("INSERT INTO kg.fact (node_id, entity_id, key, rev_id, type, invalid, occurred_at, valid_to, event_id) VALUES (%s,%s,%s,%s,'note','late',%s,%s,%s)",
                       (node, f["entity_id"], key, r["id"], when, f["occurred_at"], self.event))
        self.log("late", node, delta={"rev_id": [None, r["id"]], "type": [None, "note"], "invalid": [None, "late"],
                                      "occurred_at": [None, _plain(when)], "valid_to": [None, _plain(f["occurred_at"])]})
        self.touched[node] = "op"
        self.new_text.append(("fact", node, r["id"], old["entity"], key, value))
        self.op_link({"src": f"fact:{ref}", "rel": "RELATED_TO", "dst": f"fact:{f['ref']}"})
        return {"fact": ref, "id": r["id"], "supersedes_id": None, "recorded_at": r["recorded_at"], "late": True}

    def op_set(self, op):
        """Change state fields only. The text, its revision and its embedding stay as they are."""
        f = self.fact(op.get("fact")); self.check_version(f, op)
        if f["invalid"]:
            raise Conflict(f"{f['ref']} is {f['invalid']}")
        if f["valid_to"] is not None and f["valid_to"] <= self.c.execute("SELECT clock_timestamp() AS t").fetchone()["t"]:
            raise Conflict(f"{f['ref']} ended at {f['valid_to']:%Y-%m-%d %H:%M} UTC (not settled yet): assert it again instead")  # reads settle at their own moment
        new = self.fields(op, f)
        self.update(f, "set", new, op.get("reason"))
        if new.get("rule"):
            self.recompute.add(f["node_id"])
            if not f["rule"]:  # now computed: its text no longer names what it is about
                self.relink(f["node_id"])
        self.support(f["rev_id"], op.get("sources"))
        if new.get("state") in ("done", "cancelled"):
            for s in op.get("sources") or []:
                self.op_link({"src": f"evidence:{s.get('kind') or 'note'}:{s['ref']}", "rel": "RESOLVES", "dst": f"fact:{f['ref']}"})
        return {"fact": f["ref"], "id": f["rev_id"]}

    def op_retract(self, op):
        f = self.fact(op.get("fact")); self.check_version(f, op)
        if not op.get("reason"):
            raise Invalid("retract needs a reason")
        self.support(f["rev_id"], op.get("sources"))
        self.invalidate(f, "retracted", op["reason"])
        return {"fact": f["ref"], "id": f["rev_id"]}

    def invalidate(self, f, how, reason, by="op"):
        self.update(f, "expire" if how == "expired" else "retract", {"invalid": how}, reason, by)
        for e in self.c.execute("SELECT id, src, dst FROM kg.edge WHERE closed_by IS NULL AND rel='CONTRADICTS' AND %s IN (src, dst)", (f["node_id"],)).fetchall():
            self.close_edge(e)

    def op_verify(self, op):
        """Someone checked the fact against the outside world (a document, a system, a person) and it holds."""
        f = self.fact(op.get("fact")); self.check_version(f, op)
        if f["invalid"]:
            raise Conflict(f"{f['ref']} is {f['invalid']}")
        if f["rule"]:
            raise Invalid(f"{f['ref']} is computed; verify what it depends on")
        if f["truth"] == "contradicted":
            raise Invalid(f"{f['ref']} is contradicted; retract or correct one side first")
        if not op.get("sources"):
            raise Invalid("verify needs the sources that were checked")
        self.support(f["rev_id"], op["sources"])
        self.update(f, "verify", {"truth": "recorded", "verified_at": dt.datetime.now(dt.timezone.utc), "verified_by": self.user})
        self.restated.add(f["node_id"])
        return {"fact": f["ref"], "id": f["rev_id"]}

    def op_contradict(self, op):
        a, b = self.fact(op.get("a")), self.fact(op.get("b"))
        if any(x["invalid"] or x["waiting"] for x in (a, b)):
            raise Invalid("both facts must be current")
        self.op_link({"src": f"fact:{a['ref']}", "rel": "CONTRADICTS", "dst": f"fact:{b['ref']}", "note": op.get("reason")})
        return {"facts": [a["ref"], b["ref"]]}

    def op_link(self, op):
        rel = self.c.execute("SELECT * FROM kg.rel WHERE name=%s", (op.get("rel"),)).fetchone()
        if not rel:
            raise Invalid(f"unknown relationship {op.get('rel')!r}")
        (s, sk), (d, dk) = self.find(op.get("src"), True), self.find(op.get("dst"), True)
        if sk not in rel["src_kinds"] or dk not in rel["dst_kinds"]:
            raise Invalid(f"{rel['name']} cannot go from {sk} to {dk}")
        if s == d:
            raise Invalid("a node cannot relate to itself")
        if rel["name"] == "CONTRADICTS":
            if any(x["invalid"] or x["waiting"] for x in map(self.fact_by_id, (s, d))):  # by link as by contradict
                raise Invalid("both facts must be current")
            if s > d:
                s, d = d, s  # symmetric: store once
        if rel["dependency"]:
            for n in (s, d):
                if self.fact_by_id(n)["invalid"]:
                    raise Invalid("a dependency needs two current facts")
            if self.reaches(d, s):
                raise Invalid(f"dependency cycle: {op['dst']} already depends on {op['src']}")
        vf, vt = _time(op.get("valid_from"), "valid_from"), _time(op.get("valid_to"), "valid_to")
        if rel["name"] == "CONTRADICTS" and (vf or vt):
            raise Invalid("a contradiction lasts until it is resolved; it takes no dates")
        e = self.c.execute("""INSERT INTO kg.edge (src, rel, dst, note, opened_by, valid_from, valid_to, waiting) VALUES (%s,%s,%s,%s,%s,%s,%s,%s)
                              ON CONFLICT (src, rel, dst) WHERE closed_by IS NULL DO NOTHING RETURNING id""",
                           (s, rel["name"], d, op.get("note"), self.event, vf, vt, (vf and vf > self.now) or None)).fetchone()
        if not e and rel["name"] == "APPLIES_TO":  # a person links what a rule linked: it becomes theirs, so no revision removes it
            if (vf or vt) and self.c.execute("SELECT 1 FROM kg.edge WHERE src=%s AND rel='APPLIES_TO' AND dst=%s AND closed_by IS NULL AND origin=%s",
                                             (s, d, linking.RULE)).fetchone():
                raise Invalid("this link was derived from the fact's text; link it without dates, or unlink it first")
            r = self.c.execute("""UPDATE kg.edge SET origin='manual' WHERE src=%s AND rel='APPLIES_TO' AND dst=%s AND closed_by IS NULL
                                  AND origin=%s RETURNING id""", (s, d, linking.RULE)).fetchone()
            if r:
                self.log("link", edge_id=r["id"], delta={"origin": [linking.RULE, "manual"]}, reason=op.get("note"))
        if e:
            self.log("link", edge_id=e["id"], reason=op.get("note"))
            if rel["name"] == "CONTRADICTS":
                for n in (s, d):
                    self.update(self.fact_by_id(n), "contradict", {"truth": "contradicted"})
            if rel["dependency"]:
                self.recompute.add(s)
        return {"link": [op["src"], rel["name"], op["dst"]], "existing": not e}

    def reaches(self, a, b):
        return bool(self.c.execute("""WITH RECURSIVE w(id) AS (SELECT %s::bigint UNION SELECT e.dst FROM w JOIN kg.edge e
                                      ON e.src=w.id AND e.rel='DEPENDS_ON' AND e.closed_by IS NULL) SELECT 1 FROM w WHERE id=%s""", (a, b)).fetchone())

    def op_unlink(self, op):
        (s, _), (d, _) = self.find(op.get("src")), self.find(op.get("dst"))
        e = self.c.execute("SELECT * FROM kg.edge WHERE closed_by IS NULL AND rel=%s AND (src,dst) IN ((%s,%s),(%s,%s))",
                           (op.get("rel"), s, d, *((d, s) if op.get("rel") == "CONTRADICTS" else (s, d)))).fetchone()
        if not e:
            raise Invalid("no such current relationship")
        self.close_edge(e, op.get("reason") or op.get("note"))
        if op["rel"] == "DEPENDS_ON":
            self.recompute.add(s)
        return {"unlink": [op["src"], op["rel"], op["dst"]]}

    def close_edge(self, e, reason=None):
        self.c.execute("UPDATE kg.edge SET closed_by=%s WHERE id=%s", (self.event, e["id"]))
        self.log("unlink", edge_id=e["id"], reason=reason)
        row = self.c.execute("SELECT rel, src, dst FROM kg.edge WHERE id=%s", (e["id"],)).fetchone()
        if row["rel"] == "CONTRADICTS":  # a side with no other open contradiction still has to be checked by someone
            for n in (row["src"], row["dst"]):
                f = self.fact_by_id(n)
                if not f["invalid"] and not self.c.execute("SELECT 1 FROM kg.edge WHERE closed_by IS NULL AND rel='CONTRADICTS' AND %s IN (src,dst)", (n,)).fetchone():
                    self.update(f, "set", {"truth": "needs_verification"}, "contradiction closed")
                    if f["rule"]:
                        self.recompute.add(n)

    def op_evidence(self, op):
        """Register a source we processed (a message, a ticket, a file) even when it changed no fact."""
        n = self.node("evidence", norm_ref(op.get("kind") or "email", op.get("ref") or ""))
        self.log("evidence", n, reason=op.get("note"))
        if op.get("responds_to"):
            self.op_link({"src": f"evidence:{op.get('kind') or 'email'}:{op['ref']}", "rel": "RESPONDS_TO", "dst": f"evidence:{op.get('kind') or 'email'}:{op['responds_to']}"})
        return {"evidence": norm_ref(op.get("kind") or "email", op["ref"])}

    def op_document(self, op):
        n = self.node("document", op["ref"])
        self.c.execute("INSERT INTO kg.document (node_id, kind, entity, title, content, sources, recorded_by) VALUES (%s,%s,%s,%s,%s,%s,%s)",
                       (n, op["kind"], op.get("entity"), op["title"], op["content"], Jsonb(op.get("sources") or []), self.user))
        self.log("document", n)
        self.new_text.append(("document", n, None, None, op["title"], op["content"]))
        return {"document": op["ref"]}

    def op_episode(self, op):
        if not op.get("task") or not op.get("summary"):
            raise Invalid("an episode needs task and summary")
        ents = op.get("entities") or []
        r = self.c.execute("INSERT INTO episodes (task, summary, entities, refs, recorded_by) VALUES (%s,%s,%s,%s,%s) RETURNING id, recorded_at",
                           (op["task"], op["summary"], ents, Jsonb(op.get("refs") or []), self.user)).fetchone()
        n = self.node("episode", str(r["id"])); self.log("episode", n)
        for e in dict.fromkeys(ents):
            self.op_link({"src": f"episode:{r['id']}", "rel": "APPLIES_TO", "dst": f"entity:{e}"})
        self.new_text.append(("episode", n, None, (ents or [None])[0], op["task"], op["summary"]))
        return {"episode": r["id"], "id": r["id"], "recorded_at": r["recorded_at"]}

    # ----- identifier links (linking.py)
    def relink(self, node_id, undo=False) -> int:
        """Make the fact's rule links (APPLIES_TO, origin rule:idlink) what its stored text and data name: open the missing ones, close those
        no longer named. Manual links are never touched. undo: close all its rule links. Returns the number of changes."""
        f = self.c.execute("""SELECT f.node_id, f.invalid, f.rule, e.ref AS entity, r.value, r.data FROM kg.fact f JOIN kg.node e ON e.id=f.entity_id
                              JOIN facts r ON r.id=f.rev_id WHERE f.node_id=%s""", (node_id,)).fetchone()
        want = set() if undo or f["invalid"] or f["rule"] else set(linking.targets(f["value"], f["data"], f["entity"]))
        have = {r["ref"]: r for r in self.c.execute("""SELECT e.id, e.origin, n.ref FROM kg.edge e JOIN kg.node n ON n.id=e.dst
                                                       WHERE e.src=%s AND e.rel='APPLIES_TO' AND e.closed_by IS NULL AND n.kind='entity'""", (node_id,))}
        n = 0
        for ref in sorted(want - set(have)):
            e = self.c.execute("""INSERT INTO kg.edge (src, rel, dst, opened_by, origin) VALUES (%s,'APPLIES_TO',%s,%s,%s) RETURNING id""",
                               (node_id, self.node("entity", ref), self.event, linking.RULE)).fetchone()
            self.log("link", edge_id=e["id"], reason="idlink"); n += 1
        for ref, e in sorted(have.items()):
            if e["origin"] == linking.RULE and ref not in want:
                self.close_edge(e, "idlink"); n += 1
        return n

    # ----- truth maintenance
    def propagate(self):
        """Everything that depends on a changed fact is recomputed (rules) or flagged (conclusions people wrote).
        Good news alone (an input was verified, a date moved) recomputes rules but does not question what people wrote."""
        queue = [(r["node_id"], r["hard"]) for r in self.c.execute("""SELECT node_id, bool_or(op <> 'verify' AND delta ?| '{rev_id,state,invalid,truth,waiting}') AS hard
            FROM kg.change WHERE event_id=%s AND node_id IS NOT NULL AND delta ?| '{rev_id,state,invalid,truth,waiting,valid_from,valid_to}' GROUP BY 1 ORDER BY 1""", (self.event,)).fetchall()]
        for n in sorted(self.recompute):
            f = self.fact_by_id(n)
            if f["rule"]:
                if how := self.conclude(n):
                    queue.append((n, how == "hard"))
            elif not f["invalid"] and f["truth"] == "recorded" and n not in self.restated and (n in self.rebased or any(unsound(d) for d in self.inputs(n))):
                self.update(f, "flag", {"truth": "needs_verification"}, "what it depends on changed", by="rule"); queue.append((n, True))
        size = self.c.execute(f"""WITH RECURSIVE w(id, d) AS (SELECT unnest(%s::bigint[]), 0 UNION SELECT e.src, w.d + 1 FROM w JOIN kg.edge e
                                 ON e.dst=w.id AND e.rel='DEPENDS_ON' AND {IN_EFFECT} WHERE w.d < 50)
                                 SELECT count(DISTINCT id) n, max(d) deep FROM w""", ([n for n, _ in queue],)).fetchone()
        if self.limited and (size["n"] > MAX_AFFECTED or (size["deep"] or 0) >= 50):
            raise Invalid(f"change affects {size['n']} facts over {size['deep']} levels, more than allowed; nothing was written")
        seen = {}
        while queue:
            n, hard = queue.pop(0)
            if seen.get(n, -1) >= hard:
                continue
            seen[n] = hard
            for d in self.c.execute(f"SELECT src FROM kg.edge e WHERE dst=%s AND rel='DEPENDS_ON' AND {IN_EFFECT} ORDER BY src", (n,)).fetchall():
                f = self.fact_by_id(d["src"])
                if f["invalid"]:
                    continue
                if f["rule"]:
                    if how := self.conclude(f["node_id"]):
                        seen.pop(f["node_id"], None); queue.append((f["node_id"], how == "hard"))
                elif hard and f["truth"] == "recorded" and f["node_id"] not in self.restated:
                    self.update(f, "flag", {"truth": "needs_verification"}, f"depends on {self.fact_by_id(n)['ref']}", by="rule")
                    queue.append((f["node_id"], True))

    def inputs(self, node_id):
        """What a fact depends on now. An unlinked, ended or not yet started dependency is not an input; a retracted,
        expired or not yet valid fact behind a live dependency still is: its support was lost, not withdrawn."""
        return self.c.execute(f"""SELECT n.ref, d.state, d.invalid, d.truth, coalesce(d.valid_from > now(), false) OR coalesce(d.valid_to <= now(), false) AS out_of_time
                                  FROM kg.edge e JOIN kg.fact d ON d.node_id=e.dst JOIN kg.node n ON n.id=d.node_id
                                  WHERE e.src=%s AND e.rel='DEPENDS_ON' AND {IN_EFFECT} ORDER BY n.ref""", (node_id,)).fetchall()

    def conclude(self, node_id):
        """Recompute a rule: true, false or unknown. One trusted open input settles both rules; otherwise every input
        must be trusted and closed. Returns None (no change), "soft" (it can be trusted again) or "hard"."""
        f = self.fact_by_id(node_id)
        if not f or not f["rule"] or f["invalid"]:
            return None
        deps = self.inputs(node_id)
        unknown = [d["ref"] for d in deps if unsound(d) or d["state"] is None]
        opened = [d["ref"] for d in deps if d["state"] == "open" and d["ref"] not in unknown]
        result = (f["rule"] == "any_open") if opened else None if unknown or not deps else (f["rule"] == "all_closed")
        truth = "contradicted" if f["truth"] == "contradicted" else "needs_verification" if result is None else "recorded"
        old = self.c.execute("SELECT * FROM facts WHERE id=%s", (f["rev_id"],)).fetchone()
        data = {"result": result, "open": opened, **({"unknown": unknown} if unknown else {})}
        if old["data"] == data:
            if not self.update(f, "conclude", {"truth": truth}, by="rule"):
                return None
            return "soft" if truth == "recorded" else "hard"
        text = f"{f['rule']}: {'unknown' if result is None else str(result).lower()}" + (f" (open: {', '.join(opened)})" if opened else "") \
            + (f" (cannot tell: {', '.join(unknown)})" if unknown else "" if deps else " (no inputs)")
        user, self.user = self.user, "cairn:rule"
        r = self.revision(old["entity"], old["key"], text, data, [], f["rev_id"]); self.user = user
        self.update(f, "conclude", {"rev_id": r["id"], "truth": truth}, by="rule")
        self.new_text.append(("fact", f["node_id"], r["id"], old["entity"], old["key"], text))
        return "hard"


def unsound(d) -> bool:
    return bool(d["invalid"] or d["out_of_time"] or d["truth"] != "recorded")


OPS = {n[3:]: getattr(Tx, n) for n in dir(Tx) if n.startswith("op_")}


_HEAD = {"fact", "expected_version", "expected_head"}  # expected_head: record() callers
ALLOWED = {  # every field an operation reads. Anything else is refused, because it would be lost without a word
    "assert": {"entity", "key", "value", "data", "sources", "depends_on", "verified", "expected_version", "expected_head", *FIELDS},
    "revise": {*_HEAD, "value", "data", "sources", "verified", "reason", *FIELDS},
    "set": {*_HEAD, "sources", "reason", *FIELDS},
    "retract": {*_HEAD, "sources", "reason"},
    "verify": {*_HEAD, "sources"},
    "contradict": {"a", "b", "reason"},
    "link": {"src", "rel", "dst", "note", "valid_from", "valid_to"},
    "unlink": {"src", "rel", "dst", "reason", "note"},
    "evidence": {"ref", "kind", "responds_to", "note"},
    "episode": {"task", "summary", "entities", "refs"},
    "document": {"ref", "kind", "entity", "title", "content", "sources"},
}
HINTS = {("set", "value"): "use revise to change text", ("set", "data"): "use revise to change data", ("set", "verified"): "use verify",
         **{(o, "depends_on"): "use link with rel DEPENDS_ON" for o in ("revise", "set")}}


def check_fields(ops: list[dict]) -> None:
    """Refuse the whole change set if any operation carries a field it does not use."""
    for i, o in enumerate(ops, 1):
        name = o["op"]; allowed = ALLOWED[name]
        for k in sorted(set(o) - allowed - {"op"}, key=str):
            near = difflib.get_close_matches(str(k), allowed, 1)
            hint = HINTS.get((name, k)) or (f"did you mean {near[0]}?" if near else f"allowed: {', '.join(sorted(allowed))}")
            raise Invalid(f"operation {i}: {name} does not take {str(k)!r}; {hint}. Nothing was written")


def commit(ops: list[dict], user: str, task: str | None = None, type: str = "task", idempotency_key: str | None = None,
           occurred_at=None, guard=None) -> dict:
    """Apply a list of operations as one event, or nothing at all.
    guard: server-internal precondition, called with the connection under the head lock; it raises Conflict to abort."""
    if not ops or len(ops) > 500:
        raise Invalid("1 to 500 operations required")
    for o in ops:
        if not isinstance(o, dict) or o.get("op") not in OPS:
            raise Invalid(f"op must be one of {sorted(OPS)}")
    occurred = _time(occurred_at, "occurred_at")
    digest = hashlib.sha256(json.dumps([user, task, type, ops, _plain(occurred)], sort_keys=True, default=str).encode()).hexdigest()
    if idempotency_key:
        with db.connect() as c:  # a replay should not pay for embeddings
            done = _replay(c, idempotency_key, digest)
        if done:
            return done
    check_fields(ops)  # after the replay: what was already written keeps answering
    settle()
    prepared = vectors.prepare([t for o in ops for t in _texts(o)])  # before the lock; None if the service is down
    with db.connect() as c:
        asked = time.monotonic(); head = c.execute("SELECT event_id FROM kg.head FOR UPDATE").fetchone()["event_id"]; waited = round((time.monotonic() - asked) * 1000)
        db.count(c, "commits"); db.count(c, "head_wait_ms", waited); db.count(c, "head_wait_over_100ms", waited > 100)
        if idempotency_key and (done := _replay(c, idempotency_key, digest)):
            return done
        if guard:
            guard(c)
        ev = (head or 0) + 1
        c.execute("INSERT INTO kg.event (id, prev_id, type, task, idem_key, request_hash, occurred_at, recorded_by) VALUES (%s,%s,%s,%s,%s,%s,%s,%s)",
                  (ev, head, type, task, idempotency_key, digest, occurred, user))
        tx = Tx(c, ev, user, occurred)
        tx.result = [OPS[o["op"]](tx, o) for o in ops]
        tx.propagate()
        pending = vectors.store(c, tx.new_text, prepared)
        c.execute("UPDATE kg.head SET event_id=%s", (ev,))
        affected = [{"fact": r["ref"], "truth": r["truth"]} for r in c.execute(
            "SELECT n.ref, f.truth FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE f.node_id = ANY(%s) ORDER BY 1",
            ([n for n, by in tx.touched.items() if by == "rule"],)).fetchall()]
        c.commit()
    if pending and prepared:  # only texts written by rules are left; the queue would get them too, but later
        try:
            vectors.fill_pending(); pending = False
        except (vectors.Unavailable, ValueError) as e:
            vectors.log.warning("indexing deferred: %s", e)
    return {"event_id": ev, "previous_event_id": head, "replayed": False, "results": tx.result, "affected": affected,
            "indexing": "pending" if pending else "complete"}


def _texts(o):
    if o["op"] == "assert":
        return [("fact", str(o.get("entity") or "").strip(), str(o.get("key") or "").strip(), str(o.get("value") or "").strip())]
    if o["op"] == "revise":
        e, _, k = str(o.get("fact") or "").removeprefix("fact:").partition("/")
        return [("fact", e, k, str(o.get("value") or "").strip())]
    if o["op"] == "document":
        return [("document", None, o.get("title"), o.get("content") or "")]
    if o["op"] == "episode":
        return [("episode", None, o.get("task"), o.get("summary") or "")]
    return []


def _replay(c, key, digest):
    e = c.execute("SELECT * FROM kg.event WHERE idem_key=%s", (key,)).fetchone()
    if not e:
        return None
    if e["request_hash"] != digest:
        raise Conflict(f"idempotency key {key!r} was already used for a different change set (event {e['id']})")
    db.count(c, "duplicate_prevented")
    ch = c.execute("SELECT ch.op, n.kind, n.ref, ch.delta FROM kg.change ch LEFT JOIN kg.node n ON n.id=ch.node_id WHERE event_id=%s ORDER BY ord", (e["id"],)).fetchall()
    c.commit()
    return {"event_id": e["id"], "previous_event_id": e["prev_id"], "replayed": True, "results": ch, "affected": [], "indexing": "complete"}


DUE = {"ended facts": "SELECT node_id FROM kg.fact WHERE invalid IS NULL AND valid_to <= now() ORDER BY node_id",
       "ended links": "SELECT id, src, dst, rel FROM kg.edge WHERE closed_by IS NULL AND valid_to <= now() ORDER BY id",
       "started facts": "SELECT node_id FROM kg.fact WHERE waiting AND invalid IS NULL AND valid_from <= now() AND (valid_to IS NULL OR valid_to > now()) ORDER BY node_id",
       "started links": "SELECT id, src, dst, rel FROM kg.edge WHERE waiting AND closed_by IS NULL AND valid_from <= now() AND (valid_to IS NULL OR valid_to > now()) ORDER BY id"}


def settle() -> None:
    """Before every read and write: if a start or end date has passed since the last event, record that first, so what
    depends on it is already recomputed or flagged. Costs one small query when nothing is due."""
    with db.connect() as c:
        pending = due(c)
    if pending:
        expire_due()


def due(c) -> bool:
    """Whether a start or end date has passed (at the transaction's now()) that no event has recorded yet."""
    return c.execute("SELECT " + " OR ".join(f"EXISTS ({q.split(' ORDER BY')[0]})" for q in DUE.values()) + " AS due").fetchone()["due"]


SETTLED: "weakref.WeakKeyDictionary" = weakref.WeakKeyDictionary()  # connection -> start time of its settled transaction


def settled(c) -> bool:
    """Whether c is still in the transaction read_tx validated: same backend transaction (its now() is that transaction's start)."""
    t = SETTLED.get(c)
    return t is not None and c.execute("SELECT now() AS t").fetchone()["t"] == t


@contextlib.contextmanager
def read_tx(tries: int = 3):
    """A REPEATABLE READ transaction whose snapshot is settled at its own time. now() is fixed for the
    transaction, so the validity filters and this check use one moment; the check is the first statement, so it also fixes the snapshot.
    A boundary that passed after settle() is settled and the read retried; if that keeps happening, the read is refused, never served
    with a fact already ended and its dependants not yet recomputed.
    now() is the transaction's start, the snapshot is taken by the check: an event another session recorded in between (recorded_at is
    clock_timestamp(), after that writer's own now()) may have settled a boundary later than this read's now(). Such a snapshot is
    also retried. Callers that pass a connection on (scope.read) require one from here (SETTLED)."""
    for _ in range(tries):
        settle()
        with db.connect() as c:
            c.execute("SET TRANSACTION ISOLATION LEVEL REPEATABLE READ")
            r = c.execute("SELECT (" + " OR ".join(f"EXISTS ({q.split(' ORDER BY')[0]})" for q in DUE.values())
                             + " OR EXISTS (SELECT 1 FROM kg.event WHERE recorded_at > now())) AS unsettled, now() AS t").fetchone()
            if not r["unsettled"]:
                SETTLED[c] = r["t"]
                try:
                    yield c
                finally:
                    SETTLED.pop(c, None)
                return
    raise Conflict("dates kept passing during the read, so it could not see one settled moment; retry")


def expire_due(user: str = "cairn:expiry") -> dict | None:
    """Record as one event that validity periods ended or started, and maintain everything that depends on them."""
    with db.connect() as c:
        head = c.execute("SELECT event_id FROM kg.head FOR UPDATE").fetchone()["event_id"]
        due = {k: c.execute(q).fetchall() for k, q in DUE.items()}
        if not any(due.values()):
            return None
        ev = (head or 0) + 1
        c.execute("INSERT INTO kg.event (id, prev_id, type, recorded_by) VALUES (%s,%s,'expiry',%s)", (ev, head, user))
        tx = Tx(c, ev, user, None); tx.limited = False  # time cannot be refused
        for d in due["ended facts"]:
            tx.invalidate(tx.fact_by_id(d["node_id"]), "expired", "validity ended")
        for d in due["started facts"]:
            tx.update(tx.fact_by_id(d["node_id"]), "activate", {"waiting": None}, "validity started")
        for e in due["ended links"]:
            tx.close_edge(e, "validity ended")
        for e in due["started links"]:
            c.execute("UPDATE kg.edge SET waiting=NULL WHERE id=%s", (e["id"],)); tx.log("activate", edge_id=e["id"], reason="validity started")
        tx.rebased = {e["src"] for k in ("ended links", "started links") for e in due[k] if e["rel"] == "DEPENDS_ON"}; tx.recompute |= tx.rebased
        tx.propagate(); vectors.store(c, tx.new_text, None)
        c.execute("UPDATE kg.head SET event_id=%s", (ev,)); c.commit()
        return {"event_id": ev, "expired": len(due["ended facts"]) + len(due["ended links"]), "started": len(due["started facts"]) + len(due["started links"])}


def relink_all(entity: str | None = None, undo: bool = False, apply: bool = True) -> dict | None:
    """Backfill (or undo) identifier links for every current fact, as one event under the head lock. None when nothing would change.
    apply=False: count the changes and roll back."""
    with db.connect() as c:
        head = c.execute("SELECT event_id FROM kg.head FOR UPDATE").fetchone()["event_id"]
        ev = (head or 0) + 1
        c.execute("INSERT INTO kg.event (id, prev_id, type, task, recorded_by) VALUES (%s,%s,'idlink',%s,'cairn:idlink')",
                  (ev, head, f"idlink v{linking.VERSION}" + (" undo" if undo else "")))
        tx = Tx(c, ev, "cairn:idlink", None)
        ids = [r["node_id"] for r in c.execute("SELECT node_id FROM kg.current WHERE %s::text IS NULL OR entity=%s ORDER BY node_id", (entity, entity))]
        if undo:  # also facts no longer current that still carry rule links
            ids = sorted(set(ids) | {r["src"] for r in c.execute("""SELECT DISTINCT e.src FROM kg.edge e JOIN kg.fact f ON f.node_id=e.src
                JOIN kg.node n ON n.id=f.entity_id WHERE e.origin=%s AND e.closed_by IS NULL AND (%s::text IS NULL OR n.ref=%s)""", (linking.RULE, entity, entity))})
        n = sum(tx.relink(i, undo) for i in ids)
        if not n or not apply:
            c.rollback()
            return None if not n else {"event_id": None, "changes": n, "applied": False}
        c.execute("UPDATE kg.head SET event_id=%s", (ev,)); c.commit()
        return {"event_id": ev, "changes": n, "applied": True}
