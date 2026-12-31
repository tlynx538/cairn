"""Conformance of the server's memory operations with Cairn's executable Lean model (formal/).

Every expected result comes from a Cairn definition, run by tests/conformance/Oracle.lean through Lean. Python only builds the
inputs, runs the same operations against a throwaway Cairn database, abstracts the server's state to the model's fields and compares.
This is tested conformance on these inputs, not a proof about the Python and SQL. Assumptions are in docs/conformance.md.
"""
import base64
import datetime as dt
import json
import os
import random
import subprocess
import tempfile
import threading
import time

import psycopg
import pytest

from cairn import db, graph, retrieval, usage, vectors
from cairn.db import Conflict
from cairn.graph import Invalid

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# formal/, built with ./check.sh (or `lake build`): Lean runs only in these tests, never in the server
FORMAL = os.environ.get("CAIRN_FORMAL") or (os.path.join(ROOT, "formal") if os.path.isdir(os.path.join(ROOT, "formal", ".lake", "build")) else None)
ORACLE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "conformance", "Oracle.lean")
E = "project:conf"
MAIL = [{"kind": "email", "ref": "conf@x"}]


def oracle_source(tmp):
    """The oracle (it imports CairnFormal, the must-show rule included)."""
    return ORACLE


def oracle(*requests):
    if not FORMAL:
        pytest.skip("formal/ is not built (run formal/check.sh) and CAIRN_FORMAL is not set")
    env = {**os.environ, "PATH": os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", "")}
    with tempfile.TemporaryDirectory(prefix="cairn-oracle-") as tmp:
        p = subprocess.run(["lake", "env", "lean", "--run", oracle_source(tmp)], cwd=FORMAL, input=json.dumps(list(requests)),
                           capture_output=True, text=True, env=env, timeout=600)
    assert p.returncode == 0, p.stderr[-2000:] + p.stdout[-2000:]
    return json.loads(p.stdout)


def q(sql, *a):
    with db.connect() as c:
        return c.execute(sql, a).fetchall()


# ---------- one scenario, run on the server and in the model ----------
class Scenario:
    """Facts are named; the model numbers them in order of first use. Each task runs on the server at once; the model gets the same
    operations afterwards, in one oracle call. Fact operations carry the version the server showed before the task, as a client would."""

    def __init__(self, entity=None):
        self.e = entity or E
        self.ids, self.text, self.occ, self.real = {}, 0, [], []  # real: per occurrence (accepted, snapshot after it)
        self.start = snapshot(self)

    def i(self, name):
        return self.ids.setdefault(name, len(self.ids))

    def ref(self, name):
        return f"{self.e}/{name}"

    def version(self, name):
        r = q("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", self.ref(name))
        return r[0]["event_id"] if r else 0

    def _t(self):
        self.text += 1
        return self.text

    # each returns (cairn op, model action or dispute)
    def assert_(self, name, state=None, rule=None, valid_from=None, verified=False):
        t = self._t()
        op = {"op": "assert", "entity": self.e, "key": name, "value": f"{name} text {t}",
              "type": "action" if state else "conclusion" if rule else "note"}
        if state:
            op["state"] = state
        if rule:
            op["rule"] = rule
        if valid_from:
            assert dt.datetime.fromisoformat(valid_from) > dt.datetime.now(dt.timezone.utc), "fixtures give only future starts"
            op["valid_from"] = valid_from
        if verified:
            op["verified"] = True
        # assert takes no version on the server; in the model it names the version the fact is at (0 if never written)
        act = {"kind": "fact", "op": "assert", "fact": self.i(name), "text": t, "expected_version": self.version(name),
               "set": {"truth": "recorded", "mark": "clear", "phase": state or "absent", "rule": bool(rule), "any_open": rule == "any_open",
                       "out_of_time": bool(valid_from), "verified": verified}}
        return op, act

    def revise(self, name, ev=None):
        t = self._t(); ev = self.version(name) if ev is None else ev
        return ({"op": "revise", "fact": self.ref(name), "value": f"{name} text {t}", "expected_version": ev},
                {"kind": "fact", "op": "revise", "fact": self.i(name), "text": t, "expected_version": ev, "set": {}})

    def set_state(self, name, state, ev=None):
        ev = self.version(name) if ev is None else ev
        return ({"op": "set", "fact": self.ref(name), "state": state, "expected_version": ev},
                {"kind": "fact", "op": "set", "fact": self.i(name), "expected_version": ev, "set": {"phase": state}})

    def retract(self, name, ev=None):
        ev = self.version(name) if ev is None else ev
        return ({"op": "retract", "fact": self.ref(name), "reason": "wrong", "expected_version": ev},
                {"kind": "fact", "op": "retract", "fact": self.i(name), "expected_version": ev, "set": {"mark": "retracted"}})

    def verify(self, name, ev=None):
        ev = self.version(name) if ev is None else ev
        return ({"op": "verify", "fact": self.ref(name), "sources": MAIL, "expected_version": ev},
                {"kind": "fact", "op": "verify", "fact": self.i(name), "expected_version": ev, "set": {"truth": "recorded", "verified": True}})

    def link(self, dependent, prerequisite):
        return ({"op": "link", "src": f"fact:{self.ref(dependent)}", "rel": "DEPENDS_ON", "dst": f"fact:{self.ref(prerequisite)}"},
                {"kind": "link", "dependent": self.i(dependent), "prerequisite": self.i(prerequisite), "live": True})

    def unlink(self, dependent, prerequisite):
        return ({"op": "unlink", "src": f"fact:{self.ref(dependent)}", "rel": "DEPENDS_ON", "dst": f"fact:{self.ref(prerequisite)}"},
                {"kind": "unlink", "dependent": self.i(dependent), "prerequisite": self.i(prerequisite)})

    def contradict(self, a, b):
        return ({"op": "contradict", "a": self.ref(a), "b": self.ref(b), "reason": "disagree"}, {"kind": "contradict", "a": self.i(a), "b": self.i(b)})

    def resolve(self, a, b):
        return ({"op": "unlink", "src": f"fact:{self.ref(a)}", "rel": "CONTRADICTS", "dst": f"fact:{self.ref(b)}", "reason": "settled"},
                {"kind": "resolve", "a": self.i(a), "b": self.i(b)})

    def task(self, *pairs, idem=None):
        """Model order: fact/link/unlink operations, then contradict/resolve. Scenarios list them in that order, so the task order the server
        uses is the same (the model's fixed order is a documented simplification)."""
        acts = [m for _, m in pairs if m["kind"] in ("fact", "link", "unlink")]
        ds = [m for _, m in pairs if m["kind"] in ("contradict", "resolve")]
        kinds = [m["kind"] in ("contradict", "resolve") for _, m in pairs]
        assert kinds == sorted(kinds), "disputes must come last in a conformance task"
        self.why = None
        try:
            graph.commit([o for o, _ in pairs], "conf", idempotency_key=idem); ok = True
        except (Conflict, Invalid) as e:
            ok, self.why = False, str(e)
        self.errors = getattr(self, "errors", []) + [self.why]
        self.occ.append({"kind": "task", "acts": acts, "disputes": ds}); self.real.append((ok, snapshot(self)))
        self.ops = getattr(self, "ops", []) + [[o for o, _ in pairs]]
        return ok

    def clock(self, ended=(), started=(), ended_edges=(), started_edges=()):
        out = graph.expire_due()
        self.occ.append({"kind": "clock", "ended_facts": [self.i(n) for n in ended], "started_facts": [self.i(n) for n in started],
                         "ended_edges": [[self.i(a), self.i(b)] for a, b in ended_edges],
                         "started_edges": [[self.i(a), self.i(b)] for a, b in started_edges]})
        self.real.append((out is not None, snapshot(self))); self.errors = getattr(self, "errors", []) + [None]
        self.ops = getattr(self, "ops", []) + [[]]

    def run_model(self):
        return oracle({"kind": "ledger", "facts": len(self.ids), "fuel": 100000, "occurrences": self.occ})[0]


# ---------- the server state, abstracted to the model's fields ----------
PHASE = {None: "absent", "open": "open", "done": "done", "cancelled": "cancelled"}
BLANK = {"truth": "recorded", "phase": "absent", "mark": "clear", "out_of_time": False, "rule": False, "any_open": False, "verified": False,
         "cached": "unknown"}  # the model's record of a fact never written
ANSWER = {True: "true", False: "false", None: "unknown"}


def record(f, data):
    """kg.fact row (or replayed fields) -> the model's Record. `cached` only means something for a rule."""
    return {"truth": f["truth"], "phase": PHASE[f["state"]], "mark": f["invalid"] or "clear", "out_of_time": bool(f["waiting"]),
            "rule": bool(f["rule"]), "any_open": f["rule"] == "any_open", "verified": f["verified_at"] is not None,
            "cached": ANSWER[(data or {}).get("result")] if f["rule"] else "unknown"}


def snapshot(sc):
    with db.connect() as c:
        c.execute("SET TRANSACTION ISOLATION LEVEL REPEATABLE READ")
        facts = {r["ref"]: r for r in c.execute("""SELECT n.ref, f.*, r.data FROM kg.fact f JOIN kg.node n ON n.id=f.node_id
                                                    JOIN facts r ON r.id=f.rev_id WHERE n.ref LIKE %s""", (sc.e + "/%",))}
        revs = c.execute("SELECT id, entity || '/' || key AS ref, supersedes_id, data FROM facts WHERE entity=%s ORDER BY id", (sc.e,)).fetchall()
        events = c.execute("SELECT id, prev_id FROM kg.event ORDER BY id").fetchall()
        changes = c.execute("""SELECT ch.event_id, ch.ord, ch.op, ch.reason, n.ref, ch.delta FROM kg.change ch JOIN kg.node n ON n.id=ch.node_id
                               WHERE n.kind='fact' AND n.ref LIKE %s ORDER BY ch.event_id, ch.ord""", (sc.e + "/%",)).fetchall()
        edges = c.execute("""SELECT s.ref src, e.rel, d.ref dst, e.opened_by, e.closed_by, e.waiting FROM kg.edge e JOIN kg.node s ON s.id=e.src
                             JOIN kg.node d ON d.id=e.dst WHERE e.rel IN ('DEPENDS_ON','CONTRADICTS') AND (s.ref LIKE %s OR d.ref LIKE %s)
                             ORDER BY e.id""", (sc.e + "/%", sc.e + "/%")).fetchall()
        datas = {r["id"]: r["data"] for r in c.execute("SELECT id, data FROM facts")}
        head = c.execute("SELECT event_id FROM kg.head").fetchone()["event_id"]
        ledger = {t: c.execute(f"SELECT md5(coalesce(string_agg(x::text, '|' ORDER BY x::text), '')) h FROM {t} x").fetchone()["h"]
                  for t in ("kg.event", "kg.change", "kg.edge", "kg.fact", "kg.node", "kg.support", "kg.head", "public.facts")}
    return {"facts": facts, "revs": revs, "events": events, "changes": changes, "edges": edges, "datas": datas, "head": head, "ledger": ledger}


def real_replay(s):
    """The server's own history (kg.change deltas, in event order) folded into state, as check_consistency does."""
    rep = {}
    for ch in s["changes"]:
        rep.setdefault(ch["ref"], {**dict.fromkeys(graph.TRACKED), "truth": "recorded"}).update({k: v[1] for k, v in ch["delta"].items()})
    return rep


def exemptions(s, event_id, noop, names, written_by_model):
    """Differences the model is known not to describe, each with positive evidence, limited to the facts, fields and direction it
    explains (docs/conformance.md, findings 4 and 5). Returns {fact ref: kind} and the reasons.
    - "unchanged": the model writes a fact without changing it (no field, no text) and gives it the event's version; the server records no
      change. Allowed: the server keeps the version from before the task and does not list the fact among the event's writes.
    - "rule text": a rule recompute with the same result and changed lists of open or unknown inputs. the server stores a new revision and
      treats it as a hard change (memory-model.tex); the model has no rule text. Allowed for that rule, and for facts the server then changed
      downstream of it through live DEPENDS_ON edges (only facts the server wrote in this event are followed): the server writes the fact and gives
      it the event's version where the model does not, and a handwritten one may go from recorded to needs_verification."""
    written = {ch["ref"] for ch in s["changes"] if ch["event_id"] == event_id}
    exempt, why = {}, []
    for n in noop:
        if names[n] not in written:
            exempt[names[n]] = "unchanged"; why.append(f"unchanged write {names[n]}")
    for ch in s["changes"]:
        if ch["event_id"] == event_id and ch["op"] == "conclude" and "rev_id" in ch["delta"] and "truth" not in ch["delta"]:
            old, new = (s["datas"].get(x) or {} for x in ch["delta"]["rev_id"])
            lists = lambda d: (sorted(d.get("open") or []), sorted(d.get("unknown") or []))
            if old.get("result") == new.get("result") and lists(old) != lists(new) and ch["ref"] not in written_by_model:
                exempt[ch["ref"]] = "rule text"; why.append(f"rule text only {ch['ref']}")
                live = [(e["src"], e["dst"]) for e in s["edges"] if e["rel"] == "DEPENDS_ON" and e["closed_by"] is None and not e["waiting"]]
                front = [ch["ref"]]
                while front:
                    x = front.pop()
                    for src, dst in live:
                        if dst == x and src in written and src not in written_by_model and src not in exempt:
                            exempt[src] = "rule text"; front.append(src)
    return exempt, why


def fact_diffs(sc, s, L, exempt, d, before=None):
    """Every scenario fact: present on both sides or on neither, the same record and version, apart from the exact exempt changes.
    Facts of the scenario's entity that the model does not know are differences too."""
    names = {v: k for k, v in sc.ids.items()}
    known = {sc.ref(n) for n in sc.ids}
    for ref in s["facts"]:
        if ref not in known:
            d(f"{ref} unexpected", ref, None)
    event = len(s["events"])
    for i, mr in enumerate(L["mem"]):
        ref = sc.ref(names[i]); f = s["facts"].get(ref); ex = exempt.get(ref)
        if f is None:
            if mr != BLANK or L["rows"][i]["version"] != 0:
                d(f"{names[i]} missing", None, mr)
            continue
        got = record(f, f["data"])
        if got != mr and not (ex == "rule text" and got == {**mr, "truth": "needs_verification"} and mr["truth"] == "recorded"):
            d(f"{names[i]} record", got, mr)
        mv, pre = L["rows"][i]["version"], (before or {}).get(ref, {}).get("event_id")
        if ex == "unchanged":      # exactly: the model moved it to this event, the server kept it where it was
            ok_version = mv == event and f["event_id"] == pre
        elif ex == "rule text":    # exactly: the server moved it to this event, the model kept it where it was
            ok_version = f["event_id"] == event and mv == pre
        else:
            ok_version = f["event_id"] == mv
        if not ok_version:
            d(f"{names[i]} version", f["event_id"], mv)


def writes_diff(sc, s, entry, exempt, d):
    """The facts the event wrote. the server may write only the "rule text" facts beyond the model, and omit only the "unchanged" ones."""
    names = {v: k for k, v in sc.ids.items()}
    written = {ch["ref"] for ch in s["changes"] if ch["event_id"] == entry["id"]}
    model = {sc.ref(names[w]) for w in entry["writes"]}
    extra, missing = written - model, model - written
    if any(exempt.get(r) != "rule text" for r in extra) or any(exempt.get(r) != "unchanged" for r in missing):
        d(f"event {entry['id']} writes", sorted(written), sorted(model))


def init_of(sc, s):
    """The model's starting ledger from the server's state (one-step checks). These are inputs; the expected next state still comes from Lean."""
    names = {v: k for k, v in sc.ids.items()}
    mem, vs = [], []
    for i in range(len(sc.ids)):
        f = s["facts"].get(sc.ref(names[i]))
        mem.append(record(f, f["data"]) if f else {}); vs.append(f["event_id"] if f else 0)
    idx = {sc.ref(n): i for n, i in sc.ids.items()}
    links = [{"dependent": idx[e["src"]], "prerequisite": idx[e["dst"]], "live": not e["waiting"], "opened": e["opened_by"], "closed": e["closed_by"]}
             for e in s["edges"] if e["rel"] == "DEPENDS_ON" and e["src"] in idx and e["dst"] in idx]
    contras = [{"lo": min(idx[e["src"]], idx[e["dst"]]), "hi": max(idx[e["src"]], idx[e["dst"]]), "opened": e["opened_by"], "closed": e["closed_by"]}
               for e in s["edges"] if e["rel"] == "CONTRADICTS"]
    return {"mem": mem, "versions": vs, "links": links, "contras": contras, "events": len(s["events"])}


def canon(rows):
    return sorted(json.dumps(r, sort_keys=True, default=str) for r in rows)


def transitions(sc):
    """Conditional transition checks: each step on its own, the model starting from the server's state before the step (an input, not an
    expectation) and running that one task. Returns (differences, steps compared, exemptions applied)."""
    befores = [sc.start] + [s for _, s in sc.real[:-1]]
    reqs = [{"kind": "ledger", "facts": len(sc.ids), "fuel": 100000, "init": init_of(sc, b), "occurrences": [o]} for b, o in zip(befores, sc.occ)]
    models = oracle(*reqs)
    assert len(models) == len(reqs) == len(sc.real) == len(befores)
    names = {i: sc.ref(n) for n, i in sc.ids.items()}
    diffs, exempted = [], []
    for step, (b, (ok, s), m) in enumerate(zip(befores, sc.real, models)):
        m = m["steps"][0]; L = m["ledger"]
        d = lambda what, a, x: diffs.append(f"step {step} {what}: cairn {a!r} model {x!r}")
        if ok != m["accepted"]:
            d("accepted", (ok, sc.errors[step], [o["op"] for o in sc.ops[step]]), m["accepted"]); continue
        if not ok:  # refused: every row of every ledger table is as it was, the head included
            if s["ledger"] != b["ledger"]:
                d("refused task changed", [k for k in s["ledger"] if s["ledger"][k] != b["ledger"][k]], None)
            continue
        if [(e["id"], e["prev_id"]) for e in s["events"]] != [(e["id"], e["prev_id"]) for e in b["events"]] + [(len(b["events"]) + 1, len(b["events"]) or None)]:
            d("event chain", s["events"][-2:], len(b["events"]) + 1)
        if s["head"] != len(s["events"]):
            d("head", s["head"], len(s["events"]))
        exempt, why = exemptions(s, len(s["events"]), m["noop_writes"], names, {names[w] for w in L["log"][-1]["writes"]})
        if why:
            exempted.append((step, why))
        fact_diffs(sc, s, L, exempt, d, b["facts"])
        writes_diff(sc, s, L["log"][-1], exempt, d)
        after = init_of(sc, s)
        if canon(after["links"]) != canon(L["links"]):
            d("DEPENDS_ON rows", after["links"], L["links"])
        if canon(after["contras"]) != canon(L["contras"]):
            d("CONTRADICTS rows", after["contras"], L["contras"])
    return diffs, len(sc.real), exempted


def compare(sc, model):
    """Whole histories from the empty store: every field the model has, after every occurrence. No exemptions: deterministic cases
    stay inside the model. Returns the differences."""
    names = {v: k for k, v in sc.ids.items()}
    diffs = []
    assert model["whole_equals_steps"] and len(model["steps"]) == len(sc.real)
    befores = [sc.start] + [x for _, x in sc.real[:-1]]
    for step, ((ok, s), m, b) in enumerate(zip(sc.real, model["steps"], befores)):
        L = m["ledger"]
        d = lambda what, a, b: diffs.append(f"step {step} {what}: cairn {a!r} model {b!r}")
        if ok != m["accepted"]:
            d("accepted", ok, m["accepted"])
        if not ok and s["ledger"] != b["ledger"]:  # a refusal leaves every row of every ledger table as it was
            d("refused task changed", [k for k in s["ledger"] if s["ledger"][k] != b["ledger"][k]], None)
        if ok and m["accepted"]:
            exempt, why = exemptions(s, len(s["events"]), m["noop_writes"], {i: sc.ref(n) for n, i in sc.ids.items()},
                                     {sc.ref(names[w]) for w in L["log"][-1]["writes"]})
            if why:
                d("outside the model", why, None)
        if s["head"] != (len(s["events"]) or None):
            d("head", s["head"], len(s["events"]))
        fact_diffs(sc, s, L, {}, d)
        rule_facts = {sc.ref(names[i]) for i, r in enumerate(L["mem"]) if r["rule"]}
        rep = real_replay(s)
        for i, mr in enumerate(L["mem"]):
            ref = sc.ref(names[i])
            if ref in s["facts"]:
                replayed = rep.get(ref, {})
                rgot = record(replayed, s["datas"].get(replayed.get("rev_id")))
                if rgot != L["replayed_mem"][i] or L["replayed_mem"][i] != mr:  # Proposition Replay on both sides
                    d(f"{names[i]} replay", rgot, L["replayed_mem"][i])
        # revisions of facts without a rule: same chains, same heads (ids numbered by creation; a missing predecessor is an error)
        orev = [r for r in s["revs"] if r["ref"] not in rule_facts]
        orank = {r["id"]: k for k, r in enumerate(orev)}
        mrev = [r for r in L["revs"] if not L["mem"][r["fact"]]["rule"]]
        mrank = {r["id"]: k for k, r in enumerate(mrev)}
        a = [(r["ref"], None if r["supersedes_id"] is None else orank.get(r["supersedes_id"], "missing")) for r in orev]
        b = [(sc.ref(names[r["fact"]]), None if r["pred"] is None else mrank.get(r["pred"], "missing")) for r in mrev]
        if a != b:
            d("revision chains", a, b)
        for i, row in enumerate(L["rows"]):
            ref = sc.ref(names[i])
            if ref in s["facts"] and ref not in rule_facts and orank.get(s["facts"][ref]["rev_id"]) != mrank.get(row["rev"]):
                d(f"{names[i]} head", orank.get(s["facts"][ref]["rev_id"]), mrank.get(row["rev"]))
        # the log: per event, the facts written, and the facts the operations changed, in order, with their versions
        for e in L["log"]:
            writes_diff(sc, s, e, {}, d)
            ops = [(ch["ref"], ch["event_id"]) for ch in s["changes"] if ch["event_id"] == e["id"]
                   and ch["op"] in ("assert", "reassert", "revise", "set", "retract", "verify") and ch["reason"] != "contradiction closed"]
            if ops != [(sc.ref(names[x["fact"]]), x["new"]["version"]) for x in e["deltas"]]:
                d(f"event {e['id']} deltas", ops, [(sc.ref(names[x["fact"]]), x["new"]["version"]) for x in e["deltas"]])
        if [(e["id"], e["prev_id"] or 0) for e in s["events"]] != [(e["id"], e["prev"]) for e in L["log"]]:
            d("event chain", s["events"], [(e["id"], e["prev"]) for e in L["log"]])
        deps = sorted((e["src"], e["dst"], e["opened_by"], e["closed_by"], not e["waiting"]) for e in s["edges"] if e["rel"] == "DEPENDS_ON")
        mdeps = sorted((sc.ref(names[x["dependent"]]), sc.ref(names[x["prerequisite"]]), x["opened"], x["closed"], x["live"]) for x in L["links"])
        if deps != mdeps:
            d("DEPENDS_ON rows", deps, mdeps)
        con = canon([[sorted((e["src"], e["dst"])), e["opened_by"], e["closed_by"]] for e in s["edges"] if e["rel"] == "CONTRADICTS"])
        mcon = canon([[sorted((sc.ref(names[x["lo"]]), sc.ref(names[x["hi"]]))), x["opened"], x["closed"]] for x in L["contras"]])
        if con != mcon:
            d("CONTRADICTS rows", con, mcon)
    return diffs


def conforms(sc):
    diffs = compare(sc, sc.run_model())
    assert not diffs, "the server differs from the Lean model:\n" + "\n".join(diffs[:40])


def history_kept(before, after):
    """Proposition Append-only history, on the server: every earlier event, change row and revision is still there, unchanged."""
    for k in ("events", "revs"):
        assert after[k][:len(before[k])] == before[k]
    assert after["changes"][:len(before["changes"])] == before["changes"]


# ---------- deterministic cases, one per proposition (and the extra modelled behaviour) ----------
def test_p1_p2_p3_replay_history_and_locality(store):
    """Replay (ledgerRun_replay), append-only history and chains (history_chains, ledgerRun_chains), locality (commitAll_local,
    commitFull_local): a change spreads along live DEPENDS_ON edges only; unrelated facts and RELATED_TO neighbours stay as they were."""
    s = Scenario()
    s.task(s.assert_("x", state="open"), s.assert_("all", rule="all_closed"), s.assert_("plan"), s.assert_("other"), s.assert_("side"))
    s.task(s.link("all", "x"), s.link("plan", "all"))
    graph.commit([{"op": "link", "src": f"fact:{s.ref('side')}", "rel": "RELATED_TO", "dst": f"fact:{s.ref('x')}"}], "conf")  # not modelled: no truth
    s.occ.append({"kind": "task", "acts": [], "disputes": []}); s.real.append((True, snapshot(s)))  # an event that writes no fact
    before = snapshot(s)
    s.task(s.set_state("x", "done"))
    s.task(s.revise("other"), s.revise("other"))
    s.task(s.revise("x"))
    history_kept(before, snapshot(s))
    conforms(s)
    f = s.real[-1][1]["facts"]
    assert f[s.ref("side")]["event_id"] == 1 and f[s.ref("plan")]["truth"] == "needs_verification"


def test_p4_stale_versions_refuse_the_whole_task(store):
    """No lost update (commitAll_no_lost_update, stale_refused): a stale version anywhere refuses everything; a fact the same task
    already changed skips the check."""
    s = Scenario()
    s.task(s.assert_("a", state="open"), s.assert_("b"))
    old = s.version("a")
    s.task(s.revise("b"))
    s.task(s.revise("a", ev=old), s.revise("b", ev=old))          # b is stale: nothing at all happens, a included
    s.task(s.set_state("a", "done"), s.revise("a", ev=old))        # a was changed earlier in the task: no check
    s.task(s.retract("b", ev=0))
    conforms(s)
    assert [ok for ok, _ in s.real] == [True, True, False, True, False]


def test_p5_idempotent_retries(store):
    """full_idempotent_retry, full_retry_different: the same key and digest give the original event and change nothing; the same key
    with another change set is refused; a refused task binds no key."""
    s = Scenario()
    first = [s.assert_("a", state="open")]
    other = [s.assert_("b")]
    stale = [s.revise("a", ev=99)]
    replies, states = [], []
    for key, pairs in (("k1", first), ("k1", first), ("k1", other), ("k2", stale), ("k2", other), ("k2", first)):
        try:
            out = graph.commit([o for o, _ in pairs], "conf", idempotency_key=key)
            replies.append({"event": out["event_id"], "replayed": out["replayed"]})
        except (Conflict, Invalid):
            replies.append("refused")
        states.append((q("SELECT count(*) n FROM kg.event")[0]["n"], {r["ref"]: record(r, None) for r in q(
            "SELECT n.ref, f.* FROM kg.fact f JOIN kg.node n ON n.id=f.node_id")}))
    digest = {json.dumps([o for o, _ in p], sort_keys=True): n for n, p in enumerate((first, other, stale))}
    reqs = [{"key": int(k[1:]), "digest": digest[json.dumps([o for o, _ in p], sort_keys=True)], "acts": [m for _, m in p]}
            for k, p in (("k1", first), ("k1", first), ("k1", other), ("k2", stale), ("k2", other), ("k2", first))]
    model = oracle({"kind": "serve", "fuel": 100000, "facts": 2, "requests": reqs})[0]
    assert replies == [m["reply"] for m in model]
    for (events, facts), m in zip(states, model):  # after every request, retries and refusals included
        assert events == m["events"]
        for n in ("a", "b"):  # a fact the server does not have is the model's never-written record
            assert facts.get(s.ref(n), BLANK) == m["mem"][s.i(n)], (n, events)
        assert set(facts) <= {s.ref("a"), s.ref("b")}


INPUTS = {  # how each kind of input is made on the server, and what the model calls it (checked against the server before use)
    "open": {"mark": "clear", "truth": "recorded", "phase": "open"},
    "done": {"mark": "clear", "truth": "recorded", "phase": "done"},
    "cancelled": {"mark": "clear", "truth": "recorded", "phase": "cancelled"},
    "note": {"mark": "clear", "truth": "recorded", "phase": "absent"},
    "retracted": {"mark": "retracted", "truth": "recorded", "phase": "open"},
    "contradicted": {"mark": "clear", "truth": "contradicted", "phase": "open"},
    "unverified": {"mark": "clear", "truth": "needs_verification", "phase": "done"},
    "waiting": {"mark": "clear", "truth": "recorded", "phase": "open", "out_of_time": True},
}


def test_p6_rules_on_every_kind_of_input(store):
    """rules_open, rules_all_closed, recompute_keeps_verified: the server's computed conclusion for each rule over each set of at most two
    inputs equals ruleAnswer on the same inputs, and the next truth label equals recompute's."""
    later = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(days=30)).isoformat()
    a = lambda k, st, **kw: {"op": "assert", "entity": E, "key": k, "value": k, "type": "action", "state": st, **kw}
    graph.commit([a("open", "open"), a("done", "done"), a("cancelled", "cancelled"), {"op": "assert", "entity": E, "key": "note", "value": "n"},
                  a("retracted", "open"), a("contradicted", "open"), a("unverified", "done"), a("waiting", "open", valid_from=later),
                  {"op": "assert", "entity": E, "key": "foil", "value": "foil"}, {"op": "assert", "entity": E, "key": "foil2", "value": "foil"}], "conf")
    kinds = list(INPUTS)
    sets = [()] + [(k,) for k in kinds] + [(x, y) for n, x in enumerate(kinds) for y in kinds[n + 1:]]
    ops, reqs = [], []
    for n, ins in enumerate(sets):
        for rule in ("all_closed", "any_open"):
            ops.append({"op": "assert", "entity": E, "key": f"r{n}.{rule}", "value": "r", "type": "conclusion", "rule": rule, "verified": n % 2 == 0,
                        "depends_on": [f"{E}/{k}" for k in ins]})
            reqs.append({"kind": "rules", "any_open": rule == "any_open", "previous": "recorded", "verified": n % 2 == 0,
                         "inputs": [{"out_of_time": False, **INPUTS[k]} for k in ins]})
    graph.commit(ops, "conf")  # inputs are linked while current; they change afterwards and the rules follow
    graph.commit([{"op": "retract", "fact": f"{E}/retracted", "reason": "r", "expected_version": 1},
                  {"op": "contradict", "a": f"{E}/contradicted", "b": f"{E}/foil2"},
                  {"op": "contradict", "a": f"{E}/unverified", "b": f"{E}/foil"}], "conf")
    graph.commit([{"op": "retract", "fact": f"{E}/foil", "reason": "r", "expected_version": 3}], "conf")  # releases unverified
    for k, want in INPUTS.items():  # the inputs are what the table says
        f = q("SELECT f.* FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", f"{E}/{k}")[0]
        got = {"mark": f["invalid"] or "clear", "truth": f["truth"], "phase": PHASE[f["state"]]}
        if want.get("out_of_time"):
            got["out_of_time"] = bool(f["waiting"])
        assert got == want, k
    model = oracle(*reqs)
    for o, m in zip(ops, model):
        f = q("SELECT f.*, r.data FROM kg.fact f JOIN kg.node n ON n.id=f.node_id JOIN facts r ON r.id=f.rev_id WHERE n.ref=%s", f"{E}/{o['key']}")[0]
        assert (ANSWER[f["data"]["result"]], f["truth"], f["verified_at"] is not None) == (m["answer"], m["next_truth"], m["verified"]), (o, m)


def test_p7_only_live_dependencies_spread(store):
    """reactions_downstream and the hard/soft rule: a hard change flags what depends on it through live DEPENDS_ON edges, a soft one
    (verify) does not flag handwritten facts, closed edges and other relationships carry nothing."""
    s = Scenario()
    s.task(s.assert_("base"), s.assert_("mid"), s.assert_("top"), s.assert_("cut"), s.assert_("rel"))
    s.task(s.link("mid", "base"), s.link("top", "mid"), s.link("cut", "base"))
    s.task(s.unlink("cut", "base"))
    graph.commit([{"op": "link", "src": f"fact:{s.ref('rel')}", "rel": "BLOCKS", "dst": f"fact:{s.ref('base')}"}], "conf")
    s.occ.append({"kind": "task", "acts": [], "disputes": []}); s.real.append((True, snapshot(s)))
    s.task(s.verify("base"))      # soft
    s.task(s.revise("base"))      # hard: mid, then top
    conforms(s)


def test_p8_late_information_keeps_the_newer_fact(store):
    """late_keeps_current, archive_is_late, and the cases that do rewrite (same time, unknown times)."""
    t = lambda d: dt.datetime(2026, 1, d, tzinfo=dt.timezone.utc)
    ts = lambda d: int(t(d).timestamp())
    cases = [("older", 5, 3), ("same", 5, 5), ("newer", 5, 7), ("unknown_current", None, 3), ("unknown_submitted", 5, None)]
    reqs, outs = [], []
    for key, cur, sub in cases:
        op = {"op": "assert", "entity": E, "key": key, "value": "first", "type": "action", "state": "open"}
        graph.commit([op], "conf", occurred_at=t(cur) if cur else None)
        f = q("SELECT f.*, n.id nid FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", f"{E}/{key}")[0]
        rv = {"op": "revise", "fact": f"{E}/{key}", "value": "second", "state": "done", "expected_version": f["event_id"]}
        out = graph.commit([rv], "conf", occurred_at=t(sub) if sub else None)
        g = q("SELECT f.* FROM kg.fact f WHERE node_id=%s", f["node_id"])[0]
        late = q("""SELECT f.*, n.ref FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref LIKE %s""", f"{E}/{key}~late%")
        outs.append((f, g, late, out))
        reqs.append({"kind": "late", "occurred": ts(cur) if cur else None, "submitted": ts(sub) if sub else None, "revision": f["rev_id"],
                     "truth": f["truth"], "phase": PHASE[f["state"]], "new_revision": 0, "new_truth": "recorded", "new_phase": "done",
                     "current_id": f["node_id"]})
    for (f, g, late, out), m, (key, cur, sub) in zip(outs, oracle(*reqs), cases):
        if m["kept"]:
            assert (g["rev_id"], g["truth"], g["state"]) == (f["rev_id"], f["truth"], f["state"]), key
            assert len(late) == 1 and late[0]["invalid"] == m["archive"]["mark"], key
            assert q("SELECT value FROM facts WHERE id=%s", late[0]["rev_id"])[0]["value"] == "second", key  # the submitted text is kept
            assert int(late[0]["valid_to"].timestamp()) == m["archive"]["valid_to"], key
            assert q("SELECT 1 FROM kg.edge WHERE rel='RELATED_TO' AND src=%s AND dst=%s", late[0]["node_id"], m["archive"]["related_to"]), key
        else:
            assert not late and g["rev_id"] != f["rev_id"] and (g["truth"], PHASE[g["state"]]) == (m["truth"], m["phase"]), key


def test_p9_complete_filter_and_paging(store, monkeypatch):
    """complete_is_all, pages_complete, page totals, changed_restarts, other_query_refused, valid_at (find_at): find_facts against
    results/readPage on the same table."""
    now = dt.datetime.now(dt.timezone.utc)
    day = dt.timedelta(days=1)
    rnd = random.Random(9)
    ops = []
    for n in range(14):
        op = {"op": "assert", "entity": f"project:f{n % 3}", "key": f"k{n:02d}", "value": f"v{n}", "type": rnd.choice(["action", "note", "hold"])}
        if op["type"] != "note":
            op["state"] = rnd.choice(["open", "done"]); op["waiting_on"] = rnd.choice(["project", "us"])
        if n % 4 == 0:
            op["valid_from"] = (now - 10 * day).isoformat(); op["valid_to"] = (now + (5 if n % 8 else -3) * day).isoformat()
        if n % 5 == 1:
            op["due_on"] = (now + (n - 7) * day).date().isoformat()
        ops.append(op)
    # facts that ended in the past: asserted current, then ended by `set`; the clock records the expiry
    graph.commit([o for o in ops if "valid_to" not in o or o["valid_to"] > now.isoformat()], "conf")
    ended = [o for o in ops if "valid_to" in o and o["valid_to"] <= now.isoformat()]
    for o in ended:  # make it current, then end it in the past through set; the clock records the expiry
        graph.commit([{**o, "valid_to": (now + day).isoformat()}], "conf")
        f = q("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", f"{o['entity']}/{o['key']}")[0]
        graph.commit([{"op": "set", "fact": f"{o['entity']}/{o['key']}", "valid_to": o["valid_to"], "expected_version": f["event_id"]}], "conf")
    graph.expire_due()
    graph.commit([{"op": "retract", "fact": "project:f1/k01", "reason": "r", "expected_version":
                   q("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref='project:f1/k01'")[0]["event_id"]}], "conf")

    def table():
        rows = q("""SELECT f.rev_id, e.ref entity, f.key, f.type, f.state, f.waiting_on, f.owner, f.topic, f.truth, f.due_on, f.verified_at,
                           f.valid_from, f.valid_to, f.invalid FROM kg.fact f JOIN kg.node e ON e.id=f.entity_id""")
        rank = lambda col: {v: n for n, v in enumerate(sorted({r[col] for r in rows if r[col] is not None}, key=lambda s: s.encode()))}
        ranks = {c: rank(c) for c in ("entity", "key", "type", "waiting_on", "owner", "topic")}
        sec = lambda v: int(v.timestamp()) if v else None
        tab = [{"id": r["rev_id"], "entity": ranks["entity"][r["entity"]], "key": ranks["key"][r["key"]], "type": ranks["type"][r["type"]],
                "state": r["state"], "waiting_on": ranks["waiting_on"].get(r["waiting_on"]), "owner": ranks["owner"].get(r["owner"]),
                "topic": ranks["topic"].get(r["topic"]), "truth": r["truth"], "due_on": r["due_on"] and r["due_on"].toordinal(),
                "verified_at": sec(r["verified_at"]), "valid_from": sec(r["valid_from"]), "valid_to": sec(r["valid_to"]), "mark": r["invalid"] or "clear"}
               for r in rows]
        tab.sort(key=lambda r: (r["entity"], r["key"]))
        return tab, ranks

    queries = [({}, []), ({"type": "action"}, ["type:action"]), ({"state": "open", "waiting_on": "project"}, ["state:open", "waiting_on:project"]),
               ({"entity": "project:f2"}, ["entity:project:f2"]), ({"due_before": (now + day).date().isoformat()}, ["due"]),
               ({"valid_at": (now - 5 * day).isoformat()}, ["valid_at"]), ({"valid_at": (now + 7 * day).isoformat(), "type": "hold"}, ["valid_at", "type:hold"])]

    def conds(filters, ranks):
        out = []
        for k, v in filters.items():
            if k in ("type", "waiting_on", "entity"):
                out.append({"kind": k, "value": ranks[k].get(v, 10 ** 6)})
            elif k == "state":
                out.append({"kind": "state", "phase": v, "value": 0})
            elif k == "due_before":
                out.append({"kind": "due_before", "value": dt.date.fromisoformat(v).toordinal()})
        return out

    head = lambda: q("SELECT event_id FROM kg.head")[0]["event_id"]

    def decode(cursor, ranks):  # the server's opaque cursor, as the model's fields (the query is compared by the refusal checks)
        if cursor is None:
            return None
        _, last, seen, *_ = json.loads(base64.urlsafe_b64decode(cursor))
        return {"last": [ranks["entity"][last[0]], ranks["key"][last[1]]], "seen": seen}

    def same_page(o, mp, ranks, first):
        """One the server page against one readPage page: rows, total, flags, and the continuation."""
        assert [r["id"] for r in o["results"]] == mp["rows"] and o["total"] == mp["total"] and o["as_of_event"] == mp["as_of"]
        assert o["complete"] == mp["complete"] and bool(o.get("restart")) == mp["restart"]
        assert o.get("last_page") == (None if first else mp["last_page"])
        assert o.get("changed_since_first_page") == (None if first else mp["restart"])
        n = mp["next"]
        assert decode(o["next_cursor"], ranks) == (n and {"last": n["last"], "seen": n["seen"]})

    for filters, _ in queries:
        tab, ranks = table()
        snap = {"kind": "filter", "table": tab, "head": head(), "now": int(time.time()), "qid": 1, "conds": conds(filters, ranks),
                "valid_at": int(dt.datetime.fromisoformat(filters["valid_at"]).timestamp()) if "valid_at" in filters else None}
        one = retrieval.find_facts(filters, limit=100)
        pages = [retrieval.find_facts(filters, limit=3)]  # the server follows its own cursors, the model its own (no cursor crosses over)
        while pages[-1]["next_cursor"] and len(pages) < 100:
            pages.append(retrieval.find_facts(filters, limit=3, cursor=pages[-1]["next_cursor"]))
        whole, chain = oracle({**snap, "limit": 100, "cursor": None}, {**snap, "limit": 3, "cursor": None, "follow": True})
        assert [r["id"] for r in one["results"]] == whole["results"], filters
        same_page(one, whole["page"], ranks, True)
        if filters.get("valid_at") == queries[5][0]["valid_at"]:  # facts that held then and have expired since are in the answer
            assert any(r["mark"] == "expired" and r["id"] in whole["results"] for r in tab)
        assert len(pages) == len(chain["chain"]), filters
        for k, (o, mp) in enumerate(zip(pages, chain["chain"])):
            same_page(o, mp, ranks, k == 0)
        assert [r["id"] for p in pages for r in p["results"]] == whole["results"], filters  # pages_complete

    # unchanged head: a cursor from another query is refused on both sides
    tab, ranks = table()
    snap = {"kind": "filter", "table": tab, "head": head(), "now": int(time.time()), "qid": 1, "conds": conds({"type": "action"}, ranks),
            "valid_at": None, "limit": 2}
    p1 = retrieval.find_facts({"type": "action"}, limit=2)
    first, = oracle({**snap, "cursor": None})
    same_page(p1, first["page"], ranks, True)
    other, = oracle({**snap, "cursor": {**first["page"]["next"], "query": 2}})
    assert other["page"] == "refused"
    with pytest.raises(Invalid, match="different query"):
        retrieval.find_facts({"type": "note"}, limit=2, cursor=p1["next_cursor"])
    # a change between pages: each side continues with its own first-page cursor
    ranks0 = ranks
    graph.commit([{"op": "assert", "entity": "project:f0", "key": "zz", "value": "new"}], "conf")
    tab, ranks = table()  # the same cursor position, renumbered for the new table (a new key shifts the ranks)
    back = {c: {n: v for v, n in ranks0[c].items()} for c in ("entity", "key")}
    nxt = first["page"]["next"]
    nxt = {**nxt, "last": [ranks["entity"][back["entity"][nxt["last"][0]]], ranks["key"][back["key"][nxt["last"][1]]]]}
    changed, = oracle({**snap, "table": tab, "head": head(), "conds": conds({"type": "action"}, ranks), "cursor": nxt})
    p2 = retrieval.find_facts({"type": "action"}, limit=2, cursor=p1["next_cursor"])
    same_page(p2, changed["page"], ranks, False)
    assert changed["page"]["restart"] and p2["next_cursor"] is None


def test_p10_index_and_usage_are_not_inputs(store, embed, monkeypatch):
    """index_not_input, reindex_keeps_world: the same requests give the same world whether or not a search index exists, and
    reindexing, searching and usage telemetry (feedback included) change no fact, link or event."""
    def run():
        s = Scenario()
        s.task(s.assert_("a", state="open"), s.assert_("b"), s.assert_("c", rule="any_open"))
        s.task(s.link("c", "a"), s.revise("b"))
        s.task(s.set_state("a", "done"))
        return s
    s1 = run()
    w1 = norm_world()
    vectors.reindex(); vectors.fill_pending()
    retrieval.search("text", None, None, None, False, 10)
    rid = "00000000-0000-0000-0000-000000000001"
    usage.start()
    usage.submit("read", {"id": rid, "at": dt.datetime.now(dt.timezone.utc), "user": "conf", "tool": "get_state", "historical": False,
                          "latency_ms": 1, "ok": True, "config_version": "x", "facts": [(s1.real[-1][1]["facts"][s1.ref("a")]["rev_id"], 0, True)]})
    usage.submit("link", {"event_id": 3, "ids": [rid], "user": "conf", "cited": [s1.ref("a")]})
    assert usage.flush() and q("SELECT count(*) n FROM usage.retrieval_feedback")[0]["n"] == 1
    assert norm_world() == w1                                   # reindex_keeps_world, on the server
    name = db.DSN.rsplit("dbname=", 1)[1] + "_b"                 # the same requests on a second store that never had an index
    with psycopg.connect(f"{os.environ['CAIRN_TEST_PG']} dbname=postgres", autocommit=True) as c:
        c.execute(f"CREATE DATABASE {name}")
    first = db.DSN
    try:
        db.DSN = f"{os.environ['CAIRN_TEST_PG']} dbname={name}"
        db.migrate(); embed.up = False
        s2 = run()
        assert norm_world() == w1                               # index_not_input, on the server
        assert not q("SELECT 1 FROM kg.passage WHERE input_hash IS NOT NULL")
    finally:
        db.DSN = first; embed.up = True
        with psycopg.connect(f"{os.environ['CAIRN_TEST_PG']} dbname=postgres", autocommit=True) as c:
            c.execute(f"DROP DATABASE IF EXISTS {name} WITH (FORCE)")
    m = s1.run_model()
    assert not compare(s1, m) and not compare(s2, m)


def norm_world():
    """The world without ids and times that only say when something was stored."""
    with db.connect() as c:
        facts = c.execute("""SELECT n.ref, f.state, f.truth, f.invalid, f.rule, f.waiting, f.event_id, r.value, r.data
                             FROM kg.fact f JOIN kg.node n ON n.id=f.node_id JOIN facts r ON r.id=f.rev_id ORDER BY n.ref""").fetchall()
        edges = c.execute("""SELECT s.ref, e.rel, d.ref, e.opened_by, e.closed_by FROM kg.edge e JOIN kg.node s ON s.id=e.src JOIN kg.node d ON d.id=e.dst
                             ORDER BY 1, 2, 3""").fetchall()
        events = c.execute("SELECT id, prev_id, type FROM kg.event ORDER BY id").fetchall()
        changes = c.execute("SELECT event_id, ord, op, delta - 'verified_at' d FROM kg.change ORDER BY 1, 2").fetchall()
    return facts, edges, events, changes


def test_gates_cycles_and_size(store, monkeypatch):
    """Cycle rejection (reachB_iff, commitFull_cycle_refused, waiting edges count) and the size gate (chain_fifty_blocked,
    chain_forty_nine_allowed; the clock is exempt) through the server, against overSize and reachB."""
    future = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(days=3)).isoformat()
    graph.commit([{"op": "assert", "entity": E, "key": f"n{k}", "value": "v"} for k in range(52)], "conf")
    link = lambda a, b, **kw: {"op": "link", "src": f"fact:{E}/n{a}", "rel": "DEPENDS_ON", "dst": f"fact:{E}/n{b}", **kw}
    graph.commit([link(k + 1, k) for k in range(49)], "conf")         # n1..n49 depend on their predecessor: 49 edges
    graph.commit([link(51, 50, valid_from=future)], "conf")             # a waiting edge
    deps = [{"dependent": k + 1, "prerequisite": k, "live": True} for k in range(49)] + [{"dependent": 51, "prerequisite": 50, "live": False}]
    # reachB es q d: from the new prerequisite q, following prerequisites (waiting edges too), d is reached: link d q is a cycle
    m49, m50 = oracle({"kind": "gates", "deps": deps, "seeds": [0], "reach": [[49, 0], [51, 50], [0, 49]]},
                      {"kind": "gates", "deps": deps + [{"dependent": 50, "prerequisite": 49, "live": True}], "seeds": [0], "reach": []})
    v = lambda k: q("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", f"{E}/n{k}")[0]["event_id"]
    rev0 = lambda: {"op": "revise", "fact": f"{E}/n0", "value": f"changed {time.time()}", "expected_version": v(0)}
    def ok(ops):
        try:
            graph.commit(ops, "conf"); return True
        except Invalid:
            return False
    assert ok([rev0()]) is (not m49["over_size"])                       # a chain of 49 live edges is allowed
    assert ok([link(50, 49), rev0()]) is (not m50["over_size"])         # 50 is refused, and the link with it
    assert m49["reaches"] == [True, True, False]
    assert ok([link(0, 49)]) is (not m49["reaches"][0])                 # 49 already depends on 0, through 49 edges
    assert ok([link(50, 51)]) is (not m49["reaches"][1])                # the waiting edge still closes a cycle
    assert ok([link(49, 0)]) is True                                    # not a cycle (49 -> 0 exists already: kept as it is)


def test_contradictions_open_close_and_keep_closed_rows(store):
    """contradict_both / ledger_contradict, ledger_resolve_last, ledger_retract_closes, commitLedger_keeps_closed_rows, and the
    clock's expiry closing contradictions (clockLedger_expire_closes)."""
    s = Scenario()
    soon = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=2)).isoformat()
    s.task(s.assert_("a"), s.assert_("b"), s.assert_("c", state="open"), s.assert_("r", rule="all_closed"), s.assert_("t"), s.link("r", "c"))
    s.task(s.contradict("a", "b"), s.contradict("c", "t"))   # both pairs contradicted; the rule over c becomes unknown
    s.task(s.resolve("a", "b"))                 # the last row of a and of b: both wait for a person
    s.task(s.contradict("a", "b"))              # a new row; the closed one stays as it was
    s.task(s.retract("a"))                      # closes a's row; b is released
    v = s.version("t")  # a change of dates only: the model sees a soft write of t
    graph.commit([{"op": "set", "fact": s.ref("t"), "valid_to": soon, "expected_version": v}], "conf")
    s.occ.append({"kind": "task", "acts": [{"kind": "fact", "op": "set", "fact": s.i("t"), "expected_version": v, "set": {}}], "disputes": []})
    s.real.append((True, snapshot(s)))
    time.sleep(2.3)
    s.clock(ended=["t"])                         # expiry closes c-t; c is released and the rule over c recomputed
    s.task(s.contradict("a", "t"))              # refused: both are no longer current
    conforms(s)


def test_clock_starts_and_ends_facts_and_edges(store):
    """clockLedger: started facts, ended facts, started and ended DEPENDS_ON edges, rebased dependents (rebased_flags)."""
    s = Scenario()
    soon = lambda ms: (dt.datetime.now(dt.timezone.utc) + dt.timedelta(milliseconds=ms)).isoformat()
    s.task(s.assert_("x", state="done"), s.assert_("w", state="open", valid_from=soon(2000)), s.assert_("rule", rule="all_closed"),
           s.assert_("plan"), s.assert_("y", state="done"))
    s.task(s.link("rule", "x"))
    edge_end, edge_start = soon(2000), soon(2000)
    for src, dst, kw in (("plan", "x", {"valid_to": edge_end}), ("rule", "y", {"valid_from": edge_start})):
        graph.commit([{"op": "link", "src": f"fact:{s.ref(src)}", "rel": "DEPENDS_ON", "dst": f"fact:{s.ref(dst)}", **kw}], "conf")
        s.occ.append({"kind": "task", "acts": [{"kind": "link", "dependent": s.i(src), "prerequisite": s.i(dst), "live": "valid_from" not in kw}],
                      "disputes": []})
        s.real.append((True, snapshot(s)))
    time.sleep(2.4)
    s.clock(started=["w"], ended_edges=[("plan", "x")], started_edges=[("rule", "y")])
    conforms(s)


# ---------- generated sequences (bounded, reproducible seeds) ----------
NAMES = ["a", "b", "c", "d", "e"]


def generated(rnd, steps, entity=None):
    s = Scenario(entity)
    state = lambda n: q("SELECT f.* FROM kg.fact f JOIN kg.node x ON x.id=f.node_id WHERE x.ref=%s", s.ref(n))
    def current(n):
        r = state(n); return r[0] if r and r[0]["invalid"] is None else None
    def edges(rel):  # this scenario's edges only (both ends in its entity)
        return {(a.rsplit("/", 1)[1], b.rsplit("/", 1)[1]) for a, b in
                ((r["s"], r["d"]) for r in q("""SELECT s.ref s, d.ref d FROM kg.edge e JOIN kg.node s ON s.id=e.src JOIN kg.node d ON d.id=e.dst
                                                WHERE e.closed_by IS NULL AND e.rel=%s AND s.ref LIKE %s AND d.ref LIKE %s""",
                                             rel, s.e + "/%", s.e + "/%"))}
    for _ in range(steps):
        pairs, disputes, named, released = [], [], set(), set()
        for _ in range(rnd.randint(1, 3)):
            n = rnd.choice(NAMES); f = current(n); r = state(n)
            if n in released:  # finding 6: the server releases a retracted fact's partners at once, the model after all operations
                continue
            kind = rnd.choice(["assert", "revise", "set", "retract", "verify", "stale"] + ["link", "unlink", "contradict", "resolve"] * 2)
            if not r or (r and r[0]["invalid"] in ("retracted", "expired") and kind in ("assert", "revise")):
                if n in named:
                    continue
                rule = rnd.choice([None, None, "all_closed", "any_open"])
                pairs.append(s.assert_(n, state=None if rule else rnd.choice([None, "open", "done"]), rule=rule))
            elif not f or n in named:
                continue
            elif kind == "revise":
                pairs.append(s.revise(n))
            elif kind == "set" and f["state"]:
                pairs.append(s.set_state(n, rnd.choice(["open", "done", "cancelled"])))
            elif kind == "retract":
                pairs.append(s.retract(n))
                released |= {y for x, y in edges("CONTRADICTS") if x == n} | {x for x, y in edges("CONTRADICTS") if y == n}
            elif kind == "verify" and not f["rule"] and f["truth"] != "contradicted":
                pairs.append(s.verify(n))
            elif kind == "stale":
                pairs.append(s.revise(n, ev=max(0, f["event_id"] - 1)))
            elif kind in ("link", "unlink", "contradict", "resolve"):
                m = rnd.choice([x for x in NAMES if x != n])
                if not current(m) or m in named or m in released:
                    continue
                if kind == "link":
                    pairs.append(s.link(n, m))
                elif kind == "unlink" and (n, m) in edges("DEPENDS_ON"):
                    pairs.append(s.unlink(n, m))
                elif kind == "contradict":
                    disputes.append(s.contradict(n, m))
                elif kind == "resolve" and ({(n, m), (m, n)} & edges("CONTRADICTS")):
                    disputes.append(s.resolve(n, m))
                else:
                    continue
                named.add(m)
            else:
                continue
            named.add(n)
        if pairs or disputes:
            s.task(*pairs, *disputes)
    return s


@pytest.mark.parametrize("seed", range(25))
def test_generated_steps_conform(store, seed):
    """Bounded random tasks (seeded): every step that the model describes gives the state commitLedger gives from the state before it.
    Every step is compared; known model limitations exempt only the facts and fields they explain (see `exemptions`)."""
    s = generated(random.Random(seed), 16)
    diffs, compared, exempted = transitions(s)
    kinds = sorted(o["op"] if o["op"] != "unlink" or "DEPENDS" in o["rel"] else "resolve" for ops in s.ops for o in ops)
    print(f"seed {seed}: {compared} steps compared, {len(exempted)} with exemptions: {exempted}; operations: "
          + ", ".join(f"{k} {kinds.count(k)}" for k in dict.fromkeys(kinds)))
    assert not diffs, "the server differs from the Lean model:\n" + "\n".join(diffs[:40])


# ---------- concurrency: what concurrent writers commit is a sequential history the model accepts ----------
def test_concurrent_commits_are_a_sequential_model_history(store):
    """commitAll_no_lost_update under concurrency: 6 writers race on stale-checked revisions of shared facts. The events the server accepted,
    taken in event order with the versions they named, are accepted by the model one after another and give the same memory.
    (The model is sequential; this checks that the server's concurrent runs are serializable in its terms, on this run.)"""
    s = Scenario()
    s.task(s.assert_("a"), s.assert_("b"), s.assert_("r", rule="any_open"), s.assert_("x", state="open"))
    s.task(s.link("r", "x"))
    done, lock = [], threading.Lock()

    def worker(w):
        rnd = random.Random(w)
        for _ in range(8):
            n = rnd.choice(["a", "b", "x"])
            ev = s.version(n); text = rnd.randint(10 ** 6, 10 ** 7)
            op = {"op": "revise", "fact": s.ref(n), "value": f"w{w} {text}", "expected_version": ev}
            act = {"kind": "fact", "op": "revise", "fact": s.i(n), "text": text, "expected_version": ev, "set": {}}
            if n == "x" and rnd.random() < 0.5:  # flip the state (a set that changes nothing is outside the model)
                r = q("SELECT f.state, f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", s.ref(n))[0]
                ev, st = r["event_id"], {"open": "done", "done": "open"}[r["state"]]
                op = {"op": "set", "fact": s.ref(n), "state": st, "expected_version": ev}
                act = {"kind": "fact", "op": "set", "fact": s.i(n), "expected_version": ev, "set": {"phase": st}}
            try:
                out = graph.commit([op], f"w{w}")
                with lock:
                    done.append((out["event_id"], act))
            except Conflict:
                pass
    ts = [threading.Thread(target=worker, args=(w,)) for w in range(6)]
    [t.start() for t in ts]; [t.join() for t in ts]
    for _, act in sorted(done, key=lambda x: x[0]):
        s.occ.append({"kind": "task", "acts": [act], "disputes": []})
    model = s.run_model()
    assert len(done) >= 8 and all(m["accepted"] for m in model["steps"]), [m["accepted"] for m in model["steps"]]
    final = snapshot(s); s.real = [(True, None)] * (len(s.occ) - 1) + [(True, final)]
    last = model["steps"][-1]["ledger"]
    names = {v: k for k, v in s.ids.items()}
    for i, mr in enumerate(last["mem"]):
        f = final["facts"][s.ref(names[i])]
        assert record(f, f["data"]) == mr and f["event_id"] == last["rows"][i]["version"], names[i]
    assert len(final["events"]) == len(last["log"])


# ---------- investigated differences (docs/conformance.md) ----------
def test_link_contradicts_refuses_what_contradict_refuses(store):
    """Defect found by these tests: `link` with CONTRADICTS skipped the check `contradict` makes, so a retracted fact could get an open
    contradiction (and its partner was marked contradicted). disputeStep refuses it, and ledger_retract_closes says a retracted fact
    has no open row. A fact waiting to start is refused too, as `contradict` does (the model does not refuse it: a model limitation)."""
    s = Scenario()
    later = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(days=3)).isoformat()
    s.task(s.assert_("a"), s.assert_("b"))
    s.task(s.retract("a"))
    for x, y in (("a", "b"), ("b", "a")):
        op, m = s.contradict(x, y)
        s.task(({"op": "link", "src": f"fact:{s.ref(x)}", "rel": "CONTRADICTS", "dst": f"fact:{s.ref(y)}"}, m))
    conforms(s)
    assert [ok for ok, _ in s.real] == [True, True, False, False]
    graph.commit([{"op": "assert", "entity": E, "key": "w", "value": "w", "valid_from": later}], "conf")
    with pytest.raises(Invalid, match="current"):
        graph.commit([{"op": "link", "src": f"fact:{s.ref('w')}", "rel": "CONTRADICTS", "dst": f"fact:{s.ref('b')}"}], "conf")


def test_consistency_check_reads_one_snapshot(store, monkeypatch):
    """Scout lead 1: check_consistency compares current state with replayed history. A commit between its reads must not make
    them disagree."""
    graph.commit([{"op": "assert", "entity": E, "key": "a", "value": "1"}], "conf")
    real, fired = db.connect, []

    class Conn:
        def __init__(self, c):
            self.c = c
        def __getattr__(self, k):
            return getattr(self.c, k)
        def __enter__(self):
            self.c.__enter__(); return self
        def __exit__(self, *a):
            return self.c.__exit__(*a)
        def execute(self, sql, *a):
            out = self.c.execute(sql, *a)
            if "FROM kg.fact f JOIN kg.node" in sql and not fired:  # after the current state is read, before the history
                fired.append(1)
                threading.Thread(target=lambda: graph.commit([{"op": "revise", "fact": f"{E}/a", "value": "2", "expected_version": 1}], "conf")).run()
            return out
    monkeypatch.setattr(retrieval.db, "connect", lambda: Conn(real()))
    out = retrieval.check_consistency()
    monkeypatch.setattr(retrieval.db, "connect", real)
    assert fired and out["state_differs_from_history"] == 0 and out["head_not_last_event"] == 0


def test_a_boundary_after_settle_is_settled_before_the_read(store, monkeypatch):
    """Finding 3, fixed. Before: a validity end passing between settle() and the read was filtered out by the read while
    its dependent conclusion still showed the old result. Now the read transaction checks, at its own now(), that nothing is due; if
    something is, it settles and reads again, so the fact and the conclusion describe one moment."""
    soon = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=1.5)).isoformat()
    graph.commit([{"op": "assert", "entity": E, "key": "x", "value": "x", "type": "action", "state": "done", "valid_to": soon},
                  {"op": "assert", "entity": E, "key": "r", "value": "r", "type": "conclusion", "rule": "all_closed", "depends_on": [f"{E}/x"]}], "conf")
    real, calls = graph.settle, []
    monkeypatch.setattr(graph, "settle", lambda: (real(), calls.append(1), len(calls) == 1 and time.sleep(2)))  # the boundary passes after the first
    first = {r["key"]: r for r in retrieval.find_facts({"entity": E})["results"]}
    assert "x" not in first and first["r"]["truth"] == "needs_verification" and first["r"]["data"]["result"] is None and len(calls) == 2


def test_task_order_differs_from_the_model_order(store):
    """Known model limitation (Cairn formal/README.md, Disputes.lean): the model runs fact operations, then retract's closes and
    releases, then contradict/resolve; the server runs a task in its order. Pinned differences: a task that resolves and then retracts one
    pair (model refuses), one that revises a fact after its last contradiction closed (model: needs_verification, the server: recorded), and
    one that retracts a fact and then revises its contradiction partner (the same). Conformance tasks avoid these orders."""
    s = Scenario()
    s.task(s.assert_("a"), s.assert_("b"), s.assert_("c"), s.assert_("d"), s.assert_("e"), s.assert_("f"))
    s.task(s.contradict("a", "b"), s.contradict("c", "d"), s.contradict("e", "f"))
    for first, then in ((s.resolve("a", "b"), s.retract("a")), (s.resolve("c", "d"), s.revise("c")), (s.retract("e"), s.revise("f"))):
        graph.commit([first[0], then[0]], "conf")
        if first[1]["kind"] == "fact":
            s.occ.append({"kind": "task", "acts": [first[1], then[1]], "disputes": []})
        else:
            s.occ.append({"kind": "task", "acts": [then[1]], "disputes": [first[1]]})
        s.real.append((True, snapshot(s))); s.errors = getattr(s, "errors", []) + [None]; s.ops = getattr(s, "ops", []) + [[]]
    model = s.run_model()
    assert [x["accepted"] for x in model["steps"]] == [True, True, False, True, True]      # the server accepted all five
    truth = lambda k, step: (s.real[step][1]["facts"][s.ref(k)]["truth"], model["steps"][step]["ledger"]["mem"][s.i(k)]["truth"])
    assert truth("c", 3) == ("recorded", "needs_verification") and truth("f", 4) == ("recorded", "needs_verification")


def test_the_harness_reports_a_defect_next_to_an_exemption(store):
    """The exemptions cover only the facts, fields and direction they explain. For each kind, in a step that has one: corrupting
    another fact, or giving the exempt fact the version its exemption forbids, is reported at that step."""
    found = {}
    for seed in range(60):
        s = generated(random.Random(seed), 16, f"project:self{seed}")
        diffs, _, exempted = transitions(s)
        assert not diffs
        for step, why in exempted:
            for reason in why:
                found.setdefault(reason.split(" ")[0], (s, step, reason))
        if {"unchanged", "rule"} <= set(found):
            break
    assert {"unchanged", "rule"} <= set(found), sorted(found)
    for kind, (s, step, reason) in found.items():
        snap = s.real[step][1]; original = dict(snap["facts"])
        exempt_ref = reason.rsplit(" ", 1)[1]
        victim = next(ref for ref in snap["facts"] if ref != exempt_ref)
        snap["facts"][victim] = {**snap["facts"][victim], "state": "cancelled" if snap["facts"][victim]["state"] != "cancelled" else "open"}
        diffs, _, _ = transitions(s)
        assert any(x.startswith(f"step {step} {victim.rsplit('/', 1)[1]} record:") for x in diffs), (kind, diffs)
        snap["facts"].clear(); snap["facts"].update(original)
        event = len(snap["events"]); pre = (s.real[step - 1][1] if step else s.start)["facts"][exempt_ref]["event_id"]
        snap["facts"][exempt_ref] = {**snap["facts"][exempt_ref], "event_id": event if kind == "unchanged" else pre}
        diffs, _, _ = transitions(s)
        assert any(x.startswith(f"step {step} {exempt_ref.rsplit('/', 1)[1]} version") for x in diffs), (kind, diffs)
        snap["facts"].clear(); snap["facts"].update(original)


def test_late_news_inside_one_event_is_kept_apart(store):
    """Not modelled (Cairn formal/README.md): two texts for one fact in the same event, the second older. the server applies the late rule
    to the state the first operation left: the older text is archived, the newer stays."""
    graph.commit([{"op": "assert", "entity": E, "key": "p", "value": "first"}], "conf", occurred_at="2026-01-05T00:00:00Z")
    graph.commit([{"op": "revise", "fact": f"{E}/p", "value": "newest", "expected_version": 1, "occurred_at": "2026-01-09T00:00:00Z"},
                  {"op": "revise", "fact": f"{E}/p", "value": "older", "expected_version": 1, "occurred_at": "2026-01-07T00:00:00Z"}], "conf")
    rows = {r["ref"]: r for r in q("SELECT n.ref, f.invalid, r.value FROM kg.fact f JOIN kg.node n ON n.id=f.node_id JOIN facts r ON r.id=f.rev_id")}
    assert rows[f"{E}/p"]["value"] == "newest" and [r["value"] for k, r in rows.items() if "~late" in k and r["invalid"] == "late"] == ["older"]
