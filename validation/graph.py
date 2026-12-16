"""The tests that Apache AGE failed, repeated on the relational graph, with a copy of any Cairn database.

Dumps SOURCE, restores it into a new database, and checks that every graph read and write works there without repair.
Concurrency (8 writers, one fact; 8 creators, one fact) is covered by tests/test_graph.py and repeated here on the RESTORED copy.
usage: python validation/graph.py "host=... port=... user=..." <source database>     (isolated server only; drops its copy)
"""
import os
import subprocess
import sys
import threading
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "server"))
import psycopg  # noqa: E402

from cairn import db, graph, retrieval, vectors  # noqa: E402

BASE, SRC = sys.argv[1], sys.argv[2]; DST = f"{SRC}_restored"
hp = {k: v for k, v in (x.split("=") for x in BASE.split())}; hp = ["-h", hp["host"], "-p", hp["port"], "-U", hp["user"]]
fail = 0


def check(name, ok, note=""):
    global fail
    fail += not ok; print(("PASS " if ok else "FAIL ") + name, note, flush=True)


def prints(dsn):
    with psycopg.connect(dsn) as c:
        c.execute("SET TimeZone='UTC'")
        t = [r[0] for r in c.execute("SELECT schemaname||'.'||relname FROM pg_stat_user_tables WHERE schemaname IN ('public','kg') AND relname <> 'tool_calls' ORDER BY 1")]
        return {x: c.execute(f"SELECT count(*), md5(string_agg(md5(t::text), '' ORDER BY md5(t::text))) FROM {x} t").fetchone() for x in t}


def reads():
    ref = f"entity:{retrieval.find_facts({}, 1)['results'][0]['entity']}"
    return db.to_jsonable([{k: v for k, v in retrieval.context(ref, depth=3, include_history=h, max_nodes=200).items()} for h in (False, True)]
                          + [retrieval.find_facts({"type": t}, 500) for t in graph.TYPES] + [retrieval.events(limit=50), retrieval.state_at(200), retrieval.check_consistency()])


with psycopg.connect(f"{BASE} dbname=postgres", autocommit=True) as a:
    a.execute(f"DROP DATABASE IF EXISTS {DST} WITH (FORCE)"); a.execute(f"CREATE DATABASE {DST}")
t = time.time(); d = subprocess.Popen(["pg_dump", *hp, "-Fc", SRC], stdout=subprocess.PIPE)
r = subprocess.run(["pg_restore", *hp, "-d", DST, "--exit-on-error"], stdin=d.stdout, capture_output=True, text=True)
check("plain pg_dump | pg_restore", r.returncode == 0 and d.wait() == 0, f"{time.time() - t:.1f} s {r.stderr[:200]}")
a, b = prints(f"{BASE} dbname={SRC}"), prints(f"{BASE} dbname={DST}")
check("every table identical", a == b, f"{len(a)} tables, {sum(v[0] for v in a.values())} rows")
vectors._call = lambda *x, **k: (_ for _ in ()).throw(vectors.Unavailable("not needed here"))
db.DSN = f"{BASE} dbname={SRC}"; want = reads(); db.DSN = f"{BASE} dbname={DST}"; got = reads()
check("nodes, edges, traversal, filters, history and time travel return the same", want == got)
v = retrieval.check_consistency(); v.pop("texts_waiting_for_index"); check("history and current state agree", not any(v.values()), str(v))
E1 = "project:restore-check"
r1 = graph.commit([{"op": "assert", "entity": E1, "key": "ctr", "value": "0"}, {"op": "assert", "entity": E1, "key": "c", "type": "conclusion", "value": "x", "depends_on": [f"{E1}/ctr"]}], "t")
check("new nodes, facts and edges can be written", r1["previous_event_id"] == want[-3]["events"][0]["id"])


def race(n, fn):
    errs, gate = [], threading.Barrier(n)

    def w(i):
        gate.wait()
        try:
            fn(i)
        except Exception as e:
            errs.append(e)
    th = [threading.Thread(target=w, args=(i,)) for i in range(n)]; [x.start() for x in th]; [x.join() for x in th]; return errs


retries = [0]


def inc(i):
    for _ in range(25):
        while True:
            f = next(x for x in retrieval.get_state(E1) if x["key"] == "ctr")
            try:
                graph.commit([{"op": "revise", "fact": f"{E1}/ctr", "expected_version": f["version"], "value": str(int(f["value"]) + 1)}], f"w{i}"); break
            except db.Conflict:
                retries[0] += 1


t = time.time(); errs = race(8, inc); f = {x["key"]: x for x in retrieval.get_state(E1)}
check("8 x 25 concurrent updates of one fact", not errs and f["ctr"]["value"] == "200", f"value {f['ctr']['value']} of 200, {retries[0]} explicit conflicts retried, {200 / (time.time() - t):.0f} commits/s")
dup = sum(len(race(8, lambda i: graph.commit([{"op": "assert", "entity": E1, "key": f"same{j}", "value": str(i)}], "t"))) != 7 for j in range(10))
check("8 concurrent creators of one fact: one winner", dup == 0, f"{dup} of 10 rounds wrong")
check("dependent conclusion was flagged", f["c"]["truth"] == "needs_verification")
v = retrieval.check_consistency(); check("consistent after the races", not any(x for k, x in v.items() if k != "texts_waiting_for_index"), str(v))
with psycopg.connect(f"{BASE} dbname=postgres", autocommit=True) as a:
    a.execute(f"DROP DATABASE {DST} WITH (FORCE)")
print("ALL PASS" if not fail else f"{fail} FAILED"); sys.exit(bool(fail))
