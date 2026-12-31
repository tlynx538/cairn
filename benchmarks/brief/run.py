"""Compare today's reads (get_state, search) with the `brief` profiles on the same questions and budget, on a THROWAWAY store.

It starts and removes its own PostgreSQL cluster in a temporary directory (initdb, a private socket, no TCP); it takes no DSN, so it cannot
reach another server. Needs PostgreSQL 15+ binaries on PATH and pgvector installed for them (or CAIRN_BENCH_PGVECTOR=<a pgvector build
root>). Observations are labelled synthetic_benchmark, so they can never become learning data.

usage: python -I run.py <questions.json> <store.json> <out.json> [--budget N|none] [--settings settings.json] [--idlink] [--embed local|fake]
  store.json:     {"facts": [{"entity", "key", "value", "type"?, "state"?, "waiting_on"?, "topic"?, "data"?, "sources"?, ...}],
                   "links": [["entity/key", "DEPENDS_ON", "fact:entity/key" | "entity:type:name"], ...]}
  questions.json: {"questions": [{"id", "set": "dev" | "heldout", "question", "intent", "scope": [refs],
                                  "expected": ["entity/key", ...], "mandatory": ["entity/key", ...]}]}
Metrics per question: needed facts found, must-show facts missed (must be 0), reference tokens returned, latency. Dev and held-out are
reported apart; held-out questions never tune anything. --embed fake: bag-of-words vectors, for a smoke run only.
Example (fictional): python -I run.py example/questions.json example/store.json /tmp/out.json --embed fake --settings example/settings.json
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

import psycopg

os.environ["CAIRN_OBSERVATION_SOURCE"] = "synthetic_benchmark"

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "..", "server")]
from cairn import brief as B, db, graph, rank, retrieval, settings, tokens, vectors  # noqa: E402

BUDGET = 1500
FIELDS = ("type", "state", "waiting_on", "owner", "topic", "due_on", "valid_from", "valid_to", "data", "sources")


def load(rep):
    ops = [{"op": "assert", "entity": f["entity"], "key": f["key"], "value": f["value"] or "-",
            **{k: f[k] for k in FIELDS if f.get(k) not in (None, {}, [])}} for f in rep["facts"]]
    graph.commit(ops, "bench")
    links = [{"op": "link", "src": f"fact:{s}", "rel": r, "dst": d} for s, r, d in rep.get("links", [])]
    if links:
        graph.commit(links, "bench")


def returned(kind, out):
    if kind == "get_state":
        return {f"{x['entity']}/{f['key']}" for x in out for f in x["facts"]}
    if kind == "search":
        return {r["title"].replace(" / ", "/") for r in out if r["kind"] == "fact"}
    return {f"{f['entity']}/{f['key']}" for f in out["facts"]}


def cluster(tmp):
    """A private PostgreSQL in tmp: no TCP, a socket only this process knows."""
    conf = f"listen_addresses = ''\nunix_socket_directories = '{tmp}'\nport = 55498\n"
    if vec := os.environ.get("CAIRN_BENCH_PGVECTOR"):
        lib, share = (subprocess.check_output(["pg_config", f"--{k}"], text=True).strip() for k in ("pkglibdir", "sharedir"))
        conf += f"extension_control_path = '{vec}{share}:$system'\ndynamic_library_path = '{vec}{lib}:$libdir'\n"
    subprocess.run(["initdb", "-D", f"{tmp}/data", "-U", "postgres", "--auth=trust"], check=True, capture_output=True)
    with open(f"{tmp}/data/postgresql.conf", "a") as f:
        f.write(conf)
    subprocess.run(["pg_ctl", "-D", f"{tmp}/data", "-l", f"{tmp}/pg.log", "-w", "start"], check=True, capture_output=True)
    return f"host={tmp} port=55498 user=postgres"


def main(qfile, sfile, ofile, budget=BUDGET, idlink=False, embed="local"):
    tok = tokens.count
    tmp = tempfile.mkdtemp(prefix="cairn-bench-")
    os.chmod(tmp, 0o777)  # initdb may run as another user
    try:  # the cluster is stopped and removed whatever fails, startup included
        pg = cluster(tmp)
        with psycopg.connect(f"{pg} dbname=postgres", autocommit=True) as a:
            a.execute("CREATE DATABASE bench")
        db.DSN = f"{pg} dbname=bench"
        from localembed import Fake, Local
        vectors._call = Local() if embed == "local" else Fake()
        db.migrate(); vectors.activate(vectors.reindex()["config_id"])
        rep, qs = json.load(open(sfile)), json.load(open(qfile))
        load(rep); vectors.fill_pending(100000)
        idl = graph.relink_all(apply=True) if idlink else None  # identifier links for facts loaded before linking (one event)
        rows = []
        for q in qs["questions"]:
            refs = list(dict.fromkeys(q["scope"]))
            want, must = set(q["expected"]), set(q.get("mandatory", []))
            runs = {"get_state": lambda: [retrieval.lean_state(r) for r in refs],
                    "search": lambda: retrieval.lean_search(retrieval.search(q["question"], entity=refs[0] if len(refs) == 1 else None, limit=10))}
            for p in rank.PROFILES:
                runs[f"brief:{p}"] = (lambda p=p: B.brief(refs, q["question"], q.get("intent", "balanced"), budget, profile=p))
            for kind, fn in runs.items():
                fn(); t0 = time.perf_counter(); out = fn(); ms = (time.perf_counter() - t0) * 1000   # warm, then timed
                extra = {}
                if kind.startswith("brief"):
                    extra = {"reply_tokens": out["reply_tokens"], "facts_tokens": out["facts_tokens"], "mandatory_overflow": out["mandatory_overflow"],
                             "complete": out["complete"], "over_budget": out["over_budget"]}
                got = returned(kind.split(":")[0], out)
                rows.append({"q": q["id"], "set": q.get("set", "dev"), "variant": kind, "needed": len(want), "found": len(want & got),
                             "must": len(must), "must_missed": len(must - got), "tokens": tok(out), "ms": round(ms, 1), **extra})
        summary = {}
        for r in rows:
            s = summary.setdefault(r["set"], {}).setdefault(r["variant"], {"needed": 0, "found": 0, "must_missed": 0, "tokens": 0, "ms": []})
            s["needed"] += r["needed"]; s["found"] += r["found"]; s["must_missed"] += r["must_missed"]; s["tokens"] += r["tokens"]; s["ms"].append(r["ms"])
        for v in summary.values():
            for s in v.values():
                ms = sorted(s.pop("ms")); s["ms_median"] = ms[len(ms) // 2]; s["ms_max"] = ms[-1]
        cfg = settings.get()
        out = {"budget": budget if budget != B.MAX_BUDGET else f"cap {B.MAX_BUDGET}", "tokenizer": "cl100k_base " + tokens.SHA256[:12],
               "embedding": vectors._call("/health")["config_id"], "calibration": {"c0": str(cfg.c0), "c1": str(cfg.c1), "b": str(rank.B)},
               "idlink": idl, "store": {"facts": len(rep["facts"]), "links": len(rep.get("links", []))}, "summary": summary, "rows": rows}
        json.dump(out, open(ofile, "w"), indent=1, default=str)
        print(json.dumps(summary, indent=1))
    finally:
        subprocess.run(["pg_ctl", "-D", f"{tmp}/data", "-m", "fast", "stop"], capture_output=True)
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("questions"); ap.add_argument("store"); ap.add_argument("out")
    ap.add_argument("--budget", default=str(BUDGET)); ap.add_argument("--settings", help="a settings file (identifiers, calibration)")
    ap.add_argument("--idlink", action="store_true", help="derive identifier links for the loaded facts before the runs")
    ap.add_argument("--embed", choices=["local", "fake"], default="local")
    a = ap.parse_args()
    if a.settings:
        os.environ["CAIRN_SETTINGS"] = os.path.abspath(a.settings)
    main(a.questions, a.store, a.out, B.MAX_BUDGET if a.budget == "none" else int(a.budget), a.idlink, a.embed)
