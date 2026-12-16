"""Apache AGE validation against relational graph tables, on a throwaway database.

Runs the same small workload both ways and prints facts, not a verdict. Needs superuser on an ISOLATED
Postgres that has both the age and vector extensions available. Never point it at production.
usage: python validation/age.py "host=... port=... user=..."   (creates and drops its own databases)
"""
import random
import subprocess
import sys
import threading
import time

import psycopg

BASE = sys.argv[1]
N, E = 5000, 20000
DB = "age_validation"


def conn(db=DB, user=None, age=True):
    c = psycopg.connect(f"{BASE} dbname={db}" + (f" user={user}" if user else ""), autocommit=True)
    if age:
        c.execute("LOAD 'age'"); c.execute('SET search_path = ag_catalog, "$user", public')
    return c


def cy(c, q, cols="v agtype"):
    return c.execute(f"SELECT * FROM cypher('kgv', $$ {q} $$) AS ({cols})").fetchall()


def report(name, value):
    print(f"{name:58s} {value}", flush=True)


def attempt(fn):
    try:
        return f"ok {fn() or ''}".strip()
    except Exception as e:
        return f"ERROR {type(e).__name__}: {str(e).splitlines()[0][:150]}"


def p(ts, q):
    return sorted(ts)[min(len(ts) - 1, int(len(ts) * q))]


def timed(fn, n=40):
    ts = []
    for _ in range(n):
        t = time.perf_counter(); fn(); ts.append((time.perf_counter() - t) * 1000)
    return f"p50 {p(ts, .5):.1f} ms, p95 {p(ts, .95):.1f} ms"


admin = psycopg.connect(f"{BASE} dbname=postgres", autocommit=True)
for d in (DB, DB + "_restored"):
    admin.execute(f"DROP DATABASE IF EXISTS {d}")
admin.execute(f"CREATE DATABASE {DB}")
c = conn(age=False)
c.execute("CREATE EXTENSION vector"); c.execute("CREATE EXTENSION age")
c = conn()
report("versions", c.execute("SELECT string_agg(extname||' '||extversion, ', ') FROM pg_extension").fetchone()[0])
c.execute("SELECT create_graph('kgv')"); c.execute("SELECT create_vlabel('kgv','Fact')"); c.execute("SELECT create_elabel('kgv','DEPENDS_ON')")

# --- atomicity across graph and tables
c.execute("CREATE TABLE public.rel(id int primary key, emb vector(3))")
try:
    with c.transaction():
        c.execute("INSERT INTO public.rel VALUES (1,'[1,2,3]')"); cy(c, "CREATE (n:Fact {id:-1}) RETURN n"); raise RuntimeError
except RuntimeError:
    pass
report("rollback covers graph and relational rows", (c.execute("SELECT count(*) FROM public.rel").fetchone()[0], cy(c, "MATCH (n:Fact) RETURN count(n)")[0][0]) == (0, "0"))

# --- same random graph in both representations; 30% of edges are closed (no longer valid)
rnd = random.Random(5)
edges = [(rnd.randrange(N), rnd.randrange(N), rnd.random() < .3) for _ in range(E)]
t = time.time()
for i in range(0, N, 1000):
    cy(c, f"UNWIND range({i},{i + 999}) AS i CREATE (:Fact {{id:i}})")
c.execute('CREATE UNIQUE INDEX fact_id ON kgv."Fact" (agtype_access_operator(properties, \'"id"\'::agtype))')
c.execute('ANALYZE kgv."Fact"')
for i in range(0, E, 500):
    rows = ",".join(f"{{s:{s},d:{d},closed:{str(x).lower()}}}" for s, d, x in edges[i:i + 500])
    cy(c, f"UNWIND [{rows}] AS e MATCH (a:Fact {{id:e.s}}), (b:Fact {{id:e.d}}) CREATE (a)-[:DEPENDS_ON {{closed:e.closed}}]->(b)")
report("AGE load", f"{time.time() - t:.1f} s")
t = time.time()
c.execute("CREATE TABLE public.node(id int PRIMARY KEY)"); c.execute(f"INSERT INTO public.node SELECT generate_series(0,{N - 1})")
c.execute("CREATE TABLE public.edge(id bigserial PRIMARY KEY, src int NOT NULL REFERENCES public.node, dst int NOT NULL REFERENCES public.node, closed bool NOT NULL)")
with c.cursor().copy("COPY public.edge(src,dst,closed) FROM STDIN") as cp:
    for e in edges:
        cp.write_row(e)
c.execute("CREATE INDEX ON public.edge(src) WHERE NOT closed")
report("relational load", f"{time.time() - t:.1f} s")
c.execute('CREATE INDEX ON kgv."DEPENDS_ON"(start_id)'); c.execute('CREATE INDEX ON kgv."DEPENDS_ON"(end_id)'); c.execute("ANALYZE")

# --- bounded traversal over CURRENT edges only (what context and truth maintenance need)
CTE = """WITH RECURSIVE w(id,d) AS (SELECT %s::int,0 UNION SELECT e.dst,d+1 FROM w JOIN public.edge e ON e.src=w.id AND NOT e.closed WHERE d<{k})
         SELECT count(DISTINCT id) FROM w WHERE d>0"""
for k in (1, 2, 3):
    start = [rnd.randrange(N) for _ in range(40)]
    it = iter(start * 3)
    fixed = lambda: cy(c, f"MATCH (a:Fact {{id:{next(it)}}})" + "".join(f"-[r{i}:DEPENDS_ON {{closed:false}}]->({'b' if i == k - 1 else f'm{i}'}:Fact)" for i in range(k)) + " RETURN count(DISTINCT b)")
    report(f"AGE fixed {k}-hop, current edges", attempt(lambda: timed(fixed)))
    it2 = iter(start * 3)
    vle = lambda: cy(c, f"MATCH (a:Fact {{id:{next(it2)}}})-[:DEPENDS_ON*1..{k} {{closed:false}}]->(b:Fact) RETURN count(DISTINCT b)")
    report(f"AGE variable length 1..{k}, current edges", attempt(lambda: timed(vle)))
    it3 = iter(start * 3)
    report(f"recursive SQL 1..{k}, current edges", timed(lambda: c.execute(CTE.format(k=k), (next(it3),)).fetchone()))
s = start[0]
a = attempt(lambda: cy(c, f"MATCH (a:Fact {{id:{s}}})-[:DEPENDS_ON*1..3 {{closed:false}}]->(b:Fact) RETURN count(DISTINCT b)")[0][0])
report("same answer as SQL at 3 hops", f"AGE {a}, SQL {c.execute(CTE.format(k=3), (s,)).fetchone()[0]}")
report("range predicate on every edge of a variable path", attempt(lambda: cy(c, f"MATCH p=(a:Fact {{id:{s}}})-[:DEPENDS_ON*1..2]->(b:Fact) WHERE all(r IN relationships(p) WHERE r.closed = false) RETURN count(DISTINCT b)")[0][0]))


# --- new connection cost: the graph cache for variable-length paths is per session
def cold():
    x = conn(); t0 = time.perf_counter(); cy(x, f"MATCH (a:Fact {{id:{s}}})-[:DEPENDS_ON*1..2]->(b:Fact) RETURN count(b)"); d = (time.perf_counter() - t0) * 1000
    m = x.execute("SELECT sum(used_bytes)/1048576 FROM pg_backend_memory_contexts").fetchone()[0]; x.close(); return d, m
r = [cold() for _ in range(5)]
report("AGE first variable-length query in a new connection", f"{p([x[0] for x in r], .5):.0f} ms, backend memory {float(r[0][1]):.0f} MB")


# --- concurrency
def race(fn, n=8):
    errs, b = [], threading.Barrier(n)
    def w(i):
        x = conn()
        try:
            b.wait(); fn(x, i)
        except Exception as e:
            errs.append(f"{type(e).__name__}: {str(e).splitlines()[0][:90]}")
        x.close()
    th = [threading.Thread(target=w, args=(i,)) for i in range(n)]; [x.start() for x in th]; [x.join() for x in th]
    return errs
c.execute("SELECT create_vlabel('kgv','Ent')")
dup = 0
for j in range(10):
    race(lambda x, i: cy(x, f"MERGE (n:Ent {{ref:'v{j}'}}) RETURN n"))
    dup += int(cy(c, f"MATCH (n:Ent {{ref:'v{j}'}}) RETURN count(n)")[0][0]) > 1
report("8 concurrent MERGE of one node: rounds with duplicates", f"{dup} of 10 (no unique index)")
cy(c, "CREATE (:Ent {ref:'ctr', n:0})")
errs = race(lambda x, i: [cy(x, "MATCH (n:Ent {ref:'ctr'}) SET n.n = n.n + 1 RETURN n") for _ in range(25)])
report("8x25 concurrent increments of one property", f"value {cy(c, chr(77) + 'ATCH (n:Ent {ref:' + chr(39) + 'ctr' + chr(39) + '}) RETURN n.n')[0][0]} of 200, {len(errs)} errors {errs[:1]}")
c.execute("CREATE TABLE public.ctr(n int)"); c.execute("INSERT INTO public.ctr VALUES (0)")
race(lambda x, i: [x.execute("UPDATE public.ctr SET n=n+1") for _ in range(25)])
report("same in a table", f"value {c.execute('SELECT n FROM public.ctr').fetchone()[0]} of 200")

# --- integrity between canonical rows and graph
report("foreign key from a table to a vertex", attempt(lambda: c.execute('CREATE TABLE public.fk(v graphid REFERENCES kgv."Fact"(id))') and None))
report("foreign key from an edge to a fact revision row", attempt(lambda: c.execute('ALTER TABLE kgv."DEPENDS_ON" ADD FOREIGN KEY (start_id) REFERENCES kgv."Fact"(id)') and None))
report("DELETE (not DETACH) of a connected vertex", attempt(lambda: cy(c, f"MATCH (n:Fact {{id:{edges[0][0]}}}) DELETE n RETURN n") and "deleted"))

# --- least privilege
c.execute("DROP ROLE IF EXISTS age_ro"); c.execute("CREATE ROLE age_ro LOGIN")
c.execute("GRANT USAGE ON SCHEMA ag_catalog, kgv TO age_ro"); c.execute("GRANT SELECT ON ALL TABLES IN SCHEMA kgv, ag_catalog TO age_ro")
report("LOAD 'age' as an ordinary role", attempt(lambda: conn(user="age_ro").close()))

# --- dump and restore
uri = dict(x.split("=") for x in BASE.split()); hp = ["-h", uri["host"], "-p", uri["port"], "-U", uri["user"]]
admin.execute(f"CREATE DATABASE {DB}_restored")
d = subprocess.Popen(["pg_dump", *hp, "-Fc", DB], stdout=subprocess.PIPE)
r = subprocess.run(["pg_restore", *hp, "-d", DB + "_restored"], stdin=d.stdout, capture_output=True, text=True)
report("pg_restore", "no errors" if r.returncode == 0 else r.stderr.strip().splitlines()[0][:200])
x = attempt(lambda: cy(conn(DB + "_restored"), "MATCH (a:Fact)-[:DEPENDS_ON]->(b:Fact) RETURN count(b)")[0][0])
report("edges after restore", f"{x} (source {cy(c, 'MATCH (a:Fact)-[:DEPENDS_ON]->(b:Fact) RETURN count(b)')[0][0]})")
report("new vertex after restore", attempt(lambda: cy(conn(DB + "_restored"), "CREATE (n:Fact {id:999999}) RETURN id(n)")[0][0]))
report("graph size AGE / relational", c.execute("""SELECT pg_size_pretty(pg_total_relation_size('kgv."DEPENDS_ON"')+pg_total_relation_size('kgv."Fact"')) || ' / ' ||
       pg_size_pretty(pg_total_relation_size('public.edge')+pg_total_relation_size('public.node'))""").fetchone()[0])
c.close()
for d in (DB, DB + "_restored"):
    admin.execute(f"DROP DATABASE IF EXISTS {d} WITH (FORCE)")
admin.execute("DROP ROLE IF EXISTS age_ro")
