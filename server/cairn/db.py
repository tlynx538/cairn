"""Data access for the Cairn knowledge store. Synchronous psycopg; callers run it in a thread."""
from __future__ import annotations

import hashlib
import json
import os
import re
from importlib import resources

import psycopg
import psycopg.sql
from psycopg.rows import dict_row


DSN = os.environ.get("CAIRN_DB_DSN", "postgresql://cairn@db:5432/cairn")
WORD_RE = re.compile(r"[0-9A-Za-zÀ-ÿ]+(?:-[0-9A-Za-zÀ-ÿ]+)*")
STOP = set("""a an and are as at be by can do does for from has have how i in is it its me my of on or our
that the their them they this to us was we were what when where which who whom why will with you your
el la los las de del en y o que por para con un una es son se su sus nos""".split())


def or_tsquery(text: str) -> str:
    """Match ANY meaningful word (full-text 'AND' semantics rarely matches natural questions)."""
    words = [w.lower() for w in WORD_RE.findall(text) if len(w) > 2 and w.lower() not in STOP]
    return " | ".join(dict.fromkeys(w.replace("'", "") for w in words)) or "__cairn_no_word__"


class Conflict(Exception):
    """The fact's head moved since the caller read it (or a concurrent writer won)."""


def connect():
    return psycopg.connect(DSN, row_factory=dict_row, autocommit=False)


def migrate() -> None:
    with connect() as c:
        c.execute(resources.files("cairn").joinpath("schema.sql").read_text())
        c.commit()


def _vec(v: list[float]) -> str:
    return "[" + ",".join(f"{x:.6f}" for x in v) + "]"


def hash_token(token: str) -> str:
    return hashlib.sha256(token.encode()).hexdigest()


# ---------- auth ----------
def user_for_token(token: str):
    with connect() as c:
        return c.execute("SELECT user_name, scopes FROM api_keys WHERE key_hash=%s AND revoked_at IS NULL",
                         (hash_token(token),)).fetchone()


def log_call(user: str, tool: str, duration_ms: int, ok: bool, error: str | None = None, result_chars: int | None = None) -> None:
    try:
        with connect() as c:
            c.execute("INSERT INTO tool_calls (user_name, tool, duration_ms, ok, error, result_chars) VALUES (%s,%s,%s,%s,%s,%s)",
                      (user, tool, duration_ms, ok, (error or None) and error[:300], result_chars))
            c.commit()
    except Exception:  # monitoring must never break a tool call
        pass


def ensure_monitor_role() -> None:
    """Read-only role for dashboards such as Grafana (password from CAIRN_MONITOR_PASSWORD). It reads the numbers in schema mon, never content or keys."""
    pw = os.environ.get("CAIRN_MONITOR_PASSWORD")
    if not pw:
        return
    with connect() as c:
        c.autocommit = True
        exists = c.execute("SELECT 1 FROM pg_roles WHERE rolname='cairn_monitor'").fetchone()
        q = "ALTER" if exists else "CREATE"
        c.execute(psycopg.sql.SQL(q + " ROLE cairn_monitor LOGIN PASSWORD {} CONNECTION LIMIT 5").format(psycopg.sql.Literal(pw)))
        c.execute("GRANT pg_monitor TO cairn_monitor")
        c.execute(psycopg.sql.SQL("GRANT CONNECT ON DATABASE {} TO cairn_monitor").format(psycopg.sql.Identifier(c.info.dbname)))
        for old in ("ALL TABLES IN SCHEMA public", "ALL TABLES IN SCHEMA kg"):
            c.execute(f"REVOKE ALL ON {old} FROM cairn_monitor")
        c.execute("GRANT USAGE ON SCHEMA mon TO cairn_monitor")
        c.execute("GRANT SELECT ON ALL TABLES IN SCHEMA mon TO cairn_monitor")
        c.execute("ALTER ROLE cairn_monitor SET default_transaction_read_only = on")
        c.execute("ALTER ROLE cairn_monitor SET statement_timeout = '15s'")


def count(c, name: str, n: int = 1) -> None:
    """Monitoring counter, committed with the caller's transaction."""
    if n:
        c.execute("INSERT INTO kg.counter VALUES (%s,%s) ON CONFLICT (name) DO UPDATE SET n = kg.counter.n + EXCLUDED.n", (name, int(n)))


def metrics(values: dict) -> None:
    """Store the latest result of checks that are too slow for a dashboard refresh."""
    with connect() as c:
        c.cursor().executemany("INSERT INTO kg.metric VALUES (%s,%s,now()) ON CONFLICT (name) DO UPDATE SET n=EXCLUDED.n, at=now()", list(values.items())); c.commit()


# ---------- the simple interface: one fact, episode or document at a time ----------
def get_state(entity: str, strict: bool = False) -> list[dict]:
    from . import retrieval
    return retrieval.get_state(entity, strict)


def history(entity: str, key: str, limit: int = 20) -> list[dict]:
    """Walk the chain from the head backwards (newest first)."""
    with connect() as c:
        return c.execute("""
            WITH RECURSIVE chain AS (
                SELECT f.*, 0 AS depth FROM fact_heads f WHERE f.entity=%s AND f.key=%s
                UNION ALL
                SELECT p.*, chain.depth + 1 FROM facts p JOIN chain ON p.id = chain.supersedes_id
            )
            SELECT id, value, data, recorded_at, recorded_by, sources, supersedes_id
            FROM chain ORDER BY depth LIMIT %s""", (entity, key, limit)).fetchall()


def record(entity: str, key: str, value: str, user: str, expected_head: int | None, sources: list | None = None, data: dict | None = None) -> dict:
    """Append a revision. expected_head must equal the current head id (None if new key)."""
    from . import graph
    op = {"value": value, "data": data, "sources": sources}
    op |= {"op": "assert", "entity": entity, "key": key} if expected_head is None else {"op": "revise", "fact": f"{entity}/{key}", "expected_head": expected_head}
    out = graph.commit([op], user, type="record")
    r = dict(out["results"][0]); r.pop("fact")
    return {**r, "recorded_at": r["recorded_at"].isoformat(), "event_id": out["event_id"], **({"affected": out["affected"]} if out["affected"] else {})}


def list_entities(prefix: str = "") -> list[dict]:
    from . import graph
    with graph.read_tx() as c:  # counts of current facts at one settled moment
        return c.execute("""SELECT f.entity, count(*) AS keys, max(r.recorded_at) AS last_update FROM kg.current f JOIN facts r ON r.id=f.rev_id
                            WHERE starts_with(f.entity, %s) GROUP BY f.entity ORDER BY last_update DESC""", (prefix,)).fetchall()


def log_episode(task: str, summary: str, user: str, entities: list[str] | None = None, refs: list | None = None) -> dict:
    from . import graph
    r = graph.commit([{"op": "episode", "task": task, "summary": summary, "entities": entities, "refs": refs}], user, type="episode")["results"][0]
    return {"id": r["id"], "recorded_at": r["recorded_at"].isoformat()}


def doc_ref(title: str) -> str:
    import datetime
    import secrets
    slug = re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")[:60] or "doc"
    return f"{datetime.date.today():%Y%m%d}-{slug}-{secrets.token_hex(3)}"


def add_document(title: str, content: str, user: str, entity: str | None = None, kind: str = "doc", sources: list | None = None) -> dict:
    """Store a long text once. Immutable: a new version gets a new ref."""
    from . import graph
    ref = doc_ref(title)
    graph.commit([{"op": "document", "ref": ref, "title": title, "content": content.strip(), "entity": entity, "kind": kind, "sources": sources}], user, type="document")
    with connect() as c:
        n = c.execute("SELECT count(*) n FROM kg.passage p JOIN kg.node n ON n.id=p.node_id WHERE n.kind='document' AND n.ref=%s", (ref,)).fetchone()["n"]
    return {"ref": ref, "chunks": n, "chars": len(content)}


def get_document(ref: str) -> dict:
    ref = ref.split("#")[0]
    with connect() as c:
        r = c.execute("SELECT d.* FROM kg.document d JOIN kg.node n ON n.id=d.node_id WHERE n.kind='document' AND n.ref=%s", (ref,)).fetchone()
    if not r:
        return {"ref": ref, "found": False}
    return {"ref": ref, "found": True, **{k: r[k] for k in ("kind", "entity", "title", "recorded_by", "sources", "created_at", "content")}}


def list_documents(entity: str | None = None, kind: str | None = None, limit: int = 50) -> list[dict]:
    with connect() as c:
        return c.execute("""SELECT n.ref, d.kind, d.entity, d.title, d.created_at, (SELECT count(*) FROM kg.passage p WHERE p.node_id=n.id) AS chunks
                            FROM kg.document d JOIN kg.node n ON n.id=d.node_id WHERE (%(e)s::text IS NULL OR d.entity = %(e)s OR (right(%(e)s, 1) = ':' AND starts_with(d.entity, %(e)s)))
                              AND (%(k)s::text IS NULL OR d.kind = %(k)s) ORDER BY d.created_at DESC, n.ref LIMIT %(l)s""", {"e": entity, "k": kind, "l": limit}).fetchall()


def search(*a, **kw) -> list[dict]:
    from . import retrieval
    return retrieval.search(*a, **kw)


def to_jsonable(rows):
    return json.loads(json.dumps(rows, default=str))
