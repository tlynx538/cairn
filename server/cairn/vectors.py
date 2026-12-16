"""Vector index: versioned setups, content-addressed reuse, and a durable queue for an unavailable embedding service.

A passage is a span (offsets) of a fact revision, episode or document. Its vector is keyed by the setup's config_id and
the hash of the exact text embedded, so unchanged text is never embedded twice and setups never mix.
"""
from __future__ import annotations

import hashlib
import json
import logging
import os
import urllib.error
import urllib.request

from . import db

URL = os.environ.get("CAIRN_EMBED_URL", "http://embed:8791")
log = logging.getLogger("cairn.vectors")


class Unavailable(Exception):
    """The embedding service is down or runs a different setup than the active index."""


def _call(path, body=None, timeout=120):
    req = urllib.request.Request(URL + path, data=None if body is None else json.dumps(body).encode(), headers={"Content-Type": "application/json"})
    try:
        return json.loads(urllib.request.urlopen(req, timeout=timeout).read())
    except urllib.error.HTTPError as e:
        raise ValueError(f"embedding service: {e.code} {e.read().decode()[:200]}") from e
    except (OSError, ValueError) as e:
        raise Unavailable(str(e)) from e


def head(kind, entity, title):
    """Text put before a passage so that it can be understood alone."""
    return f"{entity} {title}: " if kind == "fact" else f"{title or ''}: " if kind == "episode" else f"{title or ''}\n"


def title_of(kind, entity, title):
    return f"{entity} / {title}" if kind == "fact" else title or ""


def active(c):
    r = c.execute("SELECT id FROM kg.embed_config WHERE active").fetchone()
    return r["id"] if r else None


def query_vector(text: str, c) -> tuple[str, list[float]]:
    cid = active(c)
    out = _call("/embed", {"texts": [text], "kind": "query"}, timeout=20)
    if cid is None or out["config_id"] != cid:
        raise Unavailable(f"index uses {cid}, service runs {out['config_id']}")
    return cid, out["vectors"][0]


def encode(items: list[tuple], config_id: str, save: bool = False) -> dict:
    """save: store vectors as they are made (safe: they are keyed by content), so a long job can be interrupted.
    {(head, text): [(start, end, hash, tokens, vector or None if already stored), ...]}"""
    keys = list(dict.fromkeys((head(k, e, t), text) for k, e, t, text in items))
    spans, out, todo = [], {}, {}
    for i in range(0, len(keys), 64):
        r = _call("/split", {"items": keys[i:i + 64]})
        if r["config_id"] != config_id:
            raise Unavailable(f"index uses {config_id}, service runs {r['config_id']}")
        spans += r["spans"]
    for (h, text), sp in zip(keys, spans):
        out[h, text] = [(a, b, hashlib.sha256((h + text[a:b]).encode()).digest()) for a, b in sp]
        todo.update({x[2]: h + text[x[0]:x[1]] for x in out[h, text]})
    with db.connect() as c:
        have = {bytes(r["input_hash"]) for r in c.execute("SELECT input_hash FROM kg.vector WHERE config_id=%s AND input_hash = ANY(%s)", (config_id, list(todo)))}
        db.count(c, "embed_reused", len(have)); db.count(c, "embed_computed", len(todo) - len(have)); c.commit()
    vec, miss = {}, sorted((h for h in todo if h not in have), key=lambda h: len(todo[h]))
    for i in range(0, len(miss), 32):
        r = _call("/embed", {"texts": [todo[h] for h in miss[i:i + 32]], "kind": "passage"}, timeout=600)
        if r["config_id"] != config_id:
            raise Unavailable("embedding setup changed during the request")
        new = {h: (n, v) for h, n, v in zip(miss[i:i + 32], r["tokens"], r["vectors"])}; vec.update(new)
        if save:
            with db.connect() as c:
                c.cursor().executemany("INSERT INTO kg.vector VALUES (%s,%s,%s,%s) ON CONFLICT DO NOTHING", [(config_id, h, n, db._vec(v)) for h, (n, v) in new.items()]); c.commit()
    return {k: [(a, b, h, *vec.get(h, (None, None))) for a, b, h in sp] for k, sp in out.items()}


def prepare(items):
    """Vectors for text about to be written, computed before any lock. None means: write now, index later."""
    if not items:
        return None
    try:
        with db.connect() as c:
            cid = active(c)
        return (cid, encode(items, cid)) if cid else None
    except (Unavailable, ValueError) as e:
        log.warning("embedding deferred: %s", e)
        return None


def _insert(c, cid, node, rev, title, text, parts):
    for n, (a, b, h, tokens, v) in enumerate(parts):
        if v is not None:
            c.execute("INSERT INTO kg.vector VALUES (%s,%s,%s,%s) ON CONFLICT DO NOTHING", (cid, h, tokens, db._vec(v)))
        c.execute("""INSERT INTO kg.passage (node_id, rev_id, ord, start_at, end_at, config_id, input_hash, tsv)
                     VALUES (%s,%s,%s,%s,%s,%s,%s,to_tsvector('simple', %s)) ON CONFLICT DO NOTHING""",
                  (node, rev, n, a, b, cid, h, f"{title} {text[a:b]}"))


def store(c, new_text, prepared) -> bool:
    """Write passages in the caller's transaction. True if any is left for the queue."""
    cid, done = prepared or (None, {})
    if cid and cid != active(c):
        cid, done = None, {}
    pending = False
    for kind, node, rev, entity, title, text in new_text:
        parts = done.get((head(kind, entity, title), text))
        if parts:
            _insert(c, cid, node, rev, title_of(kind, entity, title), text, parts)
        else:
            pending = True
            # to_tsvector refuses more than 1 MB of lexemes, so a large unsplit text is queued in pieces
            step = 200_000
            for n, a in enumerate(range(0, max(len(text), 1), step)):
                c.execute("INSERT INTO kg.passage (node_id, rev_id, ord, start_at, end_at, tsv) VALUES (%s,%s,%s,%s,%s,to_tsvector('simple', %s)) ON CONFLICT DO NOTHING",
                          (node, rev, n, a, min(a + step, len(text)), f"{title_of(kind, entity, title)} {text[a:a + step]}"))
    return pending


TEXTS = """
SELECT n.id AS node_id, n.kind, f.id AS rev_id, f.entity, f.key AS title, f.value AS text
  FROM facts f JOIN kg.node n ON n.kind='fact' AND n.ref = f.entity||'/'||f.key
UNION ALL SELECT n.id, n.kind, NULL, e.entities[1], e.task, e.summary FROM episodes e JOIN kg.node n ON n.kind='episode' AND n.ref = e.id::text
UNION ALL SELECT n.id, n.kind, NULL, NULL, d.title, d.content FROM kg.document d JOIN kg.node n ON n.id = d.node_id"""


def fill_pending(limit: int = 50) -> int:
    """Index text that was written while the embedding service was unavailable. Safe to run at any time, repeatedly."""
    with db.connect() as c:
        cid = active(c)
        rows = c.execute(f"""SELECT t.* FROM ({TEXTS}) t WHERE EXISTS (SELECT 1 FROM kg.passage p WHERE p.node_id=t.node_id
                             AND p.rev_id IS NOT DISTINCT FROM t.rev_id AND p.input_hash IS NULL) LIMIT %s""", (limit,)).fetchall()
    if not rows or not cid:
        return 0
    done = encode([(r["kind"], r["entity"], r["title"], r["text"]) for r in rows], cid)
    with db.connect() as c:
        for r in rows:
            c.execute("DELETE FROM kg.passage WHERE node_id=%s AND rev_id IS NOT DISTINCT FROM %s AND input_hash IS NULL", (r["node_id"], r["rev_id"]))
            _insert(c, cid, r["node_id"], r["rev_id"], title_of(r["kind"], r["entity"], r["title"]), r["text"], done[head(r["kind"], r["entity"], r["title"]), r["text"]])
        c.commit()
    return len(rows)


def reindex(progress=lambda *_: None, batch: int = 20) -> dict:
    """Build the index for the setup the service runs now, beside the active one. Resumable; activates nothing."""
    h = _call("/health"); cid = h["config_id"]
    with db.connect() as c:
        c.execute("INSERT INTO kg.embed_config (id, spec) VALUES (%s,%s) ON CONFLICT DO NOTHING", (cid, json.dumps(h["spec"])))
        c.commit()
        rows = c.execute(f"""SELECT t.* FROM ({TEXTS}) t WHERE NOT EXISTS (SELECT 1 FROM kg.passage p WHERE p.node_id=t.node_id
                             AND p.rev_id IS NOT DISTINCT FROM t.rev_id AND p.config_id=%s) ORDER BY length(t.text)""", (cid,)).fetchall()
    for i in range(0, len(rows), batch):
        part = rows[i:i + batch]; done = encode([(r["kind"], r["entity"], r["title"], r["text"]) for r in part], cid, save=True)
        with db.connect() as c:
            for r in part:
                _insert(c, cid, r["node_id"], r["rev_id"], title_of(r["kind"], r["entity"], r["title"]), r["text"], done[head(r["kind"], r["entity"], r["title"]), r["text"]])
            c.commit()
        progress(min(i + batch, len(rows)), len(rows))
    return {"config_id": cid, "indexed": len(rows)}


def activate(config_id: str) -> None:
    """Switch searches to an index, only if it covers every stored text. The other index stays for rollback."""
    with db.connect() as c:
        c.execute("SELECT 1 FROM kg.head FOR UPDATE")
        missing = c.execute(f"SELECT count(*) n FROM ({TEXTS}) t WHERE NOT EXISTS (SELECT 1 FROM kg.passage p WHERE p.node_id=t.node_id AND p.rev_id IS NOT DISTINCT FROM t.rev_id AND p.config_id=%s)", (config_id,)).fetchone()["n"]
        if missing:
            raise ValueError(f"index {config_id} is missing {missing} texts; run reindex again")
        c.execute("UPDATE kg.embed_config SET active=false WHERE active"); c.execute("UPDATE kg.embed_config SET active=true WHERE id=%s", (config_id,))
        c.execute("DELETE FROM kg.passage WHERE input_hash IS NULL")
        c.commit()
