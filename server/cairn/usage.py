"""Usage telemetry: what each read returned, for evaluation and later offline learning. Never what a fact says.

Best effort and one-way. Tools only hand items to a bounded queue; one background thread writes them to the `usage` schema with
short timeouts. Nothing here runs SQL on a caller's path, can delay or change a reply, or touches knowledge. A full queue drops
the item and counts the drop in memory; the worker adds the count to kg.counter 'usage_dropped' when it next writes.
"""
from __future__ import annotations

import atexit
import logging
import os
import queue
import threading
import time
import uuid

import psycopg
from psycopg.rows import dict_row

from . import db

log = logging.getLogger("cairn.usage")
SOURCES = ("agent", "human", "generated_test", "synthetic_benchmark")
CONFIG_VERSION = "compact-1"          # the retrieval behaviour of the existing tools (compact reads, no scoring)
DEFAULT_RETENTION_DAYS = 90
TIMEOUTS = {"connect_timeout": 2, "options": "-c statement_timeout=2000 -c lock_timeout=1000"}

_q: queue.Queue = queue.Queue(1000)
_dropped = 0
_lock = threading.Lock()
_worker: threading.Thread | None = None
_failures, _last_failure = 0, ""


def source() -> str | None:
    """Who produces the observations of this process: CAIRN_OBSERVATION_SOURCE (tests: generated_test; benchmark: synthetic_benchmark),
    'agent' when unset. A value that is set but not one of SOURCES gives None (unclassified, never genuine). A label for the activation
    review, not proof that an observation is genuine."""
    v = os.environ.get("CAIRN_OBSERVATION_SOURCE")
    return "agent" if v is None else v if v in SOURCES else None


def _connect():
    return psycopg.connect(db.DSN, row_factory=dict_row, autocommit=False, **TIMEOUTS)


def start() -> None:
    """Start the worker (server startup, flush). Producers never start it: Thread.start() waits for the new thread."""
    global _worker
    with _lock:
        if _worker is None or not _worker.is_alive():
            _worker = threading.Thread(target=_run, name="cairn-usage", daemon=True); _worker.start()
            atexit.register(flush, 2)  # a normal shutdown writes what is queued, for at most 2 s


def submit(kind: str, item) -> None:
    """Hand one item to the worker. Never raises, never waits, never logs: without a running worker the item is dropped and counted."""
    global _dropped
    try:
        w = _worker
        if w is None or not w.is_alive():
            raise queue.Full
        _q.put_nowait((kind, item))
    except queue.Full:
        with _lock:
            _dropped += 1
    except Exception as e:  # telemetry must never reach the caller
        failed("queue", e)


def failed(where: str, e: BaseException) -> None:
    """A producer-side failure: counted and kept in memory only; the worker logs it. Never raises, never does I/O."""
    global _failures, _last_failure
    try:
        with _lock:
            _failures += 1; _last_failure = f"{where}: {type(e).__name__}: {str(e)[:200]}"
    except Exception:
        pass


def flush(timeout: float = 10) -> bool:
    """Wait until everything queued before this call is written (tests, shutdown), at most `timeout` seconds in all.
    Its marker waits for room instead of being dropped."""
    end = time.monotonic() + timeout
    done = threading.Event()
    start()
    try:
        _q.put(("flush", done), timeout=max(0, end - time.monotonic()))
    except queue.Full:
        return False
    return done.wait(max(0, end - time.monotonic()))


def canonical_uuid(s) -> str | None:
    """The canonical text of a UUID, or None. PostgreSQL does not accept every spelling Python does (urn:uuid:...)."""
    try:
        return str(uuid.UUID(str(s)))
    except (ValueError, TypeError, AttributeError):
        return None


def _warn(*a) -> None:
    try:  # a failing log handler must not end the worker
        log.warning(*a)
    except Exception:
        pass


def _run():
    global _dropped, _failures
    while True:
        kind, item = _q.get()
        with _lock:
            f, last, _failures = _failures, _last_failure, 0
        if f:
            _warn("usage: %d item(s) not queued; last: %s", f, last)
        try:
            if kind == "flush":
                item.set(); continue
            with _lock:
                n, _dropped = _dropped, 0
            try:
                with _connect() as c:
                    (_write_read if kind == "read" else _write_link)(c, item)
                    db.count(c, "usage_dropped", n)
                    c.commit()
            except Exception:
                with _lock:
                    _dropped += n  # not published; try again with the next item
                raise
        except Exception as e:
            _warn("usage: %s not written: %s: %s", kind, type(e).__name__, str(e)[:200])
        finally:
            _q.task_done()


def _write_read(c, r: dict) -> None:
    c.execute("""INSERT INTO usage.retrieval (id, at, user_name, tool, query_id, historical, intent, scope_requested, scope_routed, scope_resolved,
                     config_version, embed_config, vectors_used, weights_version, as_of_event, budget, reply_chars, latency_ms, ok, error,
                     observation_source)
                 VALUES (%(id)s, %(at)s, %(user)s, %(tool)s,
                     CASE WHEN %(query_id)s::uuid = %(id)s::uuid THEN %(id)s::uuid
                          ELSE (SELECT q.id FROM usage.retrieval q WHERE q.id = %(query_id)s::uuid AND q.user_name = %(user)s AND q.tool = %(tool)s) END,
                     %(historical)s, %(intent)s, %(scope_requested)s, %(scope_routed)s, %(scope_resolved)s, %(config_version)s, %(embed_config)s,
                     %(vectors_used)s, %(weights_version)s, %(as_of_event)s, %(budget)s, %(reply_chars)s, %(latency_ms)s, %(ok)s, %(error)s, %(source)s)""",
              {"source": r.get("source", source()), **{k: r.get(k) for k in ("id", "at", "user", "tool", "query_id", "historical", "intent", "scope_requested", "scope_routed", "scope_resolved",
                                     "config_version", "embed_config", "vectors_used", "weights_version", "as_of_event", "budget", "reply_chars",
                                     "latency_ms", "ok", "error")}})
    facts = r.get("facts") or []
    if facts:  # the fact node is found from the revision, so a later revision of the fact cannot break the mapping
        c.execute("""INSERT INTO usage.retrieval_fact (retrieval_id, rev_id, fact_id, rank, current, mandatory)
                     SELECT %s, x.rev, n.id, x.rank, x.cur, x.must FROM unnest(%s::bigint[], %s::int[], %s::boolean[], %s::boolean[]) AS x(rev, rank, cur, must)
                     LEFT JOIN public.facts f ON f.id = x.rev LEFT JOIN kg.node n ON n.kind = 'fact' AND n.ref = f.entity || '/' || f.key
                     ON CONFLICT DO NOTHING""",
                  (r["id"], [f[0] for f in facts], [f[1] for f in facts], [f[2] for f in facts], [bool(f[3]) if len(f) > 3 else False for f in facts]))
    if omitted := r.get("omitted"):  # brief: candidates left out, (fact node, revision); internal only
        c.execute("""INSERT INTO usage.retrieval_omitted (retrieval_id, fact_id, rev_id) SELECT %s, x.f, x.r FROM unnest(%s::bigint[], %s::bigint[]) AS x(f, r)
                     ON CONFLICT DO NOTHING""", (r["id"], [o[0] for o in omitted], [o[1] for o in omitted]))
    if r.get("after") and facts and r.get("ok"):
        # fetched_after only when every condition holds: the caller named the earlier read; it exists, is this user's and earlier; it left
        # the fact out; this read returned that fact (any revision: both are kept). Never 'needed', never inferred from time or similarity.
        c.execute("""INSERT INTO usage.retrieval_feedback (retrieval_id, rev_id, fact_id, kind, user_name, via, later_rev_id, observation_source)
                     SELECT o.retrieval_id, o.rev_id, o.fact_id, 'fetched_after', %(user)s, 'tool', min(x.rev), %(source)s
                     FROM usage.retrieval_omitted o JOIN usage.retrieval e ON e.id = o.retrieval_id
                     JOIN (SELECT r.rev, n.id AS fact_id FROM unnest(%(revs)s::bigint[]) AS r(rev) JOIN public.facts f ON f.id = r.rev
                           JOIN kg.node n ON n.kind = 'fact' AND n.ref = f.entity || '/' || f.key) x ON x.fact_id = o.fact_id
                     WHERE o.retrieval_id = %(after)s::uuid AND e.user_name = %(user)s AND e.id <> %(id)s::uuid AND e.at < %(at)s
                     GROUP BY o.retrieval_id, o.rev_id, o.fact_id
                     ON CONFLICT DO NOTHING""",
                  {"user": r["user"], "source": r.get("source", source()), "revs": [f[0] for f in facts], "after": r["after"],
                   "id": r["id"], "at": r["at"]})


def _write_link(c, link: dict) -> None:
    """Only reads that exist and were made by the committing user are linked. A cited fact becomes 'needed' feedback (via 'tool': what the
    agent reported, not a verified judgement) for each of those reads that returned it, at the revision it returned. A cited fact that
    none of them returned is ignored; an uncited one gets nothing."""
    c.execute("""INSERT INTO usage.retrieval_task (retrieval_id, event_id) SELECT id, %s FROM usage.retrieval WHERE id = ANY(%s::uuid[]) AND user_name = %s
                 ON CONFLICT DO NOTHING""", (link["event_id"], link["ids"], link["user"]))
    if link.get("cited"):
        c.execute("""INSERT INTO usage.retrieval_feedback (retrieval_id, rev_id, fact_id, kind, user_name, via, event_id, observation_source)
                     SELECT rf.retrieval_id, rf.rev_id, rf.fact_id, 'needed', %(user)s, 'tool', %(event)s, %(source)s
                     FROM usage.retrieval_fact rf JOIN usage.retrieval r ON r.id = rf.retrieval_id JOIN kg.node n ON n.id = rf.fact_id
                     WHERE r.id = ANY(%(ids)s::uuid[]) AND r.user_name = %(user)s AND n.kind = 'fact' AND n.ref = ANY(%(cited)s)
                     ON CONFLICT DO NOTHING""", {"user": link["user"], "event": link["event_id"], "ids": link["ids"], "cited": link["cited"],
                                                 "source": link.get("source", source())})


def retention_days() -> int:
    v = os.environ.get("CAIRN_USAGE_RETENTION_DAYS", "")
    try:
        if int(v) > 0:
            return int(v)
    except ValueError:
        pass
    if v:
        log.warning("usage: CAIRN_USAGE_RETENTION_DAYS=%r is not a positive integer; using %d", v, DEFAULT_RETENTION_DAYS)
    return DEFAULT_RETENTION_DAYS


def expire(days: int, batch: int = 1000, batches: int = 20) -> int:
    """Delete reads older than `days`, oldest first, with their fact rows, task links and feedback. Bounded per call; a backlog
    drains over several calls. Touches nothing outside the usage schema."""
    gone = 0
    for _ in range(batches):
        with _connect() as c:
            n = c.execute("""DELETE FROM usage.retrieval WHERE id IN (SELECT id FROM usage.retrieval WHERE at < now() - make_interval(days => %s)
                             ORDER BY at, id LIMIT %s)""", (days, batch)).rowcount
            c.commit()
        gone += n
        if n < batch:
            break
    return gone
