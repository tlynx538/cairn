"""Cairn reads: deterministic filters, bounded graph context, history, and hybrid search.

Current state comes from kg.fact directly. Only functions that say so read history.
"""
from __future__ import annotations

import base64
import datetime as dt
import json
import os
import re

from . import db, graph, vectors
from .graph import TRACKED, Invalid, _time, norm_ref

EXTRA = "f.type, f.truth, f.state, f.waiting_on, f.owner, f.topic, f.due_on, f.valid_from, f.valid_to, f.occurred_at, f.verified_at, f.verified_by, f.event_id AS version"


def source_ref(ref: str) -> str:
    """'ticket:ABC-12' names its kind; a bare message-id is an email."""
    kind, sep, rest = ref.strip().partition(":")
    return norm_ref(kind, rest) if sep and rest and re.fullmatch(r"[a-z_]+", kind) else norm_ref("email", ref)


def head() -> dict:
    with db.connect() as c:
        return c.execute("SELECT e.* FROM kg.head h JOIN kg.event e ON e.id=h.event_id").fetchone() or {}


def get_state(entity: str, strict: bool = False) -> list[dict]:
    """Current facts of one entity. strict: an entity Cairn does not know raises Invalid, so it never looks like one with no facts
    (existence and facts are read in one snapshot). Not strict: [] for both (internal callers that create entities)."""
    with graph.read_tx() as c:  # settled at its own moment
        if strict and not c.execute("SELECT 1 FROM kg.node WHERE kind='entity' AND ref=%s", (entity,)).fetchone():
            raise Invalid(f"unknown entity {entity!r}; list_entities shows the known ones")
        return c.execute(f"""SELECT r.id, f.key, r.value, r.data, r.recorded_at, r.recorded_by, r.sources, r.supersedes_id, {EXTRA}
                             FROM kg.node n JOIN kg.current f ON f.entity_id=n.id JOIN facts r ON r.id=f.rev_id
                             WHERE n.kind='entity' AND n.ref=%s ORDER BY f.key""", (entity,)).fetchall()


# ---------- lean view ----------
# What an agent needs to act on a fact. Left out: empty fields, normal values, sources and bookkeeping (id, recorded_by, ...).
LEAN = ("kind", "ref", "entity", "key", "value", "data", "type", "state", "waiting_on", "owner", "topic", "due_on", "valid_from", "valid_to", "version")
FINISHED = ("done", "cancelled")


def _day(t) -> str:
    return str(t)[:10]


def lean(row: dict) -> dict:
    """One fact without overhead. Its text, data and limits (truth, validity) are never shortened or dropped."""
    out = {k: row[k] for k in LEAN if row.get(k) is not None and row[k] != {}}
    if row.get("truth") not in (None, "recorded"):
        out["truth"] = row["truth"]
    if when := row.get("occurred_at") or row.get("recorded_at"):
        out["as_of"] = _day(when)
    if row.get("verified_at"):
        out["verified"] = _day(row["verified_at"])
    return out


def unfinished(rows: list[dict]) -> list[dict]:
    return [r for r in rows if r["state"] not in FINISHED]


def lean_state(entity: str, rows: list[dict] | None = None) -> dict:
    """What holds and what is open for one entity. Finished work is counted, not listed. rows: get_state(entity), if already read."""
    rows = get_state(entity) if rows is None else rows
    keep = unfinished(rows)
    out = {"entity": entity, "facts": [{k: v for k, v in lean(r).items() if k != "entity"} for r in keep]}
    if len(rows) > len(keep):
        out["finished_left_out"] = len(rows) - len(keep)
    return out


def lean_page(page: dict) -> dict:
    """A find_facts answer with lean rows. Same facts, order, total and paging fields."""
    out = {k: v for k, v in page.items() if v is not None}
    out["results"] = [lean(r) if "key" in r else r for r in page["results"]]  # entities_only rows are short already
    return out


def lean_search(rows: list[dict]) -> list[dict]:
    """Search results without sources and score; their order is the ranking."""
    out = []
    for r in rows:
        x = {k: r[k] for k in ("kind", "ref_id", "entity", "title", "snippet", "matched") if r.get(k) is not None}
        x["date"] = _day(r["created_at"])
        if not r["is_current"]:
            x["is_current"] = False
        if r.get("truth") not in (None, "recorded"):
            x["truth"] = r["truth"]
        out.append(x)
    return out


FILTERS = {  # argument -> SQL; every value is bound, never interpolated
    "entity": "f.entity = %(entity)s", "entity_prefix": "starts_with(f.entity, %(entity_prefix)s)", "key": "f.key = %(key)s",
    "type": "f.type = %(type)s", "state": "f.state = %(state)s", "waiting_on": "f.waiting_on = %(waiting_on)s", "owner": "f.owner = %(owner)s",
    "topic": "f.topic = %(topic)s", "truth": "f.truth = %(truth)s", "due_before": "f.due_on < %(due_before)s::date",
    "unverified_since": "(f.verified_at IS NULL OR f.verified_at < %(unverified_since)s)", "valid_at": "coalesce(f.valid_from, '-infinity') <= %(valid_at)s AND coalesce(f.valid_to, 'infinity') > %(valid_at)s",
    "source": "EXISTS (SELECT 1 FROM kg.support s JOIN kg.node e ON e.id=s.evidence_id WHERE s.rev_id=f.rev_id AND e.ref = ANY(%(source)s))",
    "related_by": "EXISTS (SELECT 1 FROM kg.edge x WHERE x.closed_by IS NULL AND coalesce(x.valid_from, '-infinity') <= now() AND coalesce(x.valid_to, 'infinity') > now() AND x.rel=%(related_by)s AND f.node_id IN (x.src, x.dst))",
}


CURRENT = "(f.invalid IS NULL AND (f.valid_from IS NULL OR f.valid_from <= now()) AND (f.valid_to IS NULL OR f.valid_to > now()))"


def find_facts(filters: dict, limit: int = 100, cursor: str | None = None, entities_only: bool = False, info: dict | None = None,
               group: str | None = None) -> dict:
    """Every current fact that meets all conditions, in a fixed order. complete=false means: follow next_cursor.
    Usage telemetry only (never changes the answer): group is carried in the next cursor to tie pages together; info receives the
    incoming cursor's group and, per returned fact, whether it is current now (read in the same transaction)."""
    filters = {k: v for k, v in filters.items() if v is not None}
    if bad := set(filters) - set(FILTERS):
        raise Invalid(f"unknown filters {sorted(bad)}")
    p = {k: v.strip().lower() if k in ("waiting_on", "owner", "topic") else v for k, v in filters.items()}
    for k in ("unverified_since", "valid_at"):
        if k in p:
            p[k] = _time(p[k], k)
    if "source" in p:  # 'email:<id>' or a bare message-id / reference
        k, _, r = p["source"].partition(":")
        p["source"] = [norm_ref(k, r), norm_ref("email", p["source"]), p["source"]]
    w = " AND ".join(["true"] + [FILTERS[k] for k in filters])
    # valid_at asks about another day, so facts that have ended or not started yet count too
    src = "(SELECT f.*, e.ref AS entity FROM kg.fact f JOIN kg.node e ON e.id=f.entity_id WHERE f.invalid IS NULL OR f.invalid='expired')" if "valid_at" in p else "kg.current"
    after, seen, grp = None, None, None
    if cursor:
        try:
            q, after, seen, *rest = json.loads(base64.urlsafe_b64decode(cursor))  # rest: the group, in cursors issued since usage logging
        except Exception as e:
            raise Invalid("bad cursor") from e
        grp = rest[0] if rest and isinstance(rest[0], str) else None
        if q != json.dumps([filters, entities_only], sort_keys=True, default=str):
            raise Invalid("the cursor belongs to a different query")
    p["lim"] = limit + 1
    with graph.read_tx() as c:  # settled at its own moment
        ver = c.execute("SELECT event_id FROM kg.head").fetchone()["event_id"]
        if entities_only:
            base = f"SELECT f.entity, count(*) AS facts FROM {src} f WHERE {w} GROUP BY f.entity"
            p["a"] = after and after[0]
            rows = c.execute(f'SELECT * FROM ({base}) q WHERE %(a)s::text IS NULL OR entity COLLATE "C" > %(a)s ORDER BY entity COLLATE "C" LIMIT %(lim)s', p).fetchall()
            total = c.execute(f"SELECT count(*) n FROM ({base}) q", p).fetchone()["n"]
        else:
            p["a"], p["b"] = after or (None, None)
            rows = c.execute(f"""SELECT f.entity, f.key, r.id, r.value, r.data, r.recorded_at, r.recorded_by, {EXTRA}, {CURRENT} AS _current FROM {src} f JOIN facts r ON r.id=f.rev_id
                                 WHERE {w} AND (%(a)s::text IS NULL OR (f.entity COLLATE "C", f.key COLLATE "C") > (%(a)s, %(b)s))
                                 ORDER BY f.entity COLLATE "C", f.key COLLATE "C" LIMIT %(lim)s""", p).fetchall()
            total = c.execute(f"SELECT count(*) n FROM {src} f WHERE {w}", p).fetchone()["n"]
        scope = {"entity": filters.get("entity"), "entity_prefix": filters.get("entity_prefix", "")}
        notes = c.execute("""SELECT count(DISTINCT f.entity) n FROM kg.current f WHERE f.type='note' AND (%(entity)s::text IS NULL OR f.entity=%(entity)s)
                             AND starts_with(f.entity, %(entity_prefix)s)""", scope).fetchone()["n"]
    more = len(rows) > limit; rows = rows[:limit]
    current = [r.pop("_current") for r in rows if "_current" in r]
    if info is not None:
        info.update(group=grp, current=current)
    nxt = None
    if more:
        last = [rows[-1]["entity"]] + ([] if entities_only else [rows[-1]["key"]])
        g = grp if cursor else group  # a chain started before usage logging stays without a group
        nxt = base64.urlsafe_b64encode(json.dumps([json.dumps([filters, entities_only], sort_keys=True, default=str), last, seen or ver] + ([g] if g else [])).encode()).decode()
    out = {"results": rows, "total": total, "complete": not more and not cursor, "next_cursor": nxt, "as_of_event": ver,
           "entities_with_unstructured_notes": notes}
    if cursor:
        out["last_page"] = not more
        out["changed_since_first_page"] = seen != ver
        if seen != ver:  # pages from different moments do not add up to a complete list
            out.update(next_cursor=None, last_page=False, restart="Cairn changed between pages. Discard every page and call again without cursor.")
    return out


def _resolve(c, ref):
    kind, _, rest = ref.partition(":")
    if kind not in ("entity", "fact", "evidence", "document", "episode", "event"):
        kind, rest = ("fact" if "/" in ref else "entity"), ref
    if kind == "evidence":
        k, _, r = rest.partition(":"); rest = norm_ref(k, r)
    r = c.execute("SELECT id, kind, ref FROM kg.node WHERE kind=%s AND ref=%s", (kind, rest)).fetchone()
    if not r:
        raise Invalid(f"unknown node {ref!r}")
    return r


# Bounded recursive walk in both directions. UNION removes repeats, depth is capped, and a node with more than
# hub_limit links (for example one document that supports hundreds of facts) is shown but not walked through.
WALK = """
WITH RECURSIVE ok AS MATERIALIZED (SELECT src, rel, dst, current, note FROM kg.link WHERE (%(h)s OR current) AND (%(r)s::text[] IS NULL OR rel = ANY(%(r)s))),
both_ways AS MATERIALIZED (SELECT src AS a, dst AS b FROM ok UNION SELECT dst, src FROM ok),
hub AS MATERIALIZED (SELECT a FROM both_ways WHERE a <> %(s)s GROUP BY a HAVING count(*) > %(hub)s),
w(id, d) AS (SELECT %(s)s::bigint, 0 UNION SELECT l.b, w.d + 1 FROM w JOIN both_ways l ON l.a = w.id
             WHERE w.d < %(depth)s AND NOT EXISTS (SELECT 1 FROM hub WHERE hub.a = w.id))
SELECT w.id, min(w.d) AS d, EXISTS (SELECT 1 FROM hub WHERE hub.a = w.id) AND min(w.d) < %(depth)s AS hub
FROM w GROUP BY w.id ORDER BY d, (SELECT kind = 'evidence' FROM kg.node WHERE id = w.id), w.id"""


def context(ref: str, depth: int = 1, relations: list[str] | None = None, include_history: bool = False, max_nodes: int = 60,
            max_chars: int = 12000, hub_limit: int = 40, info: dict | None = None) -> dict:
    """The neighbourhood of one node, nearest first, inside a node and a text budget. Says what it left out.
    info (usage telemetry only): receives, per returned fact revision, whether it is current now, read in the same transaction."""
    with graph.read_tx() as c:  # settled at its own moment
        ver = c.execute("SELECT event_id FROM kg.head").fetchone()["event_id"]
        start = _resolve(c, ref)
        p = {"s": start["id"], "h": include_history, "r": relations, "hub": hub_limit, "depth": max(0, min(depth, 5))}
        reached = c.execute(WALK, p).fetchall()
        omitted, reached = reached[max_nodes:], reached[:max_nodes]
        dist, hubs = {r["id"]: r["d"] for r in reached}, [r["id"] for r in reached if r["hub"]]
        links = {(r["src"], r["rel"], r["dst"]): r for r in c.execute("""SELECT src, rel, dst, bool_or(current) AS current, max(note) AS note FROM kg.link
            WHERE src = ANY(%(n)s) AND dst = ANY(%(n)s) AND (%(h)s OR current) AND (%(r)s::text[] IS NULL OR rel = ANY(%(r)s)) GROUP BY 1,2,3 ORDER BY 2,1,3""", {**p, "n": list(dist)})}
        nodes = {r["id"]: r for r in c.execute(f"""SELECT n.id, n.kind, n.ref, r.id AS rev_id, r.value, {EXTRA}, f.invalid, d.title AS doc_title, e.task, e.summary,
            CASE WHEN f.node_id IS NOT NULL THEN {CURRENT} END AS _current
            FROM kg.node n LEFT JOIN kg.fact f ON f.node_id=n.id LEFT JOIN facts r ON r.id=f.rev_id LEFT JOIN kg.document d ON d.node_id=n.id
            LEFT JOIN episodes e ON n.kind='episode' AND e.id::text=n.ref WHERE n.id = ANY(%s)""", (list(dist),))}
    if info is not None:
        info["current"] = {r["rev_id"]: r["_current"] for r in nodes.values() if r["rev_id"] is not None}
    out, used, cut = [], 0, 0
    for i in sorted(dist, key=lambda i: (dist[i], nodes[i]["kind"], nodes[i]["ref"])):
        n = {k: v for k, v in nodes[i].items() if v is not None and k not in ("id", "_current")}
        n["distance"] = dist[i]
        for k in ("value", "summary"):
            if k in n:
                room = max(0, max_chars - used)
                if len(n[k]) > room:
                    n[k] = n[k][:room]; n["text_cut"] = True; cut += 1
                used += len(n[k])
        out.append(n)
    name = lambda i: f"{nodes[i]['kind']}:{nodes[i]['ref']}"
    return {"start": name(start["id"]), "nodes": out, "relationships": [{"src": name(a), "rel": r, "dst": name(b), **({} if v["current"] else {"current": False}),
            **({"note": v["note"]} if v["note"] else {})} for (a, r, b), v in links.items()],
            "complete": not omitted and not hubs and not cut, "omitted_nodes": len(omitted), "hubs_not_expanded": [name(h) for h in hubs], "texts_cut": cut,
            "as_of_event": ver}


def events(since_event: int | None = None, since: str | None = None, task: str | None = None, fact: str | None = None, limit: int = 20,
           c=None) -> dict:
    """Change sets. Newest first by default; oldest first after a cursor (since_event or since). c: read in the caller's transaction."""
    if c is None:
        with db.connect() as c:
            return events(since_event, since, task, fact, limit, c)
    fwd = since_event is not None or since is not None
    node = _resolve(c, fact)["id"] if fact else None
    ev = c.execute(f"""SELECT id, prev_id, type, task, occurred_at, recorded_at, recorded_by FROM kg.event e
        WHERE (%(s)s::bigint IS NULL OR id > %(s)s) AND (%(t)s::timestamptz IS NULL OR recorded_at > %(t)s) AND (%(k)s::text IS NULL OR task = %(k)s)
        AND (%(n)s::bigint IS NULL OR EXISTS (SELECT 1 FROM kg.change x WHERE x.event_id=e.id AND x.node_id=%(n)s)) ORDER BY id {'ASC' if fwd else 'DESC'} LIMIT %(l)s""",
                   {"s": since_event, "t": _time(since, "since"), "k": task, "n": node, "l": limit + 1}).fetchall()
    more = len(ev) > limit; ev = ev[:limit]
    ch = c.execute("""SELECT x.event_id, x.op, n.kind || ':' || n.ref AS node, x.delta, x.reason, a.kind||':'||a.ref AS src, g.rel, b.kind||':'||b.ref AS dst
        FROM kg.change x LEFT JOIN kg.node n ON n.id=x.node_id LEFT JOIN kg.edge g ON g.id=x.edge_id LEFT JOIN kg.node a ON a.id=g.src LEFT JOIN kg.node b ON b.id=g.dst
        WHERE x.event_id = ANY(%s) ORDER BY x.event_id, x.ord""", ([e["id"] for e in ev],)).fetchall()
    for e in ev:
        e["changes"] = [{k: v for k, v in x.items() if v not in (None, {}) and k != "event_id"} for x in ch if x["event_id"] == e["id"]]
    return {"events": ev, "complete": not more, "cursor": ev[-1]["id"] if fwd and ev else None}


def task_outcome(task: str) -> dict:
    """What a task changed, with the text before and after, and whether each result is still current."""
    with graph.read_tx() as c:  # the task's events and still_current at one settled moment
        out = events(task=task, limit=200, c=c)
        ids = {v for e in out["events"] for x in e["changes"] for v in (x.get("delta", {}).get("rev_id") or []) if v}
        text = {r["id"]: r for r in c.execute("SELECT r.id, r.value, r.sources, f.rev_id IS NOT NULL AS still_current FROM facts r LEFT JOIN kg.current f ON f.rev_id=r.id WHERE r.id = ANY(%s)", (list(ids),))}
        eps = c.execute("SELECT id, task, summary, recorded_at, refs FROM episodes WHERE id::text = ANY(%s)",
                        ([x["node"].split(":", 1)[1] for e in out["events"] for x in e["changes"] if x["op"] == "episode"],)).fetchall()
    for e in out["events"]:
        for x in e["changes"]:
            if rev := x.get("delta", {}).get("rev_id"):
                x["before"] = rev[0] and text[rev[0]]["value"]; x["after"] = text[rev[1]]["value"]
                x["sources"] = text[rev[1]]["sources"]; x["still_current"] = text[rev[1]]["still_current"]
    out["events"].reverse()
    return {"task": task, "found": bool(out["events"]), "episodes": eps, **out}


def state_at(at_event: int | None = None, at: str | None = None, entity: str | None = None, with_text: bool = True) -> list[dict]:
    """The state an agent would have been given after an event or at a time. Replays history; never needed for current state."""
    t = _time(at, "at")
    with (graph.read_tx() if at_event is None and t is None else db.connect()) as c:  # "now": one settled moment, its head and its time
        if at_event is None and t is None:
            r = c.execute("SELECT h.event_id, now() AS t FROM kg.head h").fetchone(); at_event, t = r["event_id"] or 0, r["t"]
        elif at_event is None:
            at_event = c.execute("SELECT max(id) m FROM kg.event WHERE recorded_at <= %s", (t,)).fetchone()["m"] or 0
        elif t is None:
            t = dt.datetime.now(dt.timezone.utc)
            r = c.execute("SELECT recorded_at FROM kg.event WHERE id=%s", (at_event,)).fetchone(); t = r["recorded_at"] if r else t
        rows = c.execute("""SELECT x.node_id, n.ref, x.delta, x.event_id FROM kg.change x JOIN kg.node n ON n.id=x.node_id AND n.kind='fact'
                            WHERE x.event_id <= %s AND (%s::text IS NULL OR starts_with(n.ref, %s || '/')) ORDER BY x.event_id, x.ord""", (at_event, entity, entity)).fetchall()
        st = {}
        for r in rows:
            s = st.setdefault(r["ref"], {"ref": r["ref"], **dict.fromkeys(TRACKED), "truth": "recorded"})
            s.update({k: v[1] for k, v in r["delta"].items()}); s["version"] = r["event_id"]
        cur = [s for s in st.values() if s["invalid"] is None and (s["valid_from"] is None or _time(s["valid_from"], "valid_from") <= t) and (s["valid_to"] is None or _time(s["valid_to"], "valid_to") > t)]
        if with_text:
            text = {r["id"]: r["value"] for r in c.execute("SELECT id, value FROM facts WHERE id = ANY(%s)", ([s["rev_id"] for s in cur],))}
            for s in cur:
                s["value"] = text[s["rev_id"]]
    return sorted(cur, key=lambda s: s["ref"])


def check_sources(refs: list[str]) -> dict:
    """Which sources Cairn has already seen in any revision or event. Used to find unprocessed ones and avoid duplicates."""
    want = {i: source_ref(i) for i in refs}
    with db.connect() as c:
        have = {r["ref"] for r in c.execute("SELECT ref FROM kg.node WHERE kind='evidence' AND ref = ANY(%s)", (list(want.values()),))}
    return {"known": [i for i, r in want.items() if r in have], "unknown": [i for i, r in want.items() if r not in have]}


def sync_cursor(source: str, user: str, cursor: dict | None = None) -> dict:
    with db.connect() as c:
        if cursor is not None:
            c.execute("INSERT INTO kg.sync_cursor VALUES (%s,%s,%s) ON CONFLICT (source, user_name) DO UPDATE SET cursor=EXCLUDED.cursor, updated_at=now()", (source, user, json.dumps(cursor)))
            c.commit()
        r = c.execute("SELECT cursor, updated_at FROM kg.sync_cursor WHERE source=%s AND user_name=%s", (source, user)).fetchone()
    return {"source": source, **(r or {"cursor": None, "updated_at": None})}


def check_consistency() -> dict:
    """Replaying the event history must give exactly the stored current state. Any number above zero is a defect."""
    from .graph import _plain
    with db.connect() as c:
        c.execute("SET TRANSACTION ISOLATION LEVEL REPEATABLE READ")  # every count below describes one moment
        cur = {r["ref"]: {k: _plain(r[k]) for k in TRACKED} for r in c.execute("SELECT n.ref, f.* FROM kg.fact f JOIN kg.node n ON n.id=f.node_id")}
        rep = {}
        for r in c.execute("SELECT n.ref, x.delta FROM kg.change x JOIN kg.node n ON n.id=x.node_id AND n.kind='fact' ORDER BY x.event_id, x.ord"):
            rep.setdefault(r["ref"], {**dict.fromkeys(TRACKED), "truth": "recorded"}).update({k: v[1] for k, v in r["delta"].items()})
        q = lambda s: c.execute(s).fetchone()["n"]
        norm = lambda s: {k: (_time(v, k).timestamp() if k.endswith(("_at", "_from", "_to")) and v else v) for k, v in s.items()}
        return {"state_differs_from_history": sum(norm(cur.get(k, {})) != norm(rep.get(k, {})) for k in cur.keys() | rep.keys()),
                "head_not_last_event": q("SELECT count(*) n FROM kg.head WHERE event_id IS DISTINCT FROM (SELECT max(id) FROM kg.event)"),
                "gaps_in_history": q("SELECT coalesce(max(id),0)-count(*) n FROM kg.event"),
                "revision_is_not_chain_head": q("SELECT count(*) n FROM kg.fact f WHERE EXISTS (SELECT 1 FROM facts g WHERE g.supersedes_id=f.rev_id)"),
                "revisions_outside_graph": q("SELECT count(*) n FROM facts r WHERE NOT EXISTS (SELECT 1 FROM kg.node n WHERE n.kind='fact' AND n.ref=r.entity||'/'||r.key)"),
                "texts_waiting_for_index": q("SELECT count(*) n FROM kg.passage WHERE input_hash IS NULL")}


# ---------- hybrid search ----------
CODE = re.compile(r"(?<![\w@.-])(?=[\w./-]*\d)(?=[\w./-]*[A-Za-z])[A-Za-z0-9](?:[\w./-]*[A-Za-z0-9])?(?![\w@])")
MSGID = re.compile(r"<?([^\s<>@,;]+@[^\s<>,;]+[^\s<>,;.?!])>?")


def codes(query: str) -> list[str]:
    """Codes and ids: tokens mixing letters and digits, such as ABC-1234, X12-345.B or 7788AB/12."""
    return list(dict.fromkeys(m for m in CODE.findall(query) if len(m) >= 4 and not re.fullmatch(r"\d+(?:st|nd|rd|th|px|mm|cm|kg|usd|pcs|hq)|\d{4}-\d\d-\d\d.*", m, re.I)))[:8]


def named_entity(c, query: str) -> str | None:
    """The single entity named in the query (whole name, or a distinctive first word). None if unsure."""
    q = f" {' '.join(re.sub(r'[^a-z0-9]+', ' ', query.lower()).split())} "
    refs = [r["ref"] for r in c.execute("SELECT DISTINCT entity AS ref FROM kg.current")]
    refs = [r for r in refs if (r.split(":", 1)[0] in ROUTED if ROUTED else not r.startswith("topic:"))]
    names = {r: " ".join(re.sub(r"[^a-z0-9]+", " ", r.split(":", 1)[1]).split()) for r in refs}
    full = [r for r, n in names.items() if f" {n} " in q]
    full = [r for r in full if not any(r != o and f" {names[r]} " in f" {names[o]} " for o in full)]  # longest name wins
    if full:
        return full[0] if len(full) == 1 else None
    first = {}
    for r, n in names.items():
        first.setdefault(n.split()[0], []).append(r)
    hit = [v[0] for w, v in first.items() if len(w) > 3 and len(v) == 1 and f" {w} " in q and w not in COMMON]
    return hit[0] if len(hit) == 1 else None


# Naming one of these in a question means "this one". Default: every type but topic, because a topic called "home" should not
# capture every question about home.
ROUTED = [t.strip() for t in os.environ.get("CAIRN_ROUTED_TYPES", "").split(",") if t.strip()]
COMMON = set("home house global best good first classic modern design light natural royal golden green blue red black white international group company world one star sun data open team main project work new test".split())

SEARCH = """
WITH item AS MATERIALIZED (
  SELECT p.id, p.node_id, p.rev_id, p.ord, p.start_at, p.end_at, p.config_id, p.input_hash, p.tsv, n.kind AS nkind, n.ref,
         coalesce(d.kind, n.kind) AS kind, coalesce(r.entity, d.entity, e.entities[1]) AS entity, coalesce(e.entities, ARRAY[coalesce(r.entity, d.entity)]) AS entities,
         CASE n.kind WHEN 'fact' THEN r.entity||' / '||r.key WHEN 'episode' THEN e.task ELSE d.title END AS title,
         coalesce(r.recorded_at, d.created_at, e.recorded_at) AS created_at,
         n.kind <> 'fact' OR (f.rev_id = p.rev_id AND f.invalid IS NULL AND (f.valid_from IS NULL OR f.valid_from <= now()) AND (f.valid_to IS NULL OR f.valid_to > now())) AS is_current, f.truth
  FROM kg.passage p JOIN kg.node n ON n.id=p.node_id LEFT JOIN facts r ON r.id=p.rev_id LEFT JOIN kg.fact f ON f.node_id=p.node_id
  LEFT JOIN kg.document d ON d.node_id=p.node_id LEFT JOIN episodes e ON n.kind='episode' AND e.id::text=n.ref
  WHERE p.config_id IS NOT DISTINCT FROM %(cid)s OR p.config_id IS NULL),
sel AS MATERIALIZED (SELECT * FROM item WHERE (%(hist)s OR (is_current AND (%(kind)s::text IS NOT NULL OR kind <> 'archive')))
  AND (%(entity)s::text IS NULL OR %(entity)s = ANY(entities) OR (right(%(entity)s, 1) = ':' AND EXISTS (SELECT 1 FROM unnest(entities) u WHERE starts_with(u, %(entity)s)))) AND (%(kind)s::text IS NULL OR kind = %(kind)s) AND (%(since)s::timestamptz IS NULL OR created_at >= %(since)s)),
-- each arm ranks owners (a fact revision, document or episode) by their best passage, so a long document gets one place, not fifty
v AS (SELECT DISTINCT ON (node_id, rev_id) id, x.v <=> %(q)s::vector AS s FROM sel JOIN kg.vector x USING (config_id, input_hash) WHERE %(q)s::text IS NOT NULL ORDER BY node_id, rev_id, 2, id),
t AS (SELECT DISTINCT ON (node_id, rev_id) id, ts_rank(tsv, to_tsquery('simple', %(tsq)s), %(norm)s) AS s FROM sel WHERE tsv @@ to_tsquery('simple', %(tsq)s) ORDER BY node_id, rev_id, 2 DESC, id),
x AS (SELECT DISTINCT ON (s.node_id, s.rev_id) s.id, (SELECT count(*) FROM unnest(%(codes)s::text[]) c WHERE txt.t ~* c) AS s FROM sel s
      LEFT JOIN facts r ON r.id=s.rev_id LEFT JOIN kg.document d ON d.node_id=s.node_id LEFT JOIN episodes e ON s.nkind='episode' AND e.id::text=s.ref,
      LATERAL (SELECT s.title||' '||substr(coalesce(r.value, d.content, e.summary), s.start_at+1, s.end_at-s.start_at) AS t) txt
      WHERE cardinality(%(codes)s::text[]) > 0 AND txt.t ~* ANY(%(codes)s) ORDER BY s.node_id, s.rev_id, 2 DESC, s.id),
m AS (SELECT DISTINCT ON (s.node_id, s.rev_id) s.id FROM sel s JOIN kg.support u ON u.rev_id=s.rev_id JOIN kg.node n ON n.id=u.evidence_id
      WHERE n.ref = ANY(%(msg)s) ORDER BY s.node_id, s.rev_id, s.id),
arms AS (
  SELECT id, 'meaning' AS arm, %(wv)s/(%(k)s + row_number() OVER (ORDER BY s, id)) AS score, row_number() OVER (ORDER BY s, id) AS n FROM v
  UNION ALL SELECT id, 'words', %(wt)s/(%(k)s + row_number() OVER (ORDER BY s DESC, id)), row_number() OVER (ORDER BY s DESC, id) FROM t
  UNION ALL SELECT x.id, 'code', 2.0/(%(k)s + rank() OVER (ORDER BY x.s DESC, i.is_current DESC)), row_number() OVER (ORDER BY x.s DESC, i.created_at DESC, x.id) FROM x JOIN item i USING (id)
  UNION ALL SELECT id, 'message', 4.0/(%(k)s + 1), 1 FROM m),
own AS (SELECT i.node_id, i.rev_id, sum(a.score) AS score, array_agg(DISTINCT a.arm ORDER BY a.arm) AS matched,
        (array_agg(a.id ORDER BY a.score DESC, a.id))[1] AS id FROM arms a JOIN item i ON i.id=a.id WHERE a.n <= %(cand)s GROUP BY 1,2)
SELECT i.kind, CASE i.nkind WHEN 'fact' THEN i.rev_id::text WHEN 'episode' THEN i.ref ELSE i.ref||'#'||i.ord END AS ref_id, i.entity, i.title,
       left(substr(coalesce(r.value, d.content, e.summary), i.start_at+1, i.end_at-i.start_at), %(snip)s) AS snippet,
       CASE i.nkind WHEN 'fact' THEN jsonb_build_object('sources', r.sources, 'recorded_by', r.recorded_by) WHEN 'episode' THEN jsonb_build_object('refs', e.refs, 'entities', e.entities, 'recorded_by', e.recorded_by)
         ELSE jsonb_build_object('doc', i.ref, 'chunk', i.ord, 'sources', d.sources, 'recorded_by', d.recorded_by) END AS source,
       i.is_current, i.created_at, round(o.score::numeric, 5) AS score, o.matched, i.truth
FROM own o JOIN item i ON i.id=o.id LEFT JOIN facts r ON r.id=i.rev_id LEFT JOIN kg.document d ON d.node_id=i.node_id LEFT JOIN episodes e ON i.nkind='episode' AND e.id::text=i.ref
ORDER BY o.score DESC, i.created_at DESC, i.id LIMIT %(lim)s"""

TUNE = {"k": 60, "wv": 1.0, "wt": 1.0, "cand": 50, "norm": 0, "own_wt": 0.5}  # rank fusion: tune on your own questions


def search(query: str, entity: str | None = None, kind: str | None = None, since: str | None = None, include_history: bool = False,
           limit: int = 10, snippet_chars: int = 600, route: bool = True, info: dict | None = None) -> list[dict]:
    """Meaning + words + exact codes + message-ids. An entity named in the query is searched first.
    'matched' lists which parts found each result; without 'meaning' anywhere, the embedding service was unavailable.
    info (usage telemetry only, never changes the answer): receives the embedding setup used, whether the meaning arm ran, the
    effective history flag and the routed entity."""
    info = {} if info is None else info
    with graph.read_tx() as c:
        try:
            cid, qv = vectors.query_vector(query, c)
        except (vectors.Unavailable, ValueError) as e:
            vectors.log.warning("search without vectors: %s", e)
            cid, qv = vectors.active(c), None
            try:  # its own short transaction: the read stays read-only, so concurrent fallbacks cannot conflict on the counter
                with db.connect() as w:
                    db.count(w, "search_without_vectors")
            except Exception as x:
                vectors.log.warning("counter not updated: %s", x)
        ids = [norm_ref("email", m) for m in MSGID.findall(query)]
        ids = [r["ref"] for r in c.execute("SELECT ref FROM kg.node WHERE kind='evidence' AND ref = ANY(%s)", (ids,))] if ids else []
        text = MSGID.sub(" ", query) if ids else query
        info.update(embed_config=cid, vectors_used=qv is not None, historical=include_history or bool(ids), routed=None)  # known even if the search fails
        p = {**TUNE, "cid": cid, "q": qv and db._vec(qv), "tsq": db.or_tsquery(text), "msg": ids, "hist": include_history or bool(ids), "entity": entity, "kind": kind,
             "since": _time(since, "since"), "snip": snippet_chars, "lim": limit,
             "codes": [rf"(^|[^[:alnum:]]){re.escape(x)}($|[^[:alnum:]])" for x in codes(text)]}
        c.execute("SET LOCAL jit = off")
        rows = c.execute(SEARCH, p).fetchall()
        if route and not entity and not ids and (e := named_entity(c, query)):
            info["routed"] = e
            # the name is in every title of this entity, so it says nothing about which of its facts is meant
            name = set(re.split(r"[^a-z0-9]+", e.split(":", 1)[1])); rest = " ".join(w for w in re.split(r"\s+", text) if not set(re.split(r"[^a-z0-9]+", w.lower())) - {"", "s"} <= name)
            op = {**p, "entity": e, "wt": TUNE["own_wt"]}
            if db.or_tsquery(rest) != db.or_tsquery(""):
                op["tsq"] = db.or_tsquery(rest)
                if qv:
                    cid2, qv2 = vectors.query_vector(rest, c); op["q"] = db._vec(qv2)
                    if cid2 != cid:
                        info["embed_config"] = f"{cid}|routed:{cid2}"
                else:
                    op["q"] = qv
            own = c.execute(SEARCH, op).fetchall()
            seen = {(r["kind"], r["ref_id"].split("#")[0]) for r in own}
            rows = (own + [r for r in rows if (r["kind"], r["ref_id"].split("#")[0]) not in seen])[:limit]
        c.commit()
    return rows
