"""`brief`: what an agent should know about some entities for one question, within a token budget (docs/retrieval-model.md).

One settled snapshot (graph.read_tx) for scope, must-show, texts, links and vectors, so the reply describes one moment.
Must-show comes from scope.mandatory (type, state, truth and links only) and is always returned, even over budget. Everything else is
scored with rank.py (S = D + a N + P + L; L from the active learned version, read in the same snapshot, else 0: off by default) and chosen by rank.select (Cairn `reply`). Nothing is merged by text.
The profile is a named choice; the default is `prior+neighbours` (settings: brief.profile; not yet benchmarked on your data); `direct` (S = D)
is the neutral reference.
"""
from __future__ import annotations

import json
import re
from fractions import Fraction as Q

from . import db, graph, learn, rank, retrieval, scope, settings, vectors
from . import tokens as tokens_mod
from .graph import IN_EFFECT, Invalid

# Intents rank differently once weights are learned per intent; an unknown intent is balanced.
INTENTS = ("answer", "reply", "check_evidence", "balanced")
MAX_BUDGET = 20000
FIT_RETRIES = 8       # shrinking re-selections before the mandatory-only call
FIXPOINT_ROUNDS = 4
FACT_RELS = ("DEPENDS_ON", "BLOCKS", "RESOLVES", "RELATED_TO")
STOP = set("""a an the and or but if of to in on at by for with from as is are was were be been being do does did has have had not no
this that these those it its we our us you your they them their he she his her what which who whom whose when where why how can could
should would will shall may might must about into over under than then there here any all some each every more most other such only own
same so too very just also yet still already before after again since until per via vs""".split())
def ids_in(question: str, cfg=None) -> list[str]:
    """Entities the question names: explicit refs of the configured link types ("project:atlas") and configured ids (settings.py).
    They join the scope like explicit refs; an unknown one makes the reply incomplete."""
    from . import linking
    return linking.targets(question, None, None, cfg)


WORD = re.compile(r"[a-z0-9]+(?:[-./][a-z0-9]+)*")


def tokens(x) -> int:
    """Additive cost of one returned fact: cl100k_base reference tokens of its canonical JSON (tokens.py). Per-fact costs are what
    rank.select (Cairn's model) adds up; the rendered reply is counted separately (reply_tokens), since BPE counts are not additive."""
    return tokens_mod.count(x)


def _norm(w: str) -> str:
    return w[:-1] if len(w) > 3 and w.endswith("s") else w


def distinctive(question: str, refs) -> list[str]:
    """Question words that may count in X: not stop words, not common store words (retrieval.COMMON), not the names of the entities
    asked about (every fact of the scope carries them). Equal weights."""
    names = {_norm(w) for r in refs for w in WORD.findall(r.split(":", 1)[-1].lower())}
    out = []
    for w in WORD.findall(question.lower()):
        w = _norm(w)
        if len(w) >= 3 and w not in STOP and w not in retrieval.COMMON and w not in names and w not in out:
            out.append(w)
    return out


def _text(f: dict) -> str:
    return " ".join([f["entity"], f["key"].replace(".", " ").replace("_", " "), f["value"] or "",
                     json.dumps(f["data"], ensure_ascii=False) if f.get("data") else ""])


def words_and_codes(f: dict, words: list[str], codes: list[str], msgids: list[str]) -> Q:
    """X in [0, 1]: 1 for an exact code in the text or a message-id among its sources; else the share of distinctive words found."""
    t = _text(f)
    if any(re.search(rf"(^|[^0-9a-z]){re.escape(c.lower())}($|[^0-9a-z])", t.lower()) for c in codes):
        return Q(1)
    if msgids and any(isinstance(s, dict) and graph.norm_ref("email", str(s.get("ref", ""))) in msgids for s in f.get("sources") or []):
        return Q(1)
    if not words:
        return Q(0)
    have = {_norm(w) for w in WORD.findall(t.lower())}
    return Q(sum(w in have for w in words), len(words))


def source_key(f: dict):
    """One per fact: the first source of its current revision, else the fact itself. Tagged, so they never collide."""
    s = (f.get("sources") or [None])[0]
    if isinstance(s, dict) and s.get("ref"):  # the evidence node's identity (graph.support): notes on one mail are one source
        return ("src", graph.norm_ref(s.get("kind") or "note", s["ref"]))
    return ("fact", f["node_id"])


ROWS = f"""SELECT f.node_id, r.id, f.entity, f.key, r.value, r.data, r.recorded_at, r.sources, {retrieval.EXTRA}
           FROM kg.current f JOIN facts r ON r.id=f.rev_id WHERE f.node_id = ANY(%s) ORDER BY f.node_id"""
# spans of one revision: the active setup's, else those queued for indexing (config NULL); never another setup's
PASSAGES = """SELECT ord, start_at, end_at FROM kg.passage WHERE node_id=%(node)s AND rev_id=%(rev)s
              AND (config_id = (SELECT id FROM kg.embed_config WHERE active) OR (config_id IS NULL AND NOT EXISTS (
                   SELECT 1 FROM kg.passage q WHERE q.node_id=%(node)s AND q.rev_id=%(rev)s AND q.config_id = (SELECT id FROM kg.embed_config WHERE active))))
              ORDER BY ord, start_at"""
# best passage of one revision; DISTINCT ON: one row per span even if a span was indexed under several configs
COS_PASSAGE = """SELECT p.ord, p.start_at, p.end_at, 1 - (x.v <=> %(q)s::vector) AS cos FROM kg.passage p
                 JOIN kg.vector x ON x.config_id=p.config_id AND x.input_hash=p.input_hash
                 WHERE p.node_id=%(node)s AND p.rev_id=%(rev)s AND p.config_id=%(cid)s"""
COS = """SELECT p.node_id, max(1 - (x.v <=> %(q)s::vector)) AS cos FROM kg.current f JOIN kg.passage p ON p.node_id=f.node_id AND p.rev_id=f.rev_id
         JOIN kg.vector x ON x.config_id=p.config_id AND x.input_hash=p.input_hash
         WHERE f.node_id = ANY(%(ids)s) AND p.config_id=%(cid)s GROUP BY p.node_id"""
# direct typed links between current facts (one hop); "out": the scored fact is the edge's source
LINKS = f"""SELECT e.src AS me, e.dst AS other, e.rel, 'out' AS dir FROM kg.edge e JOIN kg.current o ON o.node_id=e.dst
            WHERE e.src = ANY(%(ids)s) AND e.rel = ANY(%(rels)s) AND {IN_EFFECT}
            UNION ALL SELECT e.dst, e.src, e.rel, 'in' FROM kg.edge e JOIN kg.current o ON o.node_id=e.src
            WHERE e.dst = ANY(%(ids)s) AND e.rel = ANY(%(rels)s) AND {IN_EFFECT}"""
# about the same entity of a shared type: both facts have an in-effect APPLIES_TO to it (derived, never stored)
SHARED = f"""SELECT DISTINCT a.src AS me, b.src AS other, 'SHARED' AS rel, 'out' AS dir
             FROM kg.edge a JOIN kg.node t ON t.id=a.dst AND t.kind='entity' AND split_part(t.ref, ':', 1) = ANY(%(types)s)
             JOIN kg.edge b ON b.dst=a.dst AND b.rel='APPLIES_TO' AND b.src<>a.src AND b.closed_by IS NULL
                  AND (b.valid_from IS NULL OR b.valid_from <= now()) AND (b.valid_to IS NULL OR b.valid_to > now())
             JOIN kg.current o ON o.node_id=b.src
             WHERE a.src = ANY(%(ids)s) AND a.rel='APPLIES_TO' AND {IN_EFFECT.replace('e.', 'a.')}"""


def config_version(cfg=None) -> str:
    """Logged with every brief (usage.retrieval.config_version): what decided the ranking."""
    cfg = cfg or settings.get()
    return f"brief-1:{cfg.profile}:c0={cfg.c0}:c1={cfg.c1}:b={rank.B}"


def brief(refs, question: str, intent: str = "balanced", max_tokens: int = 1500, profile: str | None = None, info: dict | None = None,
          retrieval_id: str | None = None) -> dict:
    """The reply. info (telemetry only, never changes the answer) receives the facts returned with rank and must-show flag."""
    info = {} if info is None else info
    refs = [refs] if isinstance(refs, str) else list(refs or [])
    refs = list(dict.fromkeys(str(x).strip() for x in refs))  # as scope.read sees them
    if not refs or not isinstance(question, str) or not question.strip():
        raise Invalid("brief needs at least one entity and a question")
    if not isinstance(max_tokens, int) or isinstance(max_tokens, bool) or not 0 <= max_tokens <= MAX_BUDGET:
        raise Invalid(f"max_tokens must be an integer from 0 to {MAX_BUDGET}")
    cfg = settings.get()
    profile = cfg.profile if profile is None else profile
    if profile not in rank.PROFILES:
        raise Invalid(f"unknown profile {profile!r}")
    prof, intent = rank.PROFILES[profile], intent if intent in INTENTS else "balanced"
    named = [r for r in dict.fromkeys(ids_in(question, cfg)) if r not in refs]
    refs = refs + named  # an unknown one makes the reply incomplete, never silently narrower
    qv = None
    with graph.read_tx() as c:
        s = scope.read(refs, c)
        weights_version, Lw = learn.active(c)  # same snapshot as the facts: a reply never mixes two weight versions
        must_ids = {f["node_id"] for f in scope.mandatory(s)}
        rows = {r["node_id"]: r for r in c.execute(ROWS, ([f["node_id"] for f in s.candidates],))}
        lean = {i: {**retrieval.lean(r), **({"must_show": True} if i in must_ids else {})} for i, r in rows.items()}  # as returned
        finished = [i for i, r in rows.items() if r["state"] in retrieval.FINISHED and i not in must_ids]
        others = [i for i in rows if i not in must_ids and i not in finished]
        base = {"scope": refs, "complete": s.complete, "intent": intent, "profile": prof.name, "as_of_event": s.as_of_event,
                "max_tokens": max_tokens}
        if s.unresolved:
            base["unresolved"] = s.unresolved
        if named:
            base["named_in_question"] = named
        base["resolved"] = s.known
        size = {i: tokens(lean[i]) for i in sorted(must_ids) + others}
        render = lambda chosen, left, extra: _render(base, extra, lean, size, rows, chosen, left, finished, must_ids, weights_version,
                                                     retrieval_id, max_tokens)
        shortcut = sorted(must_ids) + sorted(others)
        out, ranked, passes = None, False, []
        if sum(size[i] for i in shortcut) <= max_tokens:  # everything unfinished fits: no ranking, if the rendered reply fits too
            out, chosen, left = render(shortcut, [], {}), shortcut, []
            if out["reply_tokens"] > max_tokens and others:
                out = None
        if out is None and not others:  # nothing to choose: must-show only, whatever its size
            out, chosen, left = render(sorted(must_ids), [], {}), sorted(must_ids), []
        if out is None:
            ranked = True
            try:
                cid, qv = vectors.query_vector(question, c)
            except (vectors.Unavailable, ValueError) as e:
                vectors.log.warning("brief without vectors: %s", e)
                cid = None
            words, codes = distinctive(question, s.known), retrieval.codes(question)
            msgids = [graph.norm_ref("email", m) for m in retrieval.MSGID.findall(question)]
            nb = {i: [] for i in others}
            if prof.neighbours and others:
                shared = c.execute(SHARED, {"ids": others, "types": list(cfg.shared_types)}).fetchall() if cfg.shared_types else []
                for r in c.execute(LINKS, {"ids": others, "rels": list(FACT_RELS)}).fetchall() + shared:
                    if r["other"] != r["me"]:
                        nb[r["me"]].append(r)
                extra = sorted({r["other"] for v in nb.values() for r in v} - set(rows))
                rows.update({r["node_id"]: r for r in c.execute(ROWS, (extra,))})
            need = sorted(set(others) | {r["other"] for v in nb.values() for r in v})
            cos = {r["node_id"]: r["cos"] for r in c.execute(COS, {"q": db._vec(qv), "ids": need, "cid": cid})} if qv else {}
            D = {i: rank.relevance(rank.B, None if i not in cos else rank.meaning(cfg.c0, cfg.c1, cos[i]), words_and_codes(rows[i], words, codes, msgids))
                 for i in need}
            # long notes: an optional fact longer than one atomic statement is returned as its best passage, sized as returned
            for i in others:
                if len(rows[i]["value"] or "") > graph.MAX_ATOMIC:
                    lean[i] = best_passage(c, rows[i], lean[i], qv, cid, words, codes)
                    size[i] = tokens(lean[i])
            S = {}
            for i in others:
                links = [{"rel": r["rel"], "direction": r["dir"], "D": D[r["other"]], "truth": rows[r["other"]]["truth"],
                          "source_key": source_key(rows[r["other"]])} for r in nb[i]]
                N = rank.support(rank.contributions(links, prof, intent))
                L = Lw.get((rows[i]["type"], rows[i]["topic"] or "", intent), Q(0))
                S[i] = rank.score(D[i], N, rank.prior(prof, rows[i]["type"], rows[i]["topic"], intent), L)
            items = [{"id": i, "tokens": size[i], "must": i in must_ids} for i in sorted(must_ids) + others]
            xtra = {"relevance": "meaning, words and codes" if qv else "words and codes only (embedding service unavailable)"}
            if qv and (missing := [i for i in others if i not in cos]):
                xtra["without_vector"] = len(missing)
            # Fit: rank.select is the only selector. Each call is Cairn's `reply` at its effective budget (C9-C13 hold per
            # call). It starts at max_tokens less the metadata of the rendered must-show-only reply. If the rendered reply exceeds max_tokens,
            # the budget shrinks strictly (by the overrun, at least 1, doubled on each retry), at most FIT_RETRIES times; then one
            # mandatory-only call at budget 0.
            # Nothing here claims the loop converges earlier.
            # First effective budget: max_tokens less the measured metadata of the must-show-only reply (an estimate that only saves passes;
            # the rendered count below decides). Never above max_tokens, never below 0.
            floor = render(sorted(must_ids), [], xtra)  # without the left-out topics, which shrink as facts are chosen
            budget = max(0, min(max_tokens, max_tokens - (floor["reply_tokens"] - floor["facts_tokens"])))
            while True:
                taken, left_items, _ = rank.select(items, lambda f: S[f["id"]], budget)
                chosen, left = [f["id"] for f in taken], [f["id"] for f in left_items]
                out = render(chosen, left, xtra)
                passes.append({"budget": budget, "chosen": chosen, "reply_tokens": out["reply_tokens"]})
                over = out["reply_tokens"] - max_tokens
                if over <= 0 or budget == 0 or not any(f["id"] not in must_ids for f in taken):
                    break
                budget = budget - (max(1, over) << (len(passes) - 1))  # the overrun, doubled on each retry: refills by smaller facts
                # and the left-out summary can keep a reply a few tokens over for many passes
                if budget <= 0 or len(passes) > FIT_RETRIES:
                    budget = 0
            info.update(items=items, scores=S, D=D)  # the exact selection inputs (tests check them against Cairn's `reply`)
        info.update(facts=[(rows[i]["id"], n, i in must_ids) for n, i in enumerate(chosen)], chosen=chosen, ranked=ranked, weights_version=weights_version, vectors_used=qv is not None,
                    embed_config=cid if ranked else None, as_of_event=s.as_of_event, resolved=s.known, passes=passes,
                    effective_budget=passes[-1]["budget"] if passes else max_tokens,
                    omitted=[(i, rows[i]["id"]) for i in sorted(set(left) | set(finished))])
    return out


def _render(base, extra, lean, size, rows, chosen, left, finished, must_ids, weights_version, retrieval_id, max_tokens) -> dict:
    """The reply exactly as emitted (retrieval_id included), with its reference-token count. Accounting fields:
    facts_tokens = sum of the additive per-fact costs (what rank.select and Cairn's model see); `tokens` is its compatibility alias.
    reply_tokens = tokens.count(this reply), its own value included (fixed point; see _with_count). mandatory_overflow = reply_tokens over
    max_tokens when the reply carries must-show only (otherwise the fit loop never returns an over-budget reply); over_budget = it > 0."""
    out = {**base, "facts": [lean[i] for i in chosen], "facts_tokens": sum(size[i] for i in chosen)}
    out["tokens"] = out["facts_tokens"]
    topics = {}
    for i in left:
        t = rows[i]["topic"] or "other"
        topics[t] = topics.get(t, 0) + 1
    left_out = {k: v for k, v in (("by_topic", dict(sorted(topics.items()))), ("doubtful", sum(rows[i]["truth"] != "recorded" for i in left)),
                                  ("finished", len(finished))) if v}
    if left_out:
        out["left_out"] = left_out
    if weights_version is not None:
        out["weights_version"] = weights_version
    if partial := sum(1 for i in chosen if lean[i].get("partial")):
        out["partial_facts"] = partial
    out.update(extra)
    out["retrieval_id"] = retrieval_id
    must_only = all(i in must_ids for i in chosen)
    return _with_count(out, max_tokens, must_only)


def _with_count(out: dict, max_tokens: int, must_only: bool) -> dict:
    """Set reply_tokens to the count of the reply that carries it. The count depends on its own digits (and on mandatory_overflow's), so
    iterate to a fixed point; it settles in a round or two. If not (never seen), report a checked upper bound with reply_tokens_bound."""
    seen, n = [], 0
    for _ in range(FIXPOINT_ROUNDS):
        r = _fields(out, n, max_tokens, must_only)
        m = tokens_mod.count(r)
        if m == n:
            return r
        seen.append(m); n = m
    n = max(seen, default=n) + 8
    while True:
        r = {**_fields(out, n, max_tokens, must_only), "reply_tokens_bound": True}
        m = tokens_mod.count(r)
        if m <= n:
            return r
        n = m + 8


def _fields(out, n, max_tokens, must_only):
    over = max(0, n - max_tokens) if must_only else 0
    return {**out, "mandatory_overflow": over, "over_budget": over > 0, "reply_tokens": n}


def best_passage(c, row, lean_fact, qv, cid, words, codes) -> dict:
    """The best passage of a long note's current revision: highest cosine among its indexed passages, else (no vectors, none indexed, or
    only queued spans) highest X over the span's text; ties: lowest ord. No passage rows: the first MAX_ATOMIC characters. The fact keeps
    its identity (entity, key, version, rev) and says partial, with the span; get_state / history return the whole text."""
    text = row["value"] or ""
    spans = c.execute(PASSAGES, {"node": row["node_id"], "rev": row["id"]}).fetchall()
    pick = None
    if qv and cid:
        scored = [r for r in c.execute(COS_PASSAGE, {"q": db._vec(qv), "node": row["node_id"], "rev": row["id"], "cid": cid})]
        if scored:
            pick = min(scored, key=lambda r: (-r["cos"], r["ord"]))
    if pick is None and spans:
        x = lambda r: words_and_codes({**row, "value": text[r["start_at"]:r["end_at"]], "data": None, "sources": []}, words, codes, [])
        pick = min(spans, key=lambda r: (-x(r), r["ord"]))
    a, b = (pick["start_at"], pick["end_at"]) if pick else (0, graph.MAX_ATOMIC)
    return {**lean_fact, "value": text[a:b], "partial": True, "rev": row["id"], "span": [a, b], "length": len(text)}
