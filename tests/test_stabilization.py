"""Stabilization of brief: reference-token accounting, the fit loop, long notes, fetched_after and observation provenance.
Isolated databases only."""
import datetime as dt
import functools
import hashlib
import json
import socket

import anyio
import pytest
from mcp.server.auth.provider import AccessToken

from cairn import brief as B, db, graph, learn, rank, scope, server, tokens, usage
from test_brief import FILLER, R, V, add, go, fits, keys, proj, room, ver  # noqa: F401  (fixture)
from test_conformance import oracle


# ---------- the tokenizer ----------
def test_bundled_asset_is_the_pinned_file_and_matches_tiktokens_definition(monkeypatch):
    raw = tokens.ASSET.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == tokens.SHA256
    import tiktoken
    import tiktoken_ext.openai_public as op
    assert tiktoken.__version__ == "0.12.0"
    monkeypatch.setattr(op, "load_tiktoken_bpe", lambda url, expected_hash=None: (
        expected_hash == tokens.SHA256 or pytest.fail("tiktoken pins another hash")) and tokens.encoding()._mergeable_ranks)
    ref = op.cl100k_base()
    assert ref["pat_str"] == tokens.PAT and ref["special_tokens"] == tokens.SPECIAL
    ours = tokens.encoding()
    for text in ("hello world", "Größe 60×45×30 cm – 東京 🚚", '{"key":"ask.prices","data":{"moq":500}}', "P002357 " * 40):
        assert ours.encode_ordinary(text) == tiktoken.Encoding("ref", pat_str=ref["pat_str"], mergeable_ranks=ours._mergeable_ranks,
                                                               special_tokens=ref["special_tokens"]).encode_ordinary(text)


def test_loading_needs_no_network(monkeypatch):
    tokens.encoding.cache_clear()
    monkeypatch.setattr(socket, "socket", lambda *a, **k: pytest.fail("the tokenizer opened a socket"))
    monkeypatch.delenv("TIKTOKEN_CACHE_DIR", raising=False)
    assert tokens.count({"a": "hello"}) == len(tokens.encoding().encode_ordinary('{"a":"hello"}'))


def test_a_missing_or_changed_asset_fails_loudly(monkeypatch, tmp_path):
    for content in (None, b"not the file"):
        p = tmp_path / "x.tiktoken"
        if content is not None:
            p.write_bytes(content)
        monkeypatch.setattr(tokens, "ASSET", p)
        tokens.encoding.cache_clear()
        with pytest.raises(tokens.AssetError):
            tokens.count("x")
    monkeypatch.undo(); tokens.encoding.cache_clear()


def test_counts_unicode_structured_data_and_special_token_text_as_text():
    assert tokens.count("東京 🚚") > tokens.count("ab")
    assert tokens.count({"data": {"moq": 500, "sizes": [60, 45, 30]}}) == len(tokens.encoding().encode_ordinary(
        '{"data":{"moq":500,"sizes":[60,45,30]}}'))
    assert tokens.count("<|endoftext|>") > 1                                             # never the special token, never an error


# ---------- accounting and the fit loop ----------
def emitted_count(out):
    return len(tokens.encoding().encode_ordinary(tokens.canonical(out)))


@pytest.mark.parametrize("budget", [0, 1, 50, 200, 400, 20000])
def test_reply_tokens_is_the_count_of_the_reply_as_sent(proj, budget):
    out = B.brief(V, "What ships in two cartons?", "answer", budget, retrieval_id="0b7c3a9e-1111-4222-8333-944455556666")
    assert out["reply_tokens"] == emitted_count(out) and "reply_tokens_bound" not in out and fits(out)
    assert out["max_tokens"] == budget and out["facts_tokens"] == out["tokens"] == sum(B.tokens(f) for f in out["facts"])


def test_mandatory_overflow_keeps_every_must_show_and_nothing_else(store):
    go(*[add(f"hold.{n}", f"Hold {n}: do not publish group {n} until certificate P00{n:04d} arrives.", type="hold", state="open")
         for n in range(6)], *FILLER)
    out = B.brief(V, "certificates", "answer", 30)
    assert sorted(keys(out)) == [f"hold.{n}" for n in range(6)] and out["mandatory_overflow"] > 0 and out["over_budget"]
    assert out["reply_tokens"] == 30 + out["mandatory_overflow"] == emitted_count({**out, "retrieval_id": None}) and fits(out)
    assert out["left_out"]["by_topic"]                                                     # the omitted summary is in the count


def test_exact_boundary_and_one_below(proj):
    full = B.brief(V, "anything", "answer", 20000)
    exact = B.brief(V, "anything", "answer", full["reply_tokens"])
    assert keys(exact) == keys(full) and exact["reply_tokens"] <= full["reply_tokens"] and fits(exact)
    again = B.brief(V, "anything", "answer", exact["reply_tokens"])        # max_tokens with the same digits as the reply's own budget
    assert keys(again) == keys(full) and again["reply_tokens"] == again["max_tokens"]
    below = B.brief(V, "anything", "answer", again["reply_tokens"] - 1)
    assert fits(below) and len(below["facts"]) < len(full["facts"])


def test_empty_optional_selection_and_metadata_overhead(proj):
    out = B.brief(V, "anything", "answer", room("anything", 0))
    assert [f["key"] for f in out["facts"]] == ["hold.web"] and fits(out) and out["mandatory_overflow"] == 0
    assert out["reply_tokens"] > out["facts_tokens"]                                        # metadata is counted, not assumed free


def test_long_identifiers_and_unicode_facts_are_sized_as_returned(store):
    long_id = "project:" + "x" * 120
    graph.commit([{"op": "assert", "entity": long_id, "key": "ask.größe", "value": "Größe 60×45×30 cm – 東京 " * 5, "type": "action",
                   "state": "open", "waiting_on": "project", "data": {"maße": [60, 45, 30], "nested": {"k": "ü" * 30}}},
                  *[{**f, "entity": long_id} for f in FILLER]], "t")
    for b in (0, 60, 300, 20000):
        out = B.brief(long_id, "größe maße", "answer", b)
        assert fits(out) and out["reply_tokens"] == emitted_count({**out, "retrieval_id": None})


def test_the_fit_loop_shrinks_strictly_is_capped_and_falls_back_through_rank_select(proj, monkeypatch):
    # A rendered reply that never fits while it carries discretionary facts: a swap to smaller facts must not loop forever.
    real = B._with_count
    monkeypatch.setattr(B, "_with_count", lambda out, m, must_only: real(out, m, must_only) if must_only else
                        {**real(out, m, must_only), "reply_tokens": m + 1})
    calls = []
    real_select = rank.select
    monkeypatch.setattr(rank, "select", lambda items, s, b: calls.append(b) or real_select(items, s, b))
    info = {}
    out = B.brief(V, "cartons lamps sample visit", "answer", 400, info=info)
    budgets = [p["budget"] for p in info["passes"]]
    assert budgets == calls and all(a > b for a, b in zip(budgets, budgets[1:]))
    # ends must-show only: either the budget-0 fallback, or an earlier call at which no discretionary fact fit (the same reply)
    assert len(budgets) <= B.FIT_RETRIES + 2 and keys(out) == ["hold.web"] and info["passes"][-1]["chosen"] == [out_id(info)]


def out_id(info):
    return next(f["id"] for f in info["items"] if f["must"])


def test_a_smaller_budget_that_swaps_one_large_fact_for_several_small_ones(store, monkeypatch):
    # The large fact scores highest. The first pass overruns (simulated metadata while it is in the reply); at the next budget it no longer
    # fits and several smaller facts take its place, and the rendered reply does not shrink (simulated: each small fact carries metadata).
    # The loop must keep shrinking strictly, and every call must be Cairn's reply at its own budget.
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"),
       add("big", "Lamp carton packing: " + "carton 60x45x30 cm, eight lamps, " * 12, topic="packing"),
       *[add(f"small.{n}", f"Lamp carton note {n}.", topic="visit") for n in range(8)])
    real = B._render
    state = {}

    def render(base, extra, lean, size, rows, chosen, left, *a):
        out = real(base, extra, lean, size, rows, chosen, left, *a)
        big = [i for i in rows if rows[i]["key"] == "big"][0]
        if big in chosen:
            return {**out, "reply_tokens": out["reply_tokens"] + 60}
        smalls = sum(1 for i in chosen if rows[i]["key"].startswith("small."))
        return {**out, "reply_tokens": out["reply_tokens"] + (400 if smalls >= 2 else 0)}
    monkeypatch.setattr(B, "_render", render)
    q_ = "lamp carton packing"
    info = {}
    budget = room(q_, 0) + B.tokens(B.retrieval.lean({**db.connect().execute(
        "SELECT f.entity, f.key, r.value, r.data, f.type, f.state, f.topic, f.event_id AS version FROM kg.current f JOIN facts r ON r.id=f.rev_id WHERE f.key='big'").fetchone()})) + 5
    out = B.brief(V, q_, "answer", budget, info=info)
    ps = info["passes"]
    ids = {f["id"]: f for f in info["items"]}
    big = max(ids, key=lambda i: ids[i]["tokens"])
    swaps = [(a, b) for a, b in zip(ps, ps[1:]) if big in a["chosen"] and big not in b["chosen"] and len(set(b["chosen"]) - set(a["chosen"])) >= 2]
    assert swaps and any(b["reply_tokens"] >= a["reply_tokens"] for a, b in swaps), ps        # the swap did not shrink the reply at once
    assert all(a["budget"] > b["budget"] for a, b in zip(ps, ps[1:])) and len(ps) <= B.FIT_RETRIES + 2 and fits(out)
    assert all(f["key"] == "hold.web" or not f.get("must_show") for f in out["facts"]) and keys(out)[0] == "hold.web"
    for p in ps:
        [o] = oracle({"kind": "select", "budget": p["budget"],
                      "items": [{**f, "score": R(info["scores"].get(f["id"], 0))} for f in info["items"]]})
        assert p["chosen"] == o["reply"]


def test_a_count_that_does_not_settle_is_reported_as_a_checked_bound(proj, monkeypatch):
    monkeypatch.setattr(B, "FIXPOINT_ROUNDS", 0)
    out = B.brief(V, "anything", "answer", 20000)
    assert out["reply_tokens_bound"] is True and emitted_count(out) <= out["reply_tokens"]


# ---------- long notes ----------
LONG = " ".join(f"Paragraph {n}: the visit covered sample {n}, finishes and lead times for the autumn range." for n in range(12)) + \
    " Final paragraph: cartons for ZX-4410 are 60x45x30 cm with eight lamps each."


def test_a_discretionary_long_note_returns_its_best_passage_marked_partial(store):
    assert len(LONG) > graph.MAX_ATOMIC
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"), add("visit.long", LONG, type="note"), *FILLER)  # a legacy long note
    q_ = "ZX-4410 cartons lamps"
    info = {}
    out = B.brief(V, q_, "answer", room(q_, 150), info=info)
    [f] = [f for f in out["facts"] if f["key"] == "visit.long"]                           # X = 1 for the code: ranked first
    assert f["partial"] and f["length"] == len(LONG) and f["value"] == LONG[f["span"][0]:f["span"][1]] and f["rev"]
    assert "ZX-4410" in f["value"] and f["span"] != [0, len(LONG)] and out["partial_facts"] == 1 and fits(out)
    whole = call_get_state()
    assert any(x["key"] == "visit.long" and x["value"] == LONG for x in whole["facts"])     # the original stays reachable


def call_get_state():
    return graph_state(V)


def graph_state(entity):
    from cairn import retrieval
    return retrieval.lean_state(entity, db.get_state(entity, strict=True))


def test_best_passage_fallbacks_without_vectors_or_passages(store):
    row = {"node_id": 1, "id": 1, "entity": V, "key": "visit.long", "value": LONG, "data": None, "sources": []}

    class C:
        def __init__(self, spans): self.spans = spans
        def execute(self, sql, p): return type("R", (), {"fetchall": lambda s: self.spans, "__iter__": lambda s: iter([])})()
    n = len(LONG)
    spans = [{"ord": 0, "start_at": 0, "end_at": 400}, {"ord": 1, "start_at": 400, "end_at": n}]
    got = B.best_passage(C(spans), row, {"key": "visit.long"}, None, None, ["zx-4410"], ["ZX-4410"])
    assert got["span"] == [400, n] and got["partial"]                                       # no vectors: highest X
    tie = B.best_passage(C(spans), row, {"key": "visit.long"}, None, None, ["nothing"], [])
    assert tie["span"] == [0, 400]                                                          # tie: lowest ord
    none = B.best_passage(C([]), row, {"key": "visit.long"}, None, None, [], [])
    assert none["span"] == [0, graph.MAX_ATOMIC] and none["value"] == LONG[:graph.MAX_ATOMIC]


def test_must_show_long_note_is_never_cut(store):
    go(add("visit.long", LONG, type="note"), *FILLER)
    go({"op": "contradict", "a": f"{V}/visit.long", "b": f"{V}/note.1", "reason": "two accounts"})   # contradicted: must-show
    out = B.brief(V, "ZX-4410", "answer", 10)
    [f] = [f for f in out["facts"] if f["key"] == "visit.long"]
    assert f["value"] == LONG and "partial" not in f and f["must_show"] and out["mandatory_overflow"] > 0


# ---------- fetched_after ----------
@pytest.fixture
def who(store, monkeypatch):
    usage.start(); usage.flush()
    me = {"name": "alice"}
    monkeypatch.setattr(server, "get_access_token", lambda: AccessToken(token="t", client_id=me["name"], scopes=["read", "write"]))
    return me


def call(fn, **kw):
    return anyio.run(functools.partial(fn, **kw))


def q(sql, *a):
    with db.connect() as c:
        return c.execute(sql, a).fetchall()


def omitted_brief(budget_extra=0):
    res = call(server.brief, entity=V, question="cartons", max_tokens=room("cartons", budget_extra))
    assert usage.flush()
    return res.structured_content


def test_the_mcp_reply_text_is_exactly_what_reply_tokens_counts(who):
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"), *FILLER)
    for budget in (0, 300, 20000):
        res = call(server.brief, entity=V, question="cartons", max_tokens=budget)
        out = res.structured_content
        [t] = res.content
        assert t.text == tokens.canonical(out) and out["reply_tokens"] == len(tokens.encoding().encode_ordinary(t.text))
        assert out["retrieval_id"] and fits(out)
    r = anyio.run(lambda: server.mcp.call_tool("brief", {"entity": V, "question": "cartons", "max_tokens": 300}))
    assert r.content[0].text == tokens.canonical(r.structured_content)                     # through the MCP server itself


def test_fetched_after_needs_every_condition(who):
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"), *FILLER)
    b = omitted_brief()
    om = q("SELECT fact_id, rev_id FROM usage.retrieval_omitted WHERE retrieval_id=%s", b["retrieval_id"])
    assert len(om) == 12 and not q("SELECT 1 FROM usage.retrieval_fact WHERE retrieval_id=%s AND fact_id = ANY(%s)", b["retrieval_id"], [o["fact_id"] for o in om])
    call(server.get_state, entity=V)                                                       # no id given: nothing inferred
    call(server.get_state, entity=V, after_retrieval_id="not-a-uuid")                      # unparsable: nothing
    who["name"] = "bob"; call(server.get_state, entity=V, after_retrieval_id=b["retrieval_id"]); who["name"] = "alice"   # another user
    assert usage.flush() and not q("SELECT 1 FROM usage.retrieval_feedback WHERE kind='fetched_after'")
    call(server.get_state, entity=V, after_retrieval_id=b["retrieval_id"])
    call(server.get_state, entity=V, after_retrieval_id=b["retrieval_id"])                 # a repeat adds nothing
    assert usage.flush()
    fb = q("SELECT * FROM usage.retrieval_feedback WHERE kind='fetched_after' ORDER BY fact_id")
    assert len(fb) == 12 and {r["retrieval_id"] for r in fb} == {__import__("uuid").UUID(b["retrieval_id"])}
    assert all(r["later_rev_id"] == r["rev_id"] and r["observation_source"] == "generated_test" and r["via"] == "tool" for r in fb)
    # the must-show fact was returned, not omitted: never fetched_after
    assert not q("SELECT 1 FROM usage.retrieval_feedback f JOIN kg.node n ON n.id=f.fact_id WHERE n.ref=%s", f"{V}/hold.web")


def test_fetched_after_needs_an_earlier_read_and_the_omitted_fact_in_this_reply(who):
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"), *FILLER, add("x", "other", entity="project:other"))
    b = omitted_brief()
    at = q("SELECT at FROM usage.retrieval WHERE id=%s", b["retrieval_id"])[0]["at"]
    call(server.get_state, entity="project:other", after_retrieval_id=b["retrieval_id"])     # valid id, but no omitted fact returned
    assert usage.flush()
    for when in (at, at - dt.timedelta(seconds=1)):                                         # same moment, or "before" the brief
        rid = str(__import__("uuid").uuid4())
        usage.submit("read", {"id": rid, "at": when, "user": "alice", "tool": "get_state", "latency_ms": 1, "ok": True,
                              "config_version": "t", "historical": False, "after": b["retrieval_id"],
                              "facts": [(r["rev_id"], 0, True, False) for r in q("SELECT rev_id FROM usage.retrieval_omitted WHERE retrieval_id=%s", b["retrieval_id"])]})
    assert usage.flush() and not q("SELECT 1 FROM usage.retrieval_feedback WHERE kind='fetched_after'")


def test_fetched_after_keeps_both_revisions_and_is_never_needed(who):
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"), *FILLER)
    b = omitted_brief()
    go({"op": "revise", "fact": f"{V}/note.3", "value": "Visit 3, revised.", "expected_version": ver(f"{V}/note.3")})
    call(server.get_state, entity=V, after_retrieval_id=b["retrieval_id"])
    assert usage.flush()
    [r] = q("""SELECT f.rev_id, f.later_rev_id FROM usage.retrieval_feedback f JOIN kg.node n ON n.id=f.fact_id
               WHERE n.ref=%s AND f.kind='fetched_after'""", f"{V}/note.3")
    assert r["later_rev_id"] != r["rev_id"]
    graph.commit([add("x", "y")], "t")
    assert learn.counts(dt.datetime(2000, 1, 1, tzinfo=dt.timezone.utc), dt.datetime(2100, 1, 1, tzinfo=dt.timezone.utc), genuine=False) == []
    assert not q("SELECT 1 FROM usage.retrieval_feedback WHERE kind='needed'")


def test_an_omitted_fact_cited_later_is_not_needed_for_the_brief_that_left_it_out(who):
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"), *FILLER)
    b = omitted_brief()
    call(server.commit_task, ops=[add("note.99", "Follow-up.")], task="t", retrieval_ids=[b["retrieval_id"]], cited=[f"{V}/note.3"])
    assert usage.flush()
    assert not q("SELECT 1 FROM usage.retrieval_feedback WHERE retrieval_id=%s", b["retrieval_id"])


def test_fetched_after_telemetry_failure_never_reaches_the_caller(who, monkeypatch):
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"), *FILLER)
    b = omitted_brief()
    monkeypatch.setattr(usage, "_connect", lambda: (_ for _ in ()).throw(RuntimeError("db down")))
    assert call(server.get_state, entity=V, after_retrieval_id=b["retrieval_id"])["facts"]   # the reply is unaffected
    assert call(server.get_state, entity=V, after_retrieval_id="garbage")["facts"]


# ---------- provenance ----------
def test_synthetic_and_unlabelled_observations_never_activate(who):
    go(add("hold.web", "Do not publish yet.", type="hold", state="open"), *FILLER)
    call(server.brief, entity=V, question="cartons", max_tokens=20000)
    assert usage.flush()
    import os
    os.environ["CAIRN_OBSERVATION_SOURCE"] = "synthetic_benchmrk"                             # a typo is never genuine
    try:
        assert usage.source() is None
    finally:
        os.environ["CAIRN_OBSERVATION_SOURCE"] = "generated_test"
    w = (dt.datetime(2000, 1, 1, tzinfo=dt.timezone.utc), dt.datetime(2100, 1, 1, tzinfo=dt.timezone.utc))
    assert learn.counts(*w) == [] and learn.counts(*w, genuine=False)                       # test rows are not genuine
    prov = learn.provenance(*w)
    assert prov["showings"] == {"generated_test": len(learn.counts(*w, genuine=False)) and prov["showings"]["generated_test"]}
    v = learn.publish(learn.counts(*w, genuine=False), "t", False, {"genuine_only": True}, 1, prov, "bench")
    assert db.connect().execute("SELECT synthetic FROM usage.weights WHERE version=%s", (v,)).fetchone()["synthetic"]   # forced
    for reviewed in (False, True):
        with pytest.raises(graph.Invalid, match="synthetic"):
            learn.activate(v, 0, "t", reviewed)                                               # the review flag never bypasses it
    v2 = learn.publish([], "t", False, {"genuine_only": True}, 2, {"showings": {"agent": 3}}, None)
    with pytest.raises(graph.Invalid, match="benchmark"):
        learn.activate(v2, 0, "t", True)
    v3 = learn.publish([], "t", False, {"genuine_only": True}, 3, {"showings": {"agent": 3}}, "bench-2026-12-22")
    with pytest.raises(graph.Invalid, match="reviewed_provenance"):
        learn.activate(v3, 0, "t", False)
    v4 = learn.publish([], "t", False, {"genuine_only": True}, 4, {"showings": {"unclassified": 3}}, "bench")
    v5 = learn.publish([["note", "visit", "answer", 2, 1, 2, 1]], "t", False, {"genuine_only": True}, 5, {}, "bench")   # no evidence
    for v in (v4, v5):
        with pytest.raises(graph.Invalid, match="synthetic"):
            learn.activate(v, 0, "t", True)
    assert learn.activate(v3, 0, "t", True) == 1 and learn.activate(None, 1, "t", True) == 2   # mechanics; learning off again


# ---------- the fit loop under small overruns ----------
def test_small_repeated_overruns_do_not_exhaust_the_retries(proj, monkeypatch):
    # Found in a benchmark (neighbours profile): every pass refilled to its budget and stayed a few tokens over, so shrinking by the
    # overrun alone reached the cap and returned must-show only. With the step doubling, the loop leaves that region within a few passes.
    real = B._with_count
    monkeypatch.setattr(B, "_with_count", lambda out, m, must_only: real(out, m, must_only) if must_only else
                        {**real(out, m, must_only), "reply_tokens": min(real(out, m, must_only)["reply_tokens"] + 3, m + 3)
                         if out["facts_tokens"] > m - 200 else real(out, m, must_only)["reply_tokens"]})
    info = {}
    out = B.brief(V, "cartons lamps sample visit", "answer", 600, info=info)
    assert len(out["facts"]) > 1 and len(info["passes"]) <= 8 and info["passes"][-1]["budget"] > 0
