"""`brief` (docs/retrieval-model.md).
The selection itself is Cairn's (tests/test_rank.py); here: that brief builds its inputs from one snapshot and feeds them through
unchanged, that must-show survives any budget and profile, and the reply's promises (labels, counts, completeness, fallback)."""
import functools
from fractions import Fraction as Q

import anyio
import pytest
from mcp.server.auth.provider import AccessToken

from cairn import brief as B, db, graph, rank, server, usage
from test_conformance import oracle

V, W = "project:bx", "project:other"


def go(*ops):
    return graph.commit(list(ops), "brief")


def add(key, value, entity=V, **kw):
    return {"op": "assert", "entity": entity, "key": key, "value": value, **kw}


def ver(ref):
    return db.connect().execute("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", (ref,)).fetchone()["event_id"]


def keys(out):
    return [f["key"] for f in out["facts"]]


FILLER = [add(f"note.{n}", f"Visit {n}: we discussed sample {100 + n} and carton option {n} for the autumn range.", topic="visit") for n in range(12)]


@pytest.fixture
def proj(store):
    go(add("hold.web", "Do not publish any group until the certificate arrives.", type="hold", state="open", topic="listing"),
       add("terms", "Payment 30% deposit, 70% before shipment; delivery at the port.", topic="terms"),
       add("packing", "Lamps ship in two cartons; ZX-4410 carton 60x45x30 cm.", topic="packing"),
       add("ask.photos", "Asked for logo-free photos of the lamps.", type="action", state="open", waiting_on="project", topic="images"),
       add("ask.old", "Asked for the price list.", type="action", state="done", topic="prices"),
       *FILLER)


def R(x):
    x = Q(x); return [x.numerator, x.denominator]


def room(q, extra, entity=V):
    """A budget with `extra` reference tokens of room for discretionary facts beyond the rendered must-show-only reply (the budget now
    covers the whole reply as sent, metadata included)."""
    return B.brief(entity, q, "answer", 0)["reply_tokens"] + extra


def fits(out):
    """The accounting promise: a reply is within max_tokens, or it is must-show only and says by how much it is over."""
    if out["mandatory_overflow"]:
        assert all(f.get("must_show") for f in out["facts"]) and out["over_budget"]
        assert out["reply_tokens"] == out["max_tokens"] + out["mandatory_overflow"]
    else:
        assert out["reply_tokens"] <= out["max_tokens"] and not out["over_budget"]
    return True


# ---------- must-show and budget ----------
@pytest.mark.parametrize("profile", sorted(rank.PROFILES))
def test_must_show_survives_any_budget_and_profile(proj, profile):
    for budget in (0, 1, 40, 200):
        out = B.brief(V, "What ships in two cartons?", "answer", budget, profile=profile)
        assert out["facts"][0]["key"] == "hold.web" and out["facts"][0]["must_show"]
        assert fits(out) and out["facts_tokens"] == sum(B.tokens(f) for f in out["facts"]) == out["tokens"]
        assert sum(B.tokens(f) for f in out["facts"][1:]) <= max(0, budget - B.tokens(out["facts"][0]))   # C10 on what is returned


def test_everything_unfinished_fits_no_ranking_and_finished_is_counted(proj):
    out = B.brief(V, "anything", "answer", 20000)
    assert sorted(keys(out)) == sorted(["hold.web", "terms", "packing", "ask.photos"] + [f"note.{n}" for n in range(12)])
    assert out["left_out"] == {"finished": 1} and "relevance" not in out and not out["over_budget"]


def test_ranked_selection_is_cairns_reply_on_the_inputs_brief_built(proj):
    for q, extra in (("How many cartons do the lamps ship in?", 150), ("payment deposit before shipment", 90), ("sample 105", 60)):
        info, budget = {}, room(q, extra)
        out = B.brief(V, q, "answer", budget, info=info)
        assert info["ranked"] and fits(out) and info["passes"][0]["budget"] <= budget
        for p in info["passes"]:  # every rank.select call is Cairn's `reply` at its own effective budget (C9-C13 per call)
            req = {"kind": "select", "budget": p["budget"], "items": [{**f, "score": R(info["scores"].get(f["id"], 0))} for f in info["items"]]}
            [o] = oracle(req)
            assert p["chosen"] == o["reply"] and sorted(o["reply"] + o["left_out"]) == sorted(f["id"] for f in info["items"])
        assert info["chosen"] == info["passes"][-1]["chosen"] and len(out["facts"]) == len(info["chosen"])   # same ids, same order
        assert B.brief(V, q, "answer", budget) == out                                               # same input, same output (C13)


def test_relevance_orders_and_an_exact_code_wins(proj):
    q = "Which carton size does ZX-4410 use?"
    out = B.brief(V, q, "answer", room(q, 70))                          # room for about the packing fact
    assert keys(out)[:2] == ["hold.web", "packing"] and out["relevance"] == "meaning, words and codes" and fits(out)
    info = {}
    B.brief(V, q, "answer", room(q, 70), info=info)
    pk = [i for i, d in info["D"].items() if d >= Q(1, 2)]
    assert len(pk) == 1                                        # X = 1 for the code: D >= b * 0 + (1 - b) * 1


def test_without_embeddings_it_falls_back_to_words_and_codes_and_says_so(proj, embed):
    embed.up = False
    out = B.brief(V, "payment deposit shipment", "answer", room("payment deposit shipment", 60))
    assert out["relevance"] == "words and codes only (embedding service unavailable)" and "terms" in keys(out)


def test_left_out_is_counted_by_topic_never_listed(proj):
    out = B.brief(V, "payment deposit", "answer", 40)
    lo = out["left_out"]
    assert lo["finished"] == 1 and sum(lo["by_topic"].values()) == 16 - len(out["facts"]) and "keys" not in lo


def test_identical_texts_are_not_merged(store):
    go(add("a", "Same words exactly."), add("b", "Same words exactly."), *FILLER)
    out = B.brief(V, "same words exactly", "answer", room("same words exactly", 90))
    assert {"a", "b"} <= set(keys(out))


def test_doubtful_facts_are_labelled_and_counted(store):
    go(add("x", "Price USD 12 per piece."), add("y", "Price USD 14 per piece."), *FILLER)
    go({"op": "contradict", "a": f"{V}/x", "b": f"{V}/y", "reason": "two prices"})
    out = B.brief(V, "price", "answer", 0)
    assert {f["key"]: f.get("truth") for f in out["facts"]} == {"x": "contradicted", "y": "contradicted"}   # contradictions are must-show


# ---------- scope ----------
def test_unknown_entity_makes_the_reply_incomplete(proj):
    out = B.brief([V, "project:nobody"], "holds", "answer", 500)
    assert out["complete"] is False and out["unresolved"] == ["project:nobody"] and "hold.web" in keys(out)


def test_a_cross_entity_action_blocking_an_in_scope_target_is_must_show(proj):
    go(add("ask.cert", "Ask the lab for the certificate.", entity=W, type="action", state="open"),
       {"op": "link", "src": f"fact:{W}/ask.cert", "rel": "BLOCKS", "dst": f"fact:{V}/hold.web"})
    out = B.brief(V, "anything", "answer", 0)
    assert sorted((f["entity"], f["key"]) for f in out["facts"] if f.get("must_show")) == sorted([(V, "hold.web"), (W, "ask.cert")])


def test_bad_arguments_are_refused(proj):
    for kw in ({"max_tokens": -1}, {"max_tokens": True}, {"max_tokens": B.MAX_BUDGET + 1}, {"profile": "learned"}, {"question": " "}):
        args = {"refs": V, "question": "q", **kw}
        with pytest.raises(graph.Invalid):
            B.brief(**args)
    assert B.brief(V, "q", "weird-intent", 500)["intent"] == "balanced"


# ---------- neighbours (profile "neighbours"; not the default) ----------
def test_a_linked_relevant_prerequisite_lifts_a_fact_and_a_contradicted_one_does_not(store):
    go(add("a", "Alpha note."), add("b", "Beta note."), add("pre", "Foam wrapping is required for every lamp carton."), *FILLER,
       {"op": "link", "src": f"fact:{V}/a", "rel": "DEPENDS_ON", "dst": f"fact:{V}/pre"})
    info = {}
    B.brief(V, "foam wrapping lamp carton", "answer", 30, profile="neighbours", info=info)
    n = {r: db.connect().execute("SELECT id FROM kg.node WHERE ref=%s", (f"{V}/{r}",)).fetchone()["id"] for r in ("a", "b", "pre")}
    assert info["D"][n["a"]] == info["D"][n["b"]]
    assert info["scores"][n["a"]] == info["D"][n["a"]] + rank.A * Q(4, 5) * info["D"][n["pre"]] > info["scores"][n["b"]]
    B.brief(V, "foam wrapping lamp carton", "answer", 30, profile="direct", info=(d := {}))
    assert d["scores"][n["a"]] == d["scores"][n["b"]]                                            # the neutral reference: S = D
    go(add("pre2", "Foam is not required."), {"op": "contradict", "a": f"{V}/pre", "b": f"{V}/pre2", "reason": "x"})
    B.brief(V, "foam wrapping lamp carton", "answer", 30, profile="neighbours", info=(e := {}))
    assert e["scores"][n["a"]] == e["D"][n["a"]]                                                 # a contradicted neighbour gives nothing


def test_the_prior_variant_raises_actions_by_at_most_pmax(proj):
    B.brief(V, "lamps", "answer", 30, profile="prior", info=(p := {}))
    B.brief(V, "lamps", "answer", 30, profile="direct", info=(d := {}))
    a = db.connect().execute("SELECT id FROM kg.node WHERE ref=%s", (f"{V}/ask.photos",)).fetchone()["id"]
    assert p["scores"][a] - d["scores"][a] == rank.PMAX and all(p["scores"][i] == d["scores"][i] for i in d["scores"] if i != a)


# ---------- the MCP tool ----------
@pytest.fixture
def who(store, monkeypatch):
    usage.flush()  # starts the worker
    monkeypatch.setattr(server, "get_access_token", lambda: AccessToken(token="t", client_id="alice", scopes=["read", "write"]))


def test_tool_logs_the_read_with_must_show_flags(proj, who):
    out = anyio.run(functools.partial(server.brief, entity=V, question="cartons", intent="answer", max_tokens=60)).structured_content
    assert out["retrieval_id"] and usage.flush()
    with db.connect() as c:
        r = c.execute("SELECT * FROM usage.retrieval WHERE id=%s", (out["retrieval_id"],)).fetchone()
        f = c.execute("SELECT rank, mandatory FROM usage.retrieval_fact WHERE retrieval_id=%s ORDER BY rank", (out["retrieval_id"],)).fetchall()
    assert (r["tool"], r["intent"], r["budget"], r["as_of_event"], r["config_version"]) == ("brief", "answer", 60, out["as_of_event"], B.config_version())
    assert [x["mandatory"] for x in f] == [bool(x.get("must_show")) for x in out["facts"]]


def test_an_entity_named_only_in_the_question_joins_the_scope(proj, ids):
    go(add("hold.g", "Group 1717 waits for the fire certificate.", entity="group:1717", type="hold", state="open"))
    out = B.brief(V, "Why can't group:1717 be published?", "answer", 0)
    assert ("group:1717", "hold.g") in {(f["entity"], f["key"]) for f in out["facts"] if f.get("must_show")}
    assert out["named_in_question"] == ["group:1717"]
    out = B.brief(V, "What about P000777?", "answer", 0)
    assert out["unresolved"] == ["item:P000777"] and out["complete"] is False


def test_without_settings_the_question_adds_nothing(proj):
    out = B.brief(V, "What about P000777 and group:1717?", "answer", 0)
    assert "named_in_question" not in out and out["complete"] is True


def test_the_budget_counts_the_must_show_marker(proj):
    full = B.brief(V, "q", "answer", 20000)
    at = B.brief(V, "q", "answer", full["reply_tokens"])                 # the whole reply, must-show markers and metadata included
    assert at["left_out"] == {"finished": 1} and fits(at) and keys(at) == keys(full)
    need = at["reply_tokens"]                                             # same number of digits in max_tokens from here on
    under = B.brief(V, "q", "answer", need - 1)
    assert fits(under) and len(under["facts"]) < len(full["facts"]) and under["reply_tokens"] <= need - 1


def test_notes_on_one_mail_are_one_source():
    a = {"node_id": 1, "sources": [{"kind": "email", "ref": "<m@x>", "note": "quote"}]}
    b = {"node_id": 2, "sources": [{"kind": "email", "ref": "m@x", "note": "packing"}]}
    assert B.source_key(a) == B.source_key(b) != B.source_key({"node_id": 3, "sources": []})


def test_ids_in_reads_configured_refs_and_ids_and_skips_ids_inside_other_refs(ids):
    assert B.ids_in("project:acme-P000777 and group:12") == ["group:12", "project:acme-p000777"]
    assert B.ids_in("group:1468, also P000001; item:p000002") == ["group:1468", "item:P000001", "item:P000002"]
    assert B.ids_in("We grouped 3 lamps, ticket:4") == []


def test_shared_types_come_from_the_settings(store, ids, monkeypatch):
    go(add("a", "Alpha note on P000001."), add("b", "Beta note."), add("c", "Foam wrapping for every lamp carton, P000001.", entity=W), *FILLER)
    n = {r: db.connect().execute("SELECT id FROM kg.node WHERE ref=%s", (r,)).fetchone()["id"] for r in (f"{V}/a", f"{V}/b", f"{W}/c")}
    B.brief(V, "foam wrapping lamp carton", "answer", 30, profile="neighbours", info=(i := {}))
    assert i["scores"][n[f"{V}/a"]] > i["scores"][n[f"{V}/b"]] == i["D"][n[f"{V}/b"]]                   # a shares item P000001 with c
    from cairn import settings
    monkeypatch.setattr(settings, "get", lambda: settings.parse({**__import__("conftest").TEST_SETTINGS, "shared_types": []}))
    B.brief(V, "foam wrapping lamp carton", "answer", 30, profile="neighbours", info=(j := {}))
    assert j["scores"][n[f"{V}/a"]] == j["D"][n[f"{V}/a"]]                                             # no shared types: no SHARED support
