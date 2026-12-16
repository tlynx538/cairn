"""Validity dates, three-valued rules, complete paging, exact entity scope."""
import datetime as dt
import threading

import pytest

from cairn import db, graph, retrieval, vectors
from cairn.graph import Invalid
from test_graph import A, facts, ver

MAIL = [{"kind": "email", "ref": "m1@x"}]


def at(ms):
    return (dt.datetime.now(dt.timezone.utc) + dt.timedelta(milliseconds=ms)).isoformat()


def wait(ms):
    threading.Event().wait(ms / 1000)


def go(*ops):
    return graph.commit(list(ops), "u")


def add(key, value="v", **kw):
    return {"op": "assert", "entity": A, "key": key, "value": value, **kw}


def ref(k):
    return k if ":" in k else f"fact:{A}/{k}"


def link(a, b, rel="DEPENDS_ON", **kw):
    return {"op": "link", "src": ref(a), "rel": rel, "dst": ref(b), **kw}


def act(k, state="open", **kw):
    return add(k, type="action", state=state, **kw)


def rule(k, r, *deps):
    return add(k, "pending", type="conclusion", rule=r, depends_on=[f"{A}/{d}" for d in deps])


def res(k):
    f = facts()[k]; return f["data"]["result"], f["truth"]


def op(kind, k, **kw):
    return {"op": kind, "fact": f"{A}/{k}", "expected_version": ver(k), **kw}


def consistent():
    c = retrieval.check_consistency(); c.pop("texts_waiting_for_index"); assert not any(c.values()), c


def test_future_fact_before_at_and_after_its_dates(store):
    middle = at(1100); go(add("price", "USD 12 winter", valid_from=at(700), valid_to=at(1500), sources=MAIL, topic="prices"))
    def seen():
        return ("price" in facts(), retrieval.find_facts({"topic": "prices"})["total"], any(r["title"].endswith("price") for r in retrieval.search("winter")),
                len([n for n in retrieval.context(A)["nodes"] if n["kind"] == "fact"]), len([n for n in retrieval.context("evidence:email:m1@x")["nodes"] if n["kind"] == "fact"]), len(retrieval.state_at(entity=A)))
    assert seen() == (False, 0, False, 0, 0, 0)
    assert retrieval.find_facts({"topic": "prices", "valid_at": middle})["total"] == 1      # a scheduled fact can still be found on purpose
    wait(800); assert seen() == (True, 1, True, 1, 1, 1)
    wait(800); assert seen() == (False, 0, False, 0, 0, 0)
    assert [x["op"] for e in reversed(retrieval.events()["events"]) for x in e["changes"]] == ["assert", "activate", "expire"]
    assert retrieval.find_facts({"topic": "prices", "valid_at": middle})["total"] == 1; consistent()


def test_a_future_date_cannot_hide_what_holds_now(store):
    go(add("price", "USD 10"))
    for o in (op("revise", "price", value="USD 12", valid_from=at(60000)), op("set", "price", valid_from=at(60000))):
        with pytest.raises(Invalid, match="own key"):
            go(o)
    go(add("price.2027", "USD 12", valid_from=at(60000)))
    with pytest.raises(graph.Conflict, match="it starts"):
        go(add("price.2027", "USD 13"))
    assert list(facts()) == ["price"]


def test_time_alone_changes_conclusions(store):
    """No agent writes anything after the first commit."""
    go(act("a", "done"), act("b", valid_from=at(700)), act("c"), add("basis", "terms", valid_to=at(700)), add("plan", "order", type="conclusion", depends_on=[f"{A}/basis"]),
       rule("all", "all_closed", "a"), link("all", "c", valid_from=at(700)), rule("any", "any_open", "a", "b"))
    assert res("all") == (True, "recorded") and res("any") == (None, "needs_verification") and facts()["plan"]["truth"] == "recorded"
    wait(800)
    assert retrieval.find_facts({"key": "all"})["results"][0]["data"]["result"] is False  # the first read after the date is already right
    assert res("any") == (True, "recorded") and facts()["plan"]["truth"] == "needs_verification"; consistent()


def test_links_outside_their_dates_do_nothing(store):
    go(act("a", "done"), act("b"), add("note", "x"), add("plan", "p", type="conclusion"), rule("all", "all_closed", "a"),
       link("all", "b", valid_to=at(600)), link("plan", "note", valid_from=at(60000)), link("note", "a", "RELATED_TO", valid_to=at(600)))
    assert res("all") == (False, "recorded") and retrieval.find_facts({"related_by": "RELATED_TO"})["total"] == 2
    go(op("revise", "note", value="y")); assert facts()["plan"]["truth"] == "recorded"        # the dependency has not started
    with pytest.raises(Invalid, match="cycle"):
        go(link("note", "plan"))                                                              # but it already counts against cycles
    wait(700); assert res("all") == (True, "recorded") and retrieval.find_facts({"related_by": "RELATED_TO"})["total"] == 0
    go(link("all", "b")); assert res("all") == (False, "recorded"); consistent()               # an ended link can be made again


def lose(how):
    return {"retracted": lambda: go(op("retract", "x", reason="wrong")), "contradicted": lambda: go(add("y", "opposite"), {"op": "contradict", "a": f"{A}/x", "b": f"{A}/y", "reason": "r"}),
            "expired": lambda: (go(op("set", "x", valid_to=at(300))), wait(400)), "flagged": lambda: (go(add("z", "basis"), link("x", "z")), go(op("revise", "z", value="changed")))}[how]()


@pytest.mark.parametrize("how", ["retracted", "contradicted", "expired", "flagged"])
@pytest.mark.parametrize("other,all_closed,any_open", [("done", (None, "needs_verification"), (None, "needs_verification")), ("open", (False, "recorded"), (True, "recorded"))])
@pytest.mark.parametrize("state", ["open", "done"])
def test_lost_support_is_unknown_unless_a_trusted_input_decides(store, how, other, all_closed, any_open, state):
    go(act("x", state), act("k", other), rule("all", "all_closed", "x", "k"), rule("any", "any_open", "x", "k"), add("plan", "go", type="conclusion", depends_on=[f"{A}/all"]))
    assert res("all")[0] is (state == other == "done") and res("any")[0] is ("open" in (state, other))
    lose(how); assert (res("all"), res("any")) == (all_closed, any_open) and facts()["all"]["data"]["unknown"] == [f"{A}/x"]
    if res("all")[0] is None:
        assert facts()["plan"]["truth"] == "needs_verification"                               # two levels away
    go({"op": "unlink", "src": f"fact:{A}/all", "rel": "DEPENDS_ON", "dst": f"fact:{A}/x"})     # removing the input on purpose is not lost support
    assert res("all") == (other == "done", "recorded"); consistent()


def test_unknown_recovers_after_verification(store):
    go(add("z", "basis"), act("x", "done", depends_on=[f"{A}/z"]), rule("all", "all_closed", "x"), rule("top", "all_closed", "x"), add("plan", "go", type="conclusion", depends_on=[f"{A}/all"]))
    go(op("revise", "z", value="changed")); assert res("all") == res("top") == (None, "needs_verification")
    with pytest.raises(Invalid, match="computed"):
        go(op("verify", "all", sources=MAIL))
    go(op("verify", "x", sources=MAIL)); assert res("all") == res("top") == (True, "recorded")
    assert facts()["plan"]["truth"] == "needs_verification"                                   # what a person wrote, a person confirms
    go(op("verify", "plan", sources=MAIL)); assert facts()["plan"]["truth"] == "recorded"; consistent()


def test_rule_without_inputs_is_unknown(store):
    go(rule("all", "all_closed"), rule("any", "any_open")); assert res("all") == res("any") == (None, "needs_verification")


def test_contradicted_rule_stays_contradicted(store):
    go(act("x", "done"), rule("all", "all_closed", "x"), add("y", "not ready")); go({"op": "contradict", "a": f"{A}/all", "b": f"{A}/y", "reason": "r"})
    go(op("set", "x", state="open")); assert res("all") == (False, "contradicted")
    go(op("retract", "y", reason="wrong")); assert res("all") == (False, "recorded"); consistent()


def test_paging_restarts_when_anything_changed(store):
    go(*[act(f"a{i}") for i in range(9)], act("soon", valid_to=at(900)))
    def page(cur=None):
        return retrieval.find_facts({"type": "action"}, limit=4, cursor=cur)
    p1 = page(); p2 = page(p1["next_cursor"]); assert not p2["changed_since_first_page"] and p2["next_cursor"]
    wait(1000); p3 = page(p2["next_cursor"])                                                   # only time passed
    assert p3["changed_since_first_page"] and p3["restart"] and not p3["next_cursor"] and not p3["last_page"]
    got, r = [], page()
    while True:
        got += r["results"]
        if not r["next_cursor"]:
            break
        r = page(r["next_cursor"])
    assert r["last_page"] and len(got) == r["total"] == 9


def test_entity_scope_is_exact(store):
    for e in ("org:nord", "org:nord-living"):
        db.record(e, "status", "chairs wanted", "u", None); db.add_document(f"Chairs {e}", "chairs", "u", e, "finding")
    assert {r["entity"] for r in retrieval.search("chairs", entity="org:nord")} == {"org:nord"}
    assert {r["entity"] for r in retrieval.search("chairs", entity="org:")} == {"org:nord", "org:nord-living"}
    assert len(db.list_documents("org:nord")) == 1 and len(db.list_documents("org:")) == 2
    assert len(retrieval.get_state("org:nord")) == retrieval.find_facts({"entity": "org:nord"})["total"] == 1


def test_an_episode_is_found_under_every_entity(store):
    go({"op": "episode", "task": "fair", "summary": "met makers about lanterns", "entities": ["org:one", "org:two", "org:three"]})
    for v in ("one", "two", "three"):
        assert [r["kind"] for r in retrieval.search("lanterns", entity=f"org:{v}")] == ["episode"]
        assert any(n["kind"] == "episode" for n in retrieval.context(f"org:{v}")["nodes"])
    assert not retrieval.search("lanterns", entity="org:four")


def test_the_end_of_a_very_long_document_is_indexed(store):
    text = " ".join(f"word{i}" for i in range(15000)) + " zanzibar lantern"
    db.add_document("Long", text, "u", A, "finding"); vectors.fill_pending()
    with db.connect() as c:
        r = c.execute("SELECT count(*) n, count(v.input_hash) v, max(p.end_at) e FROM kg.passage p LEFT JOIN kg.vector v USING (config_id, input_hash) WHERE p.config_id IS NOT NULL").fetchone()
    assert r["n"] == r["v"] > 300 and r["e"] == len(text)
    assert "zanzibar" in retrieval.search("zanzibar lantern")[0]["snippet"]
