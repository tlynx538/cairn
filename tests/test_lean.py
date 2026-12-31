"""Lean reads: less overhead, the same knowledge. The first tests need no database."""
import datetime as dt
import json

from cairn import db, graph, retrieval

T = dt.datetime(2026, 12, 15, 9, 12, tzinfo=dt.timezone.utc)
ROW = {"id": 7, "key": "ask.prices", "value": "Prices of 6 chairs, not the 2 tables", "data": {"items": ["P-1001"]}, "recorded_at": T, "recorded_by": "ann", "sources": [{"kind": "email", "ref": "m1"}],
       "supersedes_id": None, "type": "action", "truth": "recorded", "state": "open", "waiting_on": "project", "owner": None, "topic": "prices", "due_on": None, "valid_from": None,
       "valid_to": None, "occurred_at": None, "verified_at": None, "verified_by": None, "version": 12}


def test_lean_drops_only_overhead():
    assert retrieval.lean(ROW) == {"key": "ask.prices", "value": ROW["value"], "data": ROW["data"], "type": "action", "state": "open", "waiting_on": "project", "topic": "prices",
                                   "version": 12, "as_of": "2026-12-15"}


def test_lean_keeps_every_warning_and_limit():
    for truth in ("needs_verification", "contradicted"):
        assert retrieval.lean({**ROW, "truth": truth})["truth"] == truth
    r = retrieval.lean({**ROW, "valid_to": T, "due_on": T.date(), "owner": "bob", "verified_at": T, "occurred_at": T - dt.timedelta(days=3)})
    assert r["valid_to"] == T and r["due_on"] == T.date() and r["owner"] == "bob" and r["verified"] == "2026-12-15" and r["as_of"] == "2026-12-12"
    assert retrieval.lean({**ROW, "data": {"result": None}})["data"] == {"result": None}  # an unknown conclusion stays visible


def test_lean_page_keeps_rows_and_paging():
    page = {"results": [ROW, {**ROW, "key": "b", "state": "done"}], "total": 9, "complete": False, "next_cursor": "c", "as_of_event": 3, "entities_with_unstructured_notes": 0}
    r = retrieval.lean_page(page)
    assert [x["key"] for x in r["results"]] == ["ask.prices", "b"] and {k: r[k] for k in page if k != "results"} == {k: page[k] for k in page if k != "results"}
    assert "next_cursor" not in retrieval.lean_page({**page, "next_cursor": None}) and retrieval.lean_page({**page, "results": [{"entity": "project:a", "facts": 2}]})["results"] == [{"entity": "project:a", "facts": 2}]


def test_lean_search_shows_what_is_not_normal():
    row = {"kind": "fact", "ref_id": "7", "entity": "project:a", "title": "project:a / b", "snippet": "text", "source": {"sources": []}, "is_current": True, "created_at": T, "score": 0.1, "matched": ["words"], "truth": "recorded"}
    new, old = retrieval.lean_search([row, {**row, "is_current": False, "truth": "contradicted"}])
    assert new == {"kind": "fact", "ref_id": "7", "entity": "project:a", "title": "project:a / b", "snippet": "text", "matched": ["words"], "date": "2026-12-15"}
    assert old["is_current"] is False and old["truth"] == "contradicted"


def test_lean_state_shows_everything_unfinished(store):
    act = lambda k, **d: {"op": "assert", "entity": "project:a", "key": k, "type": "action", "waiting_on": "project", "topic": "prices", "value": f"Text of {k}", "sources": [{"kind": "email", "ref": "m1"}], **d}
    graph.commit([act("ask.a"), act("ask.b", state="done"), act("ask.c", state="cancelled"), act("stop", type="hold", waiting_on=None, topic=None),
                  {"op": "assert", "entity": "project:a", "key": "terms", "type": "attribute", "value": "net 30"}], "u")
    full, r = retrieval.get_state("project:a"), retrieval.lean_state("project:a")
    assert [f["key"] for f in r["facts"]] == ["ask.a", "stop", "terms"] and r["finished_left_out"] == 2 and len(full) == 5
    by = {f["key"]: f for f in full}
    assert all(f["value"] == by[f["key"]]["value"] and f["version"] == by[f["key"]]["version"] for f in r["facts"])
    size = lambda x: len(json.dumps(db.to_jsonable(x)))
    assert size(r) < size(full) / 2 and retrieval.lean_state("project:none") == {"entity": "project:none", "facts": []}
