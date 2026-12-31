"""Identifier links (APPLIES_TO, origin rule:idlink), kept by the server from the ids the settings define; a person's links are never touched.
Settings here: tests/conftest.py TEST_SETTINGS (parts "P" + six digits; explicit project:, item:, group: and person: refs)."""
import pytest

from cairn import db, graph, linking, retrieval, scope, settings

V = "project:lk"


@pytest.fixture(autouse=True)
def _ids(ids):
    return ids


@pytest.mark.parametrize("text,data,want", [
    ("HD photos for P001995 and P002357", None, ["item:P001995", "item:P002357"]),
    ("range P001001-P001022 only ends", None, ["item:P001001", "item:P001022"]),       # never expanded
    ("see group:1717 and item:P002357 and project:Halden", None, ["group:1717", "item:P002357", "project:halden"]),
    ("", {"items": ["P000007"], "note": {"g": "group:999"}}, ["group:999", "item:P000007"]),
    # negatives: inside longer tokens, data keys, other types, numbers alone
    ("XP001995 P0019951 P12345 P-001995", None, []),
    ("1468 items, MOQ 200, 50 days, XYZ-2627, ticket:9", None, []),
    ("", {"P001995": 1, "group 1468": 2, "n": 1468}, []),
    ("our own project:lk is not linked", None, []),
    ("_P000123_suffix P１２３４５６ éP000123 project:acmé project:acme\u0301 P000123\u0301 project:zz", None, ["project:zz"]),
    ("project:acme-P000123 and project:acme_ and see project:zeta.", None, ["project:acme-p000123", "project:acme_", "project:zeta"]),
])
def test_targets(text, data, want):
    assert linking.targets(text, data, V) == want


def test_without_settings_nothing_is_linked(monkeypatch):
    monkeypatch.setattr(settings, "get", lambda: settings.Settings())
    assert linking.targets("P000001 project:x group:1", {"a": "P000002"}, V) == []


def test_settings_are_checked():
    with pytest.raises(graph.Invalid, match="unknown settings"):
        settings.parse({"identifers": []})
    with pytest.raises(graph.Invalid, match="names a group"):
        settings.parse({"identifiers": [{"pattern": "A[0-9]+", "entity": "a:{1}"}]})
    with pytest.raises(graph.Invalid, match="c0 < c1"):
        settings.parse({"brief": {"c0": "0.7", "c1": "0.6"}})
    with pytest.raises(graph.Invalid, match="not an entity type"):
        settings.parse({"link_types": ["Project"]})
    cfg = settings.parse({"identifiers": [{"pattern": "T-([0-9]+)", "entity": "ticket:{1}"}]})
    assert cfg.shared_types == ("ticket",) and linking.targets("fixes T-12 and T-x/9", None, None, cfg) == ["ticket:12"]
    cfg = settings.parse({"identifiers": [{"pattern": "[a-z]+/[0-9]+", "entity": "path:{0}"}]})
    assert linking.targets("see src/12", None, None, cfg) == []                                          # a "/" can never be in an entity


def edges(src=None, all_=False):
    q = """SELECT s.ref src, d.ref dst, e.origin, e.opened_by, e.closed_by FROM kg.edge e JOIN kg.node s ON s.id=e.src JOIN kg.node d ON d.id=e.dst
           WHERE e.rel='APPLIES_TO' AND s.kind='fact' AND (%s::text IS NULL OR s.ref=%s)""" + ("" if all_ else " AND e.closed_by IS NULL") + " ORDER BY e.id"
    return [(r["src"].rsplit("/", 1)[1], r["dst"], r["origin"]) + ((r["closed_by"],) if all_ else ()) for r in db.connect().execute(q, (src, src))]


def ver(k):
    return db.connect().execute("SELECT f.event_id FROM kg.fact f JOIN kg.node n ON n.id=f.node_id WHERE n.ref=%s", (f"{V}/{k}",)).fetchone()["event_id"]


def go(*ops):
    return graph.commit(list(ops), "lk")


def test_filing_links_and_a_revision_relinks_without_touching_manual_links(store):
    go({"op": "assert", "entity": V, "key": "ask.img", "type": "action", "value": "Photos for P000001 and group:1468"})
    assert edges() == [("ask.img", "group:1468", "rule:idlink"), ("ask.img", "item:P000001", "rule:idlink")]
    go({"op": "link", "src": f"fact:{V}/ask.img", "rel": "APPLIES_TO", "dst": "entity:item:P000009"},      # a person's link
       {"op": "link", "src": f"fact:{V}/ask.img", "rel": "APPLIES_TO", "dst": "entity:group:1468"})         # promotes the rule link
    promo = db.connect().execute("SELECT delta FROM kg.change WHERE delta ? 'origin'").fetchall()
    assert [p["delta"] for p in promo] == [{"origin": ["rule:idlink", "manual"]}]
    go({"op": "revise", "fact": f"{V}/ask.img", "value": "Photos for P000002 only", "expected_version": ver("ask.img")})
    assert sorted(edges()) == [("ask.img", "group:1468", "manual"), ("ask.img", "item:P000002", "rule:idlink"), ("ask.img", "item:P000009", "manual")]
    go({"op": "revise", "fact": f"{V}/ask.img", "value": "Photos for P000002 only", "data": {"items": ["P000003"]},
        "expected_version": ver("ask.img")})                                                                  # data only
    assert ("ask.img", "item:P000003", "rule:idlink") in edges()
    closed = [e for e in edges(all_=True) if e[3]]
    assert closed == [("ask.img", "item:P000001", "rule:idlink", closed[0][3])]                            # history: closed, kept
    assert not {k: v for k, v in retrieval.check_consistency().items() if v and k != "texts_waiting_for_index"}


def test_set_verify_retract_and_late_news_do_not_relink(store):
    go({"op": "assert", "entity": V, "key": "terms", "value": "Prices for P000001", "occurred_at": "2026-01-05T00:00:00Z"})
    n = len(edges())
    go({"op": "set", "fact": f"{V}/terms", "topic": "pricing", "expected_version": ver("terms")})
    go({"op": "verify", "fact": f"{V}/terms", "sources": [{"kind": "email", "ref": "m@x"}], "expected_version": ver("terms")})
    go({"op": "revise", "fact": f"{V}/terms", "value": "Older prices for P000099", "occurred_at": "2026-01-01T00:00:00Z", "expected_version": ver("terms")})
    assert len(edges()) == n and not [e for e in edges() if "P000099" in e[1]]                               # the late archive is not linked


def test_backfill_is_one_event_idempotent_and_undoable(store, monkeypatch):
    real = graph.Tx.relink
    graph.Tx.relink = lambda self, node_id, undo=False: 0                                                    # facts filed before linking existed
    try:
        go({"op": "assert", "entity": V, "key": "a", "value": "P000001"}, {"op": "assert", "entity": V, "key": "b", "value": "group:1452 and group:1453"},
           {"op": "assert", "entity": "project:other", "key": "c", "value": "P000001"})
    finally:
        graph.Tx.relink = real
    events = lambda: db.connect().execute("SELECT count(*) n FROM kg.event").fetchone()["n"]
    before = events()
    assert graph.relink_all(apply=False) == {"event_id": None, "changes": 4, "applied": False} and events() == before
    assert graph.relink_all(V)["changes"] == 3 and graph.relink_all()["changes"] == 1
    assert graph.relink_all() is None and events() == before + 2                                             # nothing left: no event
    assert [s.candidates[0]["key"] for s in [scope.read(["group:1453"])]] == ["b"]                           # the scope finds it
    go({"op": "link", "src": f"fact:{V}/a", "rel": "APPLIES_TO", "dst": "entity:project:x"})                  # manual: survives undo
    assert graph.relink_all(undo=True)["changes"] == 4 and edges() == [("a", "project:x", "manual")]
    assert graph.relink_all()["changes"] == 4                                                                # closed rule links come back
    assert graph.relink_all("project:other", undo=True)["changes"] == 1 and len(edges()) == 4                 # undo stays in its entity
    assert not {k: v for k, v in retrieval.check_consistency().items() if v and k != "texts_waiting_for_index"}


def test_computed_conclusions_retract_reassert_dated_promotion_and_item_scope(store):
    go({"op": "assert", "entity": V, "key": "dep", "type": "action", "state": "open", "value": "x"},
       {"op": "assert", "entity": V, "key": "c", "type": "conclusion", "value": "about P000005", "rule": "all_closed", "depends_on": [f"{V}/dep"]})
    assert not edges(f"{V}/c")                                                                                # computed text names no item
    go({"op": "assert", "entity": V, "key": "m", "type": "conclusion", "value": "ready for P000006"})
    go({"op": "link", "src": f"fact:{V}/m", "rel": "APPLIES_TO", "dst": "entity:item:P000007"})
    go({"op": "revise", "fact": f"{V}/m", "value": "ready", "rule": "all_closed", "expected_version": ver("m")},
       {"op": "link", "src": f"fact:{V}/m", "rel": "DEPENDS_ON", "dst": f"fact:{V}/dep"})
    assert edges(f"{V}/m") == [("m", "item:P000007", "manual")]                                             # rule mode retires rule links only
    go({"op": "assert", "entity": V, "key": "s", "type": "conclusion", "value": "for P000009"})
    go({"op": "set", "fact": f"{V}/s", "rule": "any_open", "expected_version": ver("s")})
    assert not edges(f"{V}/s")                                                                                # so does set
    with pytest.raises(graph.Invalid, match="without dates"):
        go({"op": "assert", "entity": V, "key": "p", "value": "P000008"},
           {"op": "link", "src": f"fact:{V}/p", "rel": "APPLIES_TO", "dst": "entity:item:P000008", "valid_to": "2099-01-01T00:00:00Z"})
    go({"op": "assert", "entity": V, "key": "p", "value": "P000008"})
    before = db.connect().execute("SELECT * FROM kg.event ORDER BY id").fetchall()
    changes = db.connect().execute("SELECT * FROM kg.change ORDER BY event_id, ord").fetchall()
    go({"op": "retract", "fact": f"{V}/p", "reason": "wrong", "expected_version": ver("p")})
    go({"op": "assert", "entity": V, "key": "p", "value": "P000008"})                                        # reassert keeps one rule link
    assert edges(f"{V}/p") == [("p", "item:P000008", "rule:idlink")]
    assert [s.candidates[0]["key"] for s in [scope.read(["item:P000008"])]] == ["p"]
    assert db.connect().execute("SELECT * FROM kg.event ORDER BY id LIMIT %s", (len(before),)).fetchall() == before
    assert db.connect().execute("SELECT * FROM kg.change ORDER BY event_id, ord LIMIT %s", (len(changes),)).fetchall() == changes  # history unchanged
