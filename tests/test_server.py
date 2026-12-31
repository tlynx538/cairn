"""The real server process over HTTP: keys, scopes, tools and errors. The embedding service is a small fake over HTTP."""
import json
import os
import socket
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import pytest
from conftest import FakeEmbed

from cairn import admin, db, retrieval

SERVER = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "server")
P = "project:atlas"


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0)); return s.getsockname()[1]


@pytest.fixture
def api(empty):
    fake = FakeEmbed()

    class Handler(BaseHTTPRequestHandler):
        def reply(self, body=None):
            out = json.dumps(fake(self.path, body)).encode()
            self.send_response(200); self.end_headers(); self.wfile.write(out)

        def do_GET(self):
            self.reply()

        def do_POST(self):
            self.reply(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))

        def log_message(self, *a):
            pass
    web = ThreadingHTTPServer(("127.0.0.1", 0), Handler); threading.Thread(target=web.serve_forever, daemon=True).start()
    port = free_port()
    env = {**os.environ, "PYTHONPATH": SERVER, "CAIRN_DB_DSN": db.DSN, "CAIRN_EMBED_URL": f"http://127.0.0.1:{web.server_port}", "CAIRN_BIND": "127.0.0.1", "CAIRN_PORT": str(port)}
    proc = subprocess.Popen([sys.executable, "-m", "cairn.server"], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def call(token, tool, **args):
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": tool, "arguments": args}}).encode()
        req = urllib.request.Request(f"http://127.0.0.1:{port}/mcp", data=body, headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json",
                                     "Accept": "application/json, text/event-stream", "MCP-Protocol-Version": "2025-06-18"})
        try:
            r = json.loads(urllib.request.urlopen(req, timeout=30).read())["result"]
        except urllib.error.HTTPError as e:
            return e.code
        if r.get("isError"):
            return "error: " + r["content"][0]["text"]
        s = r.get("structuredContent"); return s.get("result", s) if s is not None else json.loads(r["content"][0]["text"])
    try:
        for _ in range(120):
            assert proc.poll() is None, "the server stopped"
            try:
                if call("none", "get_state", entity="x") == 401:
                    break
            except OSError:
                time.sleep(.25)
        else:
            raise AssertionError("the server did not start")
        yield call
    finally:
        proc.terminate(); proc.wait(10); web.shutdown()


def test_the_whole_path(api):
    alice, viewer = admin.create_key("alice"), admin.create_key("viewer", read_only=True)
    assert api("wrong", "get_state", entity=P) == 401
    a = api(alice, "record", entity=P, key="deadline", value="1 March", expected_head=None, sources=[{"kind": "user", "ref": "kickoff"}])
    b = api(alice, "record", entity=P, key="deadline", value="15 March", expected_head=a["id"]); assert b["supersedes_id"] == a["id"]
    assert "conflict" in api(alice, "record", entity=P, key="deadline", value="stale", expected_head=a["id"])
    assert "scope" in api(viewer, "record", entity=P, key="x", value="y", expected_head=None)
    st = api(viewer, "get_state", entity=P, view="full"); assert [(f["value"], f["recorded_by"]) for f in st] == [("15 March", "alice")]  # the author comes from the key
    lean = api(viewer, "get_state", entity=P); assert [f["value"] for f in lean["facts"]] == ["15 March"] and "recorded_by" not in lean["facts"][0]
    assert [h["value"] for h in api(viewer, "history", entity=P, key="deadline")] == ["15 March", "1 March"]

    ops = [{"op": "assert", "entity": P, "key": "ask.access", "type": "action", "topic": "access", "waiting_on": "them", "value": "Grant access to the staging server"},
           {"op": "assert", "entity": P, "key": "ready", "type": "conclusion", "rule": "all_closed", "value": "pending", "depends_on": [f"{P}/ask.access"]},
           {"op": "episode", "task": "kickoff", "summary": "asked for access", "entities": [P, "person:sam"]}]
    c = api(alice, "commit_task", ops=ops, task="t-1", idempotency_key="k1")
    assert api(alice, "commit_task", ops=ops, task="t-1", idempotency_key="k1")["replayed"] and "scope" in api(viewer, "commit_task", ops=ops)
    f = api(viewer, "find_facts", type="action", state="open", waiting_on="them"); assert f["total"] == 1 and f["complete"]
    r = api(alice, "commit_task", ops=[{"op": "set", "fact": f"{P}/ask.access", "expected_version": f["results"][0]["version"], "state": "done", "sources": [{"kind": "email", "ref": "<m3@example.com>"}]}])
    assert r["affected"] == [{"fact": f"{P}/ready", "truth": "recorded"}]
    rel = {(x["src"], x["rel"]) for x in api(viewer, "context", ref=f"{P}/ask.access", depth=2)["relationships"]}
    assert {("evidence:email:m3@example.com", "RESOLVES"), (f"fact:{P}/ready", "DEPENDS_ON")} <= rel
    assert {s["ref"]: s["state"] for s in api(viewer, "state_at", entity=P, at_event=c["event_id"])}[f"{P}/ask.access"] == "open"
    assert len(api(viewer, "task_outcome", task="t-1")["events"]) == 1 and api(viewer, "check_sources", refs=["m3@example.com", "no@x"])["unknown"] == ["no@x"]
    assert "invalid" in api(alice, "commit_task", ops=[{"op": "explode"}])
    lost = api(alice, "commit_task", ops=[{"op": "set", "fact": f"{P}/deadline", "expected_version": 2, "value": "lost"}])
    assert "use revise to change text" in lost and "Nothing was written" in lost

    d = api(alice, "add_document", title="Notes", content="A long note about lanterns", entity=P); assert api(viewer, "get_document", ref=d["ref"])["content"] == "A long note about lanterns"
    for _ in range(50):  # a new store builds its own index, without a command
        s = api(viewer, "search", query="lanterns")
        if s and "meaning" in s[0]["matched"]:
            break
        time.sleep(1)
    assert "meaning" in s[0]["matched"]
    admin.revoke("alice"); assert api(alice, "get_state", entity=P) == 401
    assert not any(v for k, v in retrieval.check_consistency().items() if k != "texts_waiting_for_index")


def test_monitoring_role_sees_numbers_only(store, monkeypatch):
    import psycopg

    from cairn import graph
    monkeypatch.setenv("CAIRN_MONITOR_PASSWORD", "it's")
    graph.commit([{"op": "assert", "entity": "project:secretname", "key": "ask", "type": "action", "waiting_on": "secretperson", "value": "confidential"}], "u", task="secrettask")
    db.log_call("u", "search", 5, False, "conflict: project:secretname"); db.ensure_monitor_role(); db.ensure_monitor_role()
    with db.connect() as c:
        c.autocommit = True; c.execute("SET ROLE cairn_monitor")
        views = [r["v"] for r in c.execute("SELECT viewname AS v FROM pg_views WHERE schemaname='mon'")]; assert len(views) >= 8
        for v in views:
            assert not any(w in str(c.execute(f"SELECT * FROM mon.{v}").fetchall()) for w in ("secret", "confidential")), v
        for t in ("facts", "kg.fact", "kg.node", "episodes", "api_keys", "tool_calls"):
            with pytest.raises(psycopg.errors.InsufficientPrivilege):
                c.execute(f"SELECT * FROM {t}")


def test_dashboard_queries_run_as_the_monitoring_role(store, monkeypatch):
    import re
    monkeypatch.setenv("CAIRN_MONITOR_PASSWORD", "x"); db.ensure_monitor_role()
    with open(os.path.join(os.path.dirname(SERVER), "ops", "grafana", "cairn-dashboard.json")) as f:
        sql = [t["rawSql"] for p in json.load(f)["panels"] for t in p.get("targets", [])]
    with db.connect() as c:
        c.autocommit = True; c.execute("SET ROLE cairn_monitor")
        for q in sql:
            q = re.sub(r"\$__timeFilter\((\w+)\)", r"\1 > now() - interval '7 days'", q); q = re.sub(r"\$__timeGroupAlias\((\w+), \$__interval\)", r"date_trunc('hour', \1) AS time", q)
            assert "$__" not in q; c.execute(q)
    assert len(sql) > 35


def test_the_vocabulary_belongs_to_the_installation(store, tmp_path, monkeypatch):
    """Invented types, keys, topics, parties and source kinds work everywhere, and assistants are told about them."""
    from cairn import graph, server
    f = tmp_path / "v.md"; f.write_text("VOCABULARY\n- Entities: volcano:<name>.\n"); monkeypatch.setenv("CAIRN_VOCABULARY", str(f)); assert "volcano:<name>" in server.vocabulary()
    monkeypatch.delenv("CAIRN_VOCABULARY"); assert "list_entities" in server.vocabulary() and server.vocabulary() in server.INSTRUCTIONS
    graph.commit([{"op": "assert", "entity": "volcano:mount-fable", "key": "gauge.north", "type": "action", "waiting_on": "Ranger", "topic": "Lava", "value": "Replace the gauge", "sources": [{"kind": "radio", "ref": "ch4"}]},
                  {"op": "evidence", "kind": "radio", "ref": "ch5", "responds_to": "ch4"}], "u")
    assert retrieval.find_facts({"waiting_on": "ranger", "topic": "lava", "source": "radio:ch4"})["total"] == 1
    assert retrieval.check_sources(["radio:ch4", "radio:ch5", "radio:ch6", "ch4"]) == {"known": ["radio:ch4", "radio:ch5"], "unknown": ["radio:ch6", "ch4"]}
    assert {"src": "evidence:radio:ch5", "rel": "RESPONDS_TO", "dst": "evidence:radio:ch4"} in retrieval.context("evidence:radio:ch5")["relationships"]
    assert retrieval.named_entity(db.connect(), "what about mount fable?") == "volcano:mount-fable"


def test_a_wrong_operation_is_not_counted_as_a_conflict(store):
    from cairn import graph
    add = {"op": "assert", "entity": P, "key": "k", "value": "v"}; graph.commit([add], "u")
    for op in (add, {"op": "revise", "fact": f"{P}/k", "expected_version": 99, "value": "w"}):
        with pytest.raises(db.Conflict) as e:
            graph.commit([op], "u")
        db.log_call("u", "commit_task", 1, False, f"ToolError: conflict: {e.value}")
    db.log_call("u", "commit_task", 1, False, f"ToolError: conflict: head of {P}/k is 7, not None; re-read with get_state/history and retry")
    with db.connect() as c:
        assert [r["error_type"] for r in c.execute("SELECT error_type FROM mon.calls ORDER BY called_at")] == ["fact exists, use revise", "conflict", "fact exists, use revise"]
