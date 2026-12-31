"""A throwaway PostgreSQL + pgvector database for every test. Set CAIRN_TEST_PG='host=... port=... user=...' to a superuser login on an
ISOLATED server; a new database is created and dropped per test. The embedding service is a deterministic fake unless
a test says otherwise (tests/test_embedding.py runs the real splitter when the model is cached)."""
import hashlib
import math
import os
import sys
import uuid

import psycopg
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "server"))
from cairn import db, settings, vectors  # noqa: E402

PG = os.environ.get("CAIRN_TEST_PG")
os.environ["CAIRN_OBSERVATION_SOURCE"] = "generated_test"  # every observation a test produces is labelled as such (learn.py provenance)
# Identifier settings for tests that need them (fixture `ids`): parts are "P" and six digits; explicit refs of these types link.
TEST_SETTINGS = {"link_types": ["project", "item", "group", "person"], "identifiers": [{"pattern": "P[0-9]{6}", "entity": "item:{0}"}],
                 "shared_types": ["item", "group"]}


class FakeEmbed:
    """Bag-of-words vectors; splits every 400 characters. Counts calls, and can be switched off or to another setup."""
    def __init__(self):
        self.up, self.config_id, self.texts = True, "fake-1", 0

    def __call__(self, path, body=None, timeout=None):
        if not self.up:
            raise vectors.Unavailable("down")
        if path == "/health":
            return {"config_id": self.config_id, "spec": {"fake": True}}
        if path == "/split":
            return {"config_id": self.config_id, "spans": [[[i, min(i + 400, len(t))] for i in range(0, max(1, len(t)), 400)] for _, t in body["items"]]}
        if body["kind"] == "passage":
            self.texts += len(body["texts"])
        return {"config_id": self.config_id, "vectors": [self.vec(t) for t in body["texts"]], "tokens": [len(t.split()) for t in body["texts"]]}

    @staticmethod
    def vec(t):
        v = [0.0] * 384
        for w in t.lower().replace(":", " ").split():
            v[int(hashlib.md5(w.encode()).hexdigest(), 16) % 384] += 1
        n = math.sqrt(sum(x * x for x in v)) or 1
        return [x / n for x in v]


@pytest.fixture
def ids(monkeypatch):
    cfg = settings.parse(TEST_SETTINGS); monkeypatch.setattr(settings, "get", lambda: cfg); return cfg


@pytest.fixture
def embed(monkeypatch):
    f = FakeEmbed(); monkeypatch.setattr(vectors, "_call", f); return f


@pytest.fixture
def empty(monkeypatch, embed):
    if not PG:
        pytest.skip("CAIRN_TEST_PG is not set")
    name = f"t_{uuid.uuid4().hex[:12]}"
    with psycopg.connect(f"{PG} dbname=postgres", autocommit=True) as a:
        a.execute(f"CREATE DATABASE {name}")
    monkeypatch.setattr(db, "DSN", f"{PG} dbname={name}")
    yield name
    with psycopg.connect(f"{PG} dbname=postgres", autocommit=True) as a:
        a.execute(f"DROP DATABASE IF EXISTS {name} WITH (FORCE)")


@pytest.fixture
def store(empty, embed):
    db.migrate(); vectors.activate(vectors.reindex()["config_id"])
    yield
    from cairn import retrieval
    bad = {k: v for k, v in retrieval.check_consistency().items() if v and k != "texts_waiting_for_index"}
    assert not bad, f"history and current state disagree after the test: {bad}"
