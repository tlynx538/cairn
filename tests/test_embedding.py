"""The real tokenizer, splitter and model (skipped when the model is not in the local cache)."""
import os
import random
import sys

import pytest

os.environ.setdefault("HF_HUB_OFFLINE", "1")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "embedder"))


@pytest.fixture(scope="module", params=["e5-small", "granite-107m"])
def m(request):
    pytest.importorskip("onnxruntime"); import app
    try:
        return app.Model(request.param, 2)
    except Exception as e:
        pytest.skip(f"model not cached: {type(e).__name__}")


def texts():
    r = random.Random(3); w = "kite café 凧 ABC-4821 12.5 {\"id\":1234,\"url\":\"https://x.example/a_b\"} \n\n \t … 🪑 pièce; end.".split(" ")
    yield from ("", " ", "short", "x" * 9000, "凧" * 3000, "\n" * 5000, "🪑" * 2000, "á" * 3000, '{"k":"' + "0123456789abcdef" * 900 + '"}')
    for n in (600, 5000):
        yield "".join(r.choice(w) + r.choice(["", " ", "\n"]) for _ in range(n))


@pytest.mark.timeout(120)
def test_split_loses_nothing_and_fits(m):
    for t in texts():
        sp = m.split("org:acme status: ", t)
        assert "".join(t[a:b] for a, b in sp) == t and all(b > a for a, b in sp) or not t
        assert max(m.count(m.pp + "org:acme status: " + t[a:b]) for a, b in sp) <= 512


def test_no_silent_truncation(m):
    with pytest.raises(ValueError, match="limit is 512"):
        m.embed(["kite " * 2000], "passage")
    assert m.embed(["kite " * 2000], "query")[2] == [0]  # a query is cut, and says so


def test_long_text_is_read_to_the_end(m):
    a = "kites and bridges. " * 80; v, n, _ = m.embed([a, a + "The warranty is twelve years."], "passage")
    assert n[0] > 128 and float(v[0] @ v[1]) < 0.9999  # a model that stops at 128 tokens cannot tell these apart


def test_batching_does_not_change_vectors(m):
    t = ["a kite", "una cometa de papel " * 30, "x"]; a, b = m.embed(t, "passage", 1)[0], m.embed(t, "passage", 3)[0]
    assert abs(a - b).max() < 1e-4


def test_languages(m):
    v = m.embed(["Who has to review this?", "¿Quién tiene que revisar esto?", "Quem precisa revisar isto?", "The library closes for holidays in February."], "query")[0]
    assert min(v[0] @ v[1], v[0] @ v[2]) > v[0] @ v[3]
