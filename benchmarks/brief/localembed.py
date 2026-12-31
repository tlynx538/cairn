"""Cairn's embedding service (embedder/app.py) in-process, with the service's HTTP contract, so a throwaway store and the calibration use
the same vectors as a running installation without a container. Patch cairn.vectors._call with an instance.
Needs the embedder's own dependencies (onnxruntime, tokenizers, huggingface_hub, numpy) and downloads the model on first use."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "embedder"))


class Local:
    def __init__(self, name=None):
        import app
        self.m = app.Model(name or os.environ.get("CAIRN_EMBED_MODEL", "granite-107m"), 2)

    def __call__(self, path, body=None, timeout=None):
        m = self.m
        if path == "/health":
            return {"config_id": m.config_id, "spec": m.spec}
        if path == "/split":
            return {"config_id": m.config_id, "spans": [m.split(h, t) for h, t in body["items"]]}
        v, tokens, cut = m.embed([str(t) for t in body["texts"]], body.get("kind", "passage"))
        return {"config_id": m.config_id, "vectors": v.tolist(), "tokens": tokens, "cut": cut}

    def cos_best(self, query: str, head: str, text: str) -> float:
        """Cosine of the query with the best passage of a text, split as the store splits it."""
        q = self.m.embed([query], "query")[0][0]
        spans = self.m.split(head, text)
        v = self.m.embed([head + text[a:b] for a, b in spans], "passage")[0]
        return float(max(v @ q))


class Fake:
    """Bag-of-words vectors, as in tests/conftest.py: for a smoke run of the benchmark without the model. Says nothing about quality."""
    config_id = "fake-1"

    def __call__(self, path, body=None, timeout=None):
        import hashlib, math
        if path == "/health":
            return {"config_id": self.config_id, "spec": {"fake": True}}
        if path == "/split":
            return {"config_id": self.config_id, "spans": [[[i, min(i + 400, len(t))] for i in range(0, max(1, len(t)), 400)] for _, t in body["items"]]}
        out = []
        for t in body["texts"]:
            v = [0.0] * 384
            for w in str(t).lower().replace(":", " ").split():
                v[int(hashlib.md5(w.encode()).hexdigest(), 16) % 384] += 1
            n = math.sqrt(sum(x * x for x in v)) or 1
            out.append([x / n for x in v])
        return {"config_id": self.config_id, "vectors": out, "tokens": [len(str(t).split()) for t in body["texts"]]}
