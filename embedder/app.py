"""Embedding service: explicit limits, no silent truncation, and a fingerprint of the exact setup.

  GET  /health                       {"ok", "model", "config_id", "spec"}
  POST /split {"items": [[head, text], ...]}      -> {"spans": [[[start, end], ...], ...]}  character spans that fit the model
  POST /embed {"texts": [...], "kind": "query"|"passage"}  -> {"model", "config_id", "dim", "vectors", "tokens"}

/embed answers 422 when a passage is longer than the model reads. A query is cut to the limit and reported in "cut".
config_id hashes the model and tokenizer files and every setting that changes a vector, so vectors made by a
different setup can never be mixed.
"""
import bisect
import hashlib
import json
import os

import numpy as np
import onnxruntime as ort
import uvicorn
from huggingface_hub import hf_hub_download
from starlette.applications import Starlette
from starlette.concurrency import run_in_threadpool
from starlette.responses import JSONResponse
from starlette.routing import Route
from tokenizers import Tokenizer

# repo, pinned revision, onnx file, pooling, query prefix, passage prefix
MODELS = {
    "e5-small": ("intfloat/multilingual-e5-small", "614241f622f53c4eeff9890bdc4f31cfecc418b3", "onnx/model.onnx", "mean", "query: ", "passage: "),
    "e5-small-int8": ("Xenova/multilingual-e5-small", "761b726dd34fb83930e26aab4e9ac3899aa1fa78", "onnx/model_quantized.onnx", "mean", "query: ", "passage: "),
    "granite-107m": ("ibm-granite/granite-embedding-107m-multilingual", "d6cffd338414d6a1c1f5decfad5fec62eebc90d5", "model.onnx", "cls", "", ""),
    "bge-small-en": ("BAAI/bge-small-en-v1.5", "5c38ec7c405ec4b44b94cc5a9bb96e735b38267a", "onnx/model.onnx", "cls",
                     "Represent this sentence for searching relevant passages: ", ""),
}
SPLITTER = "1: contiguous windows, cut at a paragraph, line, sentence or word"  # part of config_id: change it when split() changes


class Model:
    def __init__(self, name: str, threads: int = 2, max_tokens: int = 512, cache: str | None = None):
        repo, rev, file, self.pooling, self.qp, self.pp = MODELS[name]
        self.name, self.max = name, max_tokens
        paths = [hf_hub_download(repo, f, revision=rev, cache_dir=cache) for f in (file, "tokenizer.json")]
        self.tok = Tokenizer.from_file(paths[1]); self.tok.no_truncation(); self.tok.no_padding()
        so = ort.SessionOptions(); so.intra_op_num_threads = threads; so.inter_op_num_threads = 1
        so.enable_cpu_mem_arena = False  # otherwise one long batch keeps its peak memory for ever
        self.s = ort.InferenceSession(paths[0], so, providers=["CPUExecutionProvider"])
        self.inputs = {i.name for i in self.s.get_inputs()}
        self.pad = self.tok.token_to_id("<pad>") if self.tok.token_to_id("<pad>") is not None else (self.tok.token_to_id("[PAD]") or 0)
        sha = [hashlib.sha256(open(p, "rb").read()).hexdigest()[:16] for p in paths]
        self.spec = {"model": repo, "revision": rev, "file": file, "model_sha": sha[0], "tokenizer_sha": sha[1], "pooling": self.pooling,
                     "query_prefix": self.qp, "passage_prefix": self.pp, "max_tokens": max_tokens, "normalize": True, "splitter": SPLITTER}
        self.config_id = f"{name}-{hashlib.sha256(json.dumps(self.spec, sort_keys=True).encode()).hexdigest()[:12]}"

    def count(self, text: str) -> int:
        return len(self.tok.encode(text).ids)

    def split(self, head: str, text: str) -> list[list[int]]:
        """Spans of text that fit the limit together with prefix + head. One span when everything fits."""
        if self.count(self.pp + head + text) <= self.max:
            return [[0, len(text)]]
        room = self.max - self.count(self.pp + head) - 2
        if room < 64:
            raise ValueError("title is too long to embed")
        off = [o for o in self.tok.encode(text, add_special_tokens=False).offsets if o[1] > o[0]]
        stops = [o[1] for o in off]
        spans, start = [], 0
        while start < len(text):
            i = bisect.bisect_right(stops, start)  # first token that ends after the last cut
            j = min(i + room, len(off))
            end = len(text) if j >= len(off) else stops[j - 1]
            if j < len(off):  # prefer to stop at a paragraph, line, sentence or word end in the second half of the window
                half = off[(i + j) // 2][0]
                for sep in ("\n\n", "\n", ". ", "; ", " "):
                    cut = text.rfind(sep, half, end)
                    if cut > half:
                        end = cut + len(sep); break
            while end - start > 1 and self.count(self.pp + head + text[start:end]) > self.max:  # tokens at a cut can differ from the full text's
                end -= max(1, (end - start) // 20)
            end = max(end, start + 1)  # always moves forward
            spans.append([start, end]); start = end
        return spans

    def embed(self, texts: list[str], kind: str, batch: int = 4):
        enc = [self.tok.encode((self.qp if kind == "query" else self.pp) + t).ids for t in texts]
        tokens, cut = [len(e) for e in enc], []
        for i, e in enumerate(enc):
            if len(e) > self.max:
                if kind != "query":
                    raise ValueError(f"text {i} has {len(e)} tokens; the limit is {self.max}. Use /split first")
                enc[i] = e[:self.max - 1] + e[-1:]; cut.append(i)
        out = np.zeros((len(enc), 384), np.float32)
        order = sorted(range(len(enc)), key=lambda i: len(enc[i]))  # similar lengths together, so little padding
        for k in range(0, len(order), batch):
            ix = order[k:k + batch]; n = max(len(enc[i]) for i in ix)
            ids = np.full((len(ix), n), self.pad, np.int64); mask = np.zeros((len(ix), n), np.int64)
            for r, i in enumerate(ix):
                ids[r, :len(enc[i])] = enc[i]; mask[r, :len(enc[i])] = 1
            feed = {"input_ids": ids, "attention_mask": mask, "token_type_ids": np.zeros_like(ids)}
            h = self.s.run(None, {k2: v for k2, v in feed.items() if k2 in self.inputs})[0]
            v = h[:, 0] if self.pooling == "cls" else (h * mask[..., None]).sum(1) / mask.sum(1, keepdims=True)
            out[ix] = v / np.linalg.norm(v, axis=1, keepdims=True)
        return out, tokens, cut


def build_app(m: Model) -> Starlette:
    async def health(_):
        return JSONResponse({"ok": True, "model": m.name, "config_id": m.config_id, "spec": m.spec})

    async def split(request):
        items = (await request.json()).get("items", [])
        try:
            return JSONResponse({"config_id": m.config_id, "spans": await run_in_threadpool(lambda: [m.split(h, t) for h, t in items])})
        except ValueError as e:
            return JSONResponse({"error": str(e)}, status_code=422)

    async def embed(request):
        b = await request.json(); texts = [str(t) for t in b.get("texts", [])]
        if not texts or len(texts) > 256:
            return JSONResponse({"error": "1 to 256 texts required"}, status_code=400)
        try:
            v, tokens, cut = await run_in_threadpool(m.embed, texts, b.get("kind", "passage"))
        except ValueError as e:
            return JSONResponse({"error": str(e)}, status_code=422)
        return JSONResponse({"model": m.name, "config_id": m.config_id, "dim": 384, "vectors": v.tolist(), "tokens": tokens, "cut": cut})

    return Starlette(routes=[Route("/health", health), Route("/split", split, methods=["POST"]), Route("/embed", embed, methods=["POST"])])


if __name__ == "__main__":
    e = os.environ.get
    uvicorn.run(build_app(Model(e("CAIRN_EMBED_MODEL", "granite-107m"), int(e("CAIRN_EMBED_THREADS", "2")), int(e("CAIRN_EMBED_MAX_TOKENS", "512")))),
                host=e("CAIRN_EMBED_BIND", "0.0.0.0"), port=int(e("CAIRN_EMBED_PORT", "8791")))
