"""c0 and c1 for V = clip01((cos - c0) / (c1 - c0)): the median cosine of unrelated and of matching question/fact pairs in a DEVELOPMENT
set, with the embedding model you run. Never calibrate on the questions you evaluate with.

usage: python -I calibrate.py <pairs.json> <out.json>
pairs.json: {"pairs": [{"question": "...", "text": "entity key: fact text", "label": 1 | 0}, ...]}   (1: the fact answers it, 0: unrelated)
The fictional cases below are added to yours. Put the result in the settings file (settings.py: brief.c0, brief.c1).
Needs the embedder's dependencies (see localembed.py).
"""
import json
import statistics
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from localembed import Local  # noqa: E402

# fictional: (question, fact text, label, case)
SYNTHETIC = [
    ("How is the equipment protected during shipping?", "packing: each unit is wrapped in foam, two per carton.", 1, "paraphrase"),
    ("What does it cost per unit?", "terms: USD 42 per piece, valid until March.", 1, "paraphrase"),
    ("When will it be ready?", "lead_time: production takes 45 days after the order.", 1, "paraphrase"),
    ("Who should we write to?", "contact: Mia Chen, sales, mia@example.test.", 1, "paraphrase"),
    ("Have the photos for ZX-4410 arrived?", "ask.photos: asked for photos of ZX-4410 at 2000 px or more.", 1, "identifier"),
    ("Which box size does QK-118/2 use?", "packing: QK-118/2 ships in a 60x45x30 cm box, 2 per box.", 1, "identifier"),
    ("What is the payment term?", "lead_time: production takes 45 days after the order.", 0, "missing"),
    ("Is there a safety certificate?", "packing: each unit is wrapped in foam, two per carton.", 0, "missing"),
    ("How is the equipment protected during shipping?", "contact: Mia Chen, sales, mia@example.test.", 0, "unrelated"),
    ("What does it cost per unit?", "ask.photos: asked for photos of ZX-4410 at 2000 px or more.", 0, "unrelated"),
]


def main(pfile, ofile):
    m, pairs = Local(), []
    mine = json.load(open(pfile))["pairs"] if pfile != "-" else []
    for i, p in enumerate(mine):
        pairs.append({"q": f"D{i}", "label": int(p["label"]), "case": "development", "cos": m.cos_best(p["question"], "", p["text"])})
    for i, (q, text, label, case) in enumerate(SYNTHETIC):
        pairs.append({"q": f"S{i}", "label": label, "case": case, "cos": m.cos_best(q, "", text)})
    pos = [p["cos"] for p in pairs if p["label"] == 1]
    neg = [p["cos"] for p in pairs if p["label"] == 0]
    c0, c1 = statistics.median(neg), statistics.median(pos)
    if not c0 < c1:
        raise SystemExit(f"matching pairs are not more similar than unrelated ones (c0 {c0:.4f}, c1 {c1:.4f}): check the labels")
    out = {"embedding": {"config_id": m.m.config_id, "spec": m.m.spec},
           "method": "c0 = median cosine of unrelated pairs, c1 = median cosine of matching pairs (development set only)",
           "c0": round(c0, 4), "c1": round(c1, 4), "counts": {"matching": len(pos), "unrelated": len(neg)},
           "spread": {"matching": [round(min(pos), 4), round(max(pos), 4)], "unrelated": [round(min(neg), 4), round(max(neg), 4)]},
           "pairs": pairs}
    json.dump(out, open(ofile, "w"), indent=1)
    print(json.dumps({k: out[k] for k in ("c0", "c1", "counts", "spread")}))


if __name__ == "__main__":
    main(*sys.argv[1:3])
