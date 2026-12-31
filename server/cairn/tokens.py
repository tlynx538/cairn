"""Reference tokens: cl100k_base from the bundled BPE file (cairn/assets), offline, hash-checked.

A reference count for budgets, not the tokenizer of whichever model reads the reply (assets/NOTICE.md). Loading never touches the network:
the ranks come from the bundled file, the pattern and special tokens are tiktoken 0.12.0's cl100k_base (tests compare with tiktoken's own
definition). A missing or changed file raises; nothing falls back to a character estimate.
"""
from __future__ import annotations

import functools
import hashlib
import json
from pathlib import Path

ASSET = Path(__file__).with_name("assets") / "cl100k_base.tiktoken"
SHA256 = "223921b76ee99bde995b7ff738513eef100fb51d18c93597a113bcffe865b2a7"
PAT = r"""'(?i:[sdmt]|ll|ve|re)|[^\r\n\p{L}\p{N}]?+\p{L}++|\p{N}{1,3}+| ?[^\s\p{L}\p{N}]++[\r\n]*+|\s++$|\s*[\r\n]|\s+(?!\S)|\s"""
SPECIAL = {"<|endoftext|>": 100257, "<|fim_prefix|>": 100258, "<|fim_middle|>": 100259, "<|fim_suffix|>": 100260, "<|endofprompt|>": 100276}


class AssetError(RuntimeError):
    pass


@functools.lru_cache(maxsize=1)
def encoding():
    import base64

    import tiktoken
    raw = ASSET.read_bytes() if ASSET.is_file() else None
    if raw is None:
        raise AssetError(f"tokenizer asset missing: {ASSET}")
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise AssetError(f"tokenizer asset {ASSET} does not match its pinned SHA-256")
    ranks = {base64.b64decode(t): int(r) for t, r in (line.split() for line in raw.splitlines() if line)}
    return tiktoken.Encoding(name="cl100k_base", pat_str=PAT, mergeable_ranks=ranks, special_tokens=SPECIAL)


def canonical(x) -> str:
    """The reference serialization every count uses: compact JSON, UTF-8 text as is, keys in the reply's own order."""
    return json.dumps(x, ensure_ascii=False, separators=(",", ":"), default=str)


def count(x) -> int:
    """cl100k_base tokens of canonical(x). Special-token text inside data is counted as ordinary text."""
    return len(encoding().encode_ordinary(canonical(x)))
