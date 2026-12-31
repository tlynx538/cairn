"""Identifier links: a fact whose text or data names an entity "is about" it (APPLIES_TO).

Which names count comes from the settings (settings.py): explicit "type:name" refs of the configured link types, and bare ids that match
a configured pattern. Without settings nothing is read. A shared identifier proves association, never dependency or blocking. The links
are kept by the server (`graph.Tx.relink`): `origin = 'rule:idlink'`, derived again when the stored text or data changes; a person's
links are never touched.
"""
from __future__ import annotations

import re
import unicodedata

from . import settings

RULE, VERSION = "rule:idlink", 1
SLUG = r"[A-Za-z0-9][A-Za-z0-9._-]*"


def _strings(data):
    if isinstance(data, str):
        yield data
    elif isinstance(data, dict):
        for v in data.values():
            yield from _strings(v)
    elif isinstance(data, list):
        for v in data:
            yield from _strings(v)


def _ref_pattern(types) -> re.Pattern | None:
    # A ref is not read inside a longer token (path/x:y, a.b:c); a trailing "." is sentence punctuation, not part of the name.
    if not types:
        return None
    return re.compile(r"(?<![\w:/.-])(" + "|".join(map(re.escape, types)) + r"):(" + SLUG + r")(?![\w.-]*\w)", re.I)


def _explicit(kind: str, name: str, cfg) -> str:
    """An explicit ref, as the entity it names. A name a configured id of that type matches (as written, upper or lower case) becomes
    that id's entity, so "item:p000123" and a bare "P000123" are one entity; any other name is lowercase."""
    for ident in cfg.identifiers:
        if ident.type == kind:
            for form in (name, name.upper(), name.lower()):
                if ident.pattern.fullmatch(form) and (refs := ident.refs(form)):
                    return refs[0]
    return f"{kind}:{name.lower()}"


def targets(value: str, data=None, own: str | None = None, cfg=None) -> list[str]:
    """The entity refs a fact's text and data name, sorted. `own`: the fact's entity, never linked to itself."""
    cfg = cfg or settings.get()
    ref = _ref_pattern(cfg.link_types)
    out = set()
    for text in [value or "", *_strings(data)]:
        # a combining mark belongs to the word before it (decomposed "cafe\u0301" is "café"); as a letter it ends no token
        text = "".join("é" if unicodedata.category(ch).startswith("M") else ch for ch in text)
        if ref:
            for m in ref.finditer(text):
                out.add(_explicit(m.group(1).lower(), m.group(2).rstrip("."), cfg))
            text = ref.sub("\0", text)  # explicit refs are read first and cut out, so an id inside one is not read again
        for ident in cfg.identifiers:
            out.update(ident.refs(text))
    out.discard(own)
    return sorted(out)
