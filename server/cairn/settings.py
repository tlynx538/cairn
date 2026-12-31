"""Installation settings that describe someone's work: which ids name things, and the calibration of relevance. The engine has no
built-in ids or entity types; without a settings file, identifier links are off and `brief` uses the defaults below.

CAIRN_SETTINGS names a JSON file:

    {
      "link_types": ["project", "person"],
      "identifiers": [{"pattern": "INV-[0-9]{4,}", "entity": "invoice:{0}"},
                      {"pattern": "#([0-9]{3,6})", "entity": "ticket:{1}"}],
      "shared_types": ["invoice", "ticket"],
      "brief": {"c0": "0.6144", "c1": "0.7024", "profile": "prior+neighbours"}
    }

- link_types: "type:name" written in a fact's text or data (e.g. "project:atlas") links the fact to that entity (APPLIES_TO, made by the
  server, origin rule:idlink). Other types are not read.
- identifiers: bare ids. `pattern` is a regular expression, matched as a whole token (not inside a longer word); `entity` is the entity
  ref, with {0} the whole match and {1}, {2}, ... its groups. A question to `brief` that names one adds that entity to the scope.
- shared_types: two facts about the same entity of one of these types support each other in `brief` (SHARED, never stored). Default: the
  types `identifiers` produce. The scope's own entities are not listed here: every fact of an entity is about it.
- brief.c0, brief.c1: typical cosines of unrelated and matching question/fact pairs for the active embedding model, measured with
  benchmarks/brief/calibrate.py. The defaults are provisional values for the default model (granite-107m): recalibrate after changing it.
- brief.profile: the default ranking profile (rank.PROFILES).

A file that is missing or does not parse is an error at startup, never silently ignored.
"""
from __future__ import annotations

import functools
import json
import os
import re
from dataclasses import dataclass
from fractions import Fraction as Q



def Invalid(msg: str) -> Exception:
    """graph.Invalid, imported late: graph imports this module through linking."""
    from .graph import Invalid as I
    return I(msg)

TYPE = re.compile(r"[a-z_]{1,40}")  # as graph.py accepts entity types
REF = re.compile(r"[a-z_]+:[^\s/]+")
C0, C1 = Q("0.6144"), Q("0.7024")  # provisional, for granite-107m (see the module text)


@dataclass(frozen=True)
class Identifier:
    pattern: re.Pattern
    entity: str

    def refs(self, text: str) -> list[str]:
        out = []
        for m in self.pattern.finditer(text):
            try:
                ref = self.entity.format(m.group(0), *(g or "" for g in m.groups()))
            except (IndexError, KeyError):
                raise Invalid(f"identifier entity {self.entity!r} names a group its pattern does not have")
            if REF.fullmatch(ref):  # never a ref that could not be an entity (a "/" or a space in the id)
                out.append(ref)
        return out

    @property
    def type(self) -> str:
        return self.entity.split(":", 1)[0]


@dataclass(frozen=True)
class Settings:
    link_types: tuple = ()
    identifiers: tuple = ()
    shared_types: tuple = ()
    c0: Q = C0
    c1: Q = C1
    profile: str = "prior+neighbours"


def parse(raw: dict) -> Settings:
    if not isinstance(raw, dict):
        raise Invalid("settings must be a JSON object")
    unknown = set(raw) - {"link_types", "identifiers", "shared_types", "brief"}
    if unknown:
        raise Invalid(f"unknown settings: {sorted(unknown)}")
    types = lambda v, name: tuple(dict.fromkeys(_type(t, name) for t in (v or [])))
    ids = []
    for x in raw.get("identifiers") or []:
        if not isinstance(x, dict) or set(x) != {"pattern", "entity"} or not all(isinstance(x[k], str) and x[k] for k in x):
            raise Invalid('each identifier needs exactly "pattern" and "entity"')
        try:
            p = re.compile(r"(?<!\w)(?:" + x["pattern"] + r")(?!\w)")
        except re.error as e:
            raise Invalid(f"identifier pattern {x['pattern']!r}: {e}")
        if ":" not in x["entity"]:
            raise Invalid(f"identifier entity {x['entity']!r} must be 'type:...'")
        try:
            x["entity"].format(*["x"] * (p.groups + 1))
        except (IndexError, KeyError, ValueError):
            raise Invalid(f"identifier entity {x['entity']!r} names a group its pattern does not have")
        ident = Identifier(p, x["entity"])
        _type(ident.type, "identifier entity type")
        ids.append(ident)
    shared = types(raw["shared_types"], "shared_types") if "shared_types" in raw else tuple(dict.fromkeys(i.type for i in ids))
    b = raw.get("brief") or {}
    if not isinstance(b, dict) or set(b) - {"c0", "c1", "profile"}:
        raise Invalid('brief settings: only "c0", "c1" and "profile"')
    try:
        c0, c1 = Q(str(b.get("c0", C0))), Q(str(b.get("c1", C1)))
    except (ValueError, ZeroDivisionError):
        raise Invalid("brief c0 and c1 must be numbers")
    if not -1 <= c0 < c1 <= 1:
        raise Invalid("brief needs -1 <= c0 < c1 <= 1")
    from . import rank
    profile = b.get("profile", "prior+neighbours")
    if profile not in rank.PROFILES:
        raise Invalid(f"unknown profile {profile!r}: {sorted(rank.PROFILES)}")
    return Settings(types(raw.get("link_types"), "link_types"), tuple(ids), shared, c0, c1, profile)


def _type(t, name) -> str:
    if not isinstance(t, str) or not TYPE.fullmatch(t):
        raise Invalid(f"{name}: {t!r} is not an entity type (lowercase letters and '_')")
    return t


@functools.lru_cache(maxsize=1)
def get() -> Settings:
    path = os.environ.get("CAIRN_SETTINGS")
    if not path:
        return Settings()
    with open(path, encoding="utf-8") as f:
        return parse(json.load(f))
