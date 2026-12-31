"""Claims on work: who is handling what, with an expiry (docs/retrieval-model.md). No new mechanism: a claim is an
ordinary fact `<entity>/claim.<what>` (type action, state open, topic claim, owner, valid_to = expiry), written through graph.commit.
- Taking a claim is an `assert`: refused while a current claim exists (head lock, one winner), allowed again once it expired or was released.
- Renewing changes valid_to with `set` and the version the holder read; releasing is `retract`. Both refuse a stale version.
- An expired claim stops being current when its end passes (settle), so readers never see it as held.
A claim says who is working on it; it is not a lock on facts: every write still has its own version check.
"""
from __future__ import annotations

import datetime as dt
import re

from . import db, graph

WHAT = re.compile(r"[a-z0-9][a-z0-9._-]{0,60}")


def _key(what: str) -> str:
    if not WHAT.fullmatch(what or ""):
        raise graph.Invalid("what: lowercase letters, digits, '.', '_' or '-'")
    return f"claim.{what}"


def _until(minutes: int) -> dt.datetime:
    if not isinstance(minutes, int) or isinstance(minutes, bool) or not 1 <= minutes <= 24 * 60:
        raise graph.Invalid("a claim lasts 1 to 1440 minutes")
    return dt.datetime.now(dt.timezone.utc) + dt.timedelta(minutes=minutes)


def holder(entity: str, what: str) -> dict | None:
    """The current claim, or None. Read in a settled snapshot, so an expired claim is never reported as held."""
    with graph.read_tx() as c:
        return c.execute("""SELECT f.owner, f.valid_to, f.event_id AS version FROM kg.current f WHERE f.entity=%s AND f.key=%s""",
                         (entity, _key(what))).fetchone()


MAX_MINUTES = 24 * 60


def _owner(owner) -> str:
    o = str(owner or "").strip().lower()  # as graph.fields stores it
    if not o:
        raise graph.Invalid("a claim needs an owner")
    return o


def _lease(c, entity, what, until=None, owner=None):
    """Guard under the head lock, on the database clock (clock_timestamp: after the wait for the lock). until: the new end must lie in
    (now, now + MAX_MINUTES]. owner: the claim must still be current and held by owner (an expired, unsettled one is not)."""
    now = c.execute("SELECT clock_timestamp() AS t").fetchone()["t"]
    if until is not None and not now < until <= now + dt.timedelta(minutes=MAX_MINUTES):
        raise db.Conflict(f"a claim must end within {MAX_MINUTES} minutes from now; {until:%Y-%m-%d %H:%M} UTC does not")
    if owner is not None:
        r = c.execute("SELECT owner, valid_to, invalid FROM kg.current WHERE entity=%s AND key=%s", (entity, _key(what))).fetchone()
        if not r or r["invalid"] or r["owner"] != owner or (r["valid_to"] is not None and r["valid_to"] <= now):
            raise db.Conflict(f"{owner} does not hold {entity} {what} (expired or taken)")


def claim(entity: str, what: str, owner: str, minutes: int | None, user: str, idempotency_key: str | None = None,
          until: dt.datetime | None = None) -> dict:
    """Take it, or raise db.Conflict naming the current holder. A retried request must be the same change set: with an
    idempotency_key, choose `until` yourself and send the same value every time (a replay answers even after it passed)."""
    owner = _owner(owner)
    if idempotency_key and until is None:
        raise graph.Invalid("with an idempotency_key, pass until (the same on every retry)")
    until = until if until is not None else _until(minutes)
    try:
        r = graph.commit([{"op": "assert", "entity": entity, "key": _key(what), "type": "action", "state": "open", "topic": "claim",
                           "owner": owner, "valid_to": until.isoformat(), "value": f"{owner} is handling {what}"}],
                         user, task=f"claim {entity} {what}", idempotency_key=idempotency_key, guard=lambda c: _lease(c, entity, what, until))
    except db.Conflict as e:
        if "already exists" not in str(e):
            raise
        h = holder(entity, what)
        raise db.Conflict(f"{entity} {what} is claimed by {h['owner']} until {h['valid_to']:%Y-%m-%d %H:%M} UTC (version {h['version']})"
                          if h else str(e)) from e
    return {"owner": owner, "until": until, "version": r["event_id"]}


def renew(entity: str, what: str, owner: str, minutes: int, expected_version: int, user: str) -> dict:
    owner, until = _owner(owner), _until(minutes)
    r = graph.commit([{"op": "set", "fact": f"{entity}/{_key(what)}", "valid_to": until.isoformat(), "expected_version": expected_version}],
                     user, task=f"renew claim {entity} {what}", guard=lambda c: _lease(c, entity, what, until, owner))
    return {"owner": owner, "until": until, "version": r["event_id"]}


def release(entity: str, what: str, owner: str, expected_version: int, user: str) -> None:
    owner = _owner(owner)
    graph.commit([{"op": "retract", "fact": f"{entity}/{_key(what)}", "reason": "released", "expected_version": expected_version}],
                 user, task=f"release claim {entity} {what}", guard=lambda c: _lease(c, entity, what, owner=owner))
