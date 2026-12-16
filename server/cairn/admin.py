"""Admin commands. With Docker: docker compose exec mcp python -m cairn.admin <command>

  migrate                          create or upgrade the schema
  create-key <user> [--read-only]  print a new API key ONCE (only its hash is stored)
  list-keys | revoke <user>
  check                            replay history and compare it with current state; exit 1 on any difference
  reindex [--activate]             build the index for the running embedding service, then switch to it
  activate <config_id>             switch to another complete index
  import-file <path> [--entity E] [--kind doc]   store a text or Markdown file as a document
"""
import argparse
import json
import os
import secrets

from . import db


def create_key(user: str, read_only: bool = False) -> str:
    token = "cairn_" + secrets.token_urlsafe(32)
    with db.connect() as c:
        c.execute("INSERT INTO api_keys (user_name, key_hash, scopes) VALUES (%s,%s,%s)",
                  (user, db.hash_token(token), ["read"] if read_only else ["read", "write"]))
        c.commit()
    return token


def revoke(user: str) -> int:
    with db.connect() as c:
        n = c.execute("UPDATE api_keys SET revoked_at=now() WHERE user_name=%s AND revoked_at IS NULL", (user,)).rowcount
        c.commit()
    return n


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    sp.add_parser("migrate"); sp.add_parser("list-keys"); sp.add_parser("check")
    k = sp.add_parser("create-key"); k.add_argument("user"); k.add_argument("--read-only", action="store_true")
    sp.add_parser("revoke").add_argument("user")
    sp.add_parser("reindex").add_argument("--activate", action="store_true")
    sp.add_parser("activate").add_argument("config_id")
    f = sp.add_parser("import-file"); f.add_argument("path"); f.add_argument("--entity"); f.add_argument("--kind", default="doc")
    a = ap.parse_args()
    if a.cmd == "migrate":
        db.migrate(); print("ok")
    elif a.cmd == "create-key":
        print(create_key(a.user, a.read_only))
    elif a.cmd == "list-keys":
        with db.connect() as c:
            for r in c.execute("SELECT id, user_name, scopes, created_at, revoked_at FROM api_keys ORDER BY id"):
                print(r)
    elif a.cmd == "revoke":
        print(f"revoked {revoke(a.user)}")
    elif a.cmd == "check":
        from . import retrieval
        r = retrieval.check_consistency(); print(json.dumps(r, indent=1))
        raise SystemExit(any(v for k, v in r.items() if k != "texts_waiting_for_index"))
    elif a.cmd == "reindex":
        from . import vectors
        r = vectors.reindex(lambda i, n: print(f"{i}/{n}", flush=True)); print(json.dumps(r))
        if a.activate:
            vectors.activate(r["config_id"]); print("active")
    elif a.cmd == "activate":
        from . import vectors
        vectors.activate(a.config_id); print("active")
    elif a.cmd == "import-file":
        with open(a.path, encoding="utf-8", errors="replace") as fh:
            r = db.add_document(os.path.basename(a.path), fh.read(), "import", a.entity, a.kind, [{"kind": "file", "ref": os.path.basename(a.path)}])
        print(f"stored {r['ref']} ({r['chunks']} passages)")


if __name__ == "__main__":
    main()
