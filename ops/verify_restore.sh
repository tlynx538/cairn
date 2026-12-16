#!/bin/sh
# Restore a dump into a throwaway container and check it. Touches nothing else; the container is removed at the end.
# It needs no password: it runs on an internal network that only these two containers can reach.
# usage: ops/verify_restore.sh <file.dump>     (needs the image built by "docker compose build mcp")
set -eu
dump=$1; id=cairn-restore-$$
cleanup() { docker rm -fv "$id" >/dev/null 2>&1 || true; docker network rm "$id" >/dev/null 2>&1 || true; }
trap cleanup EXIT
docker network create --internal "$id" >/dev/null
docker run -d --name "$id" --network "$id" -e POSTGRES_DB=cairn -e POSTGRES_USER=cairn -e POSTGRES_HOST_AUTH_METHOD=trust pgvector/pgvector:pg18 >/dev/null
n=0; until docker exec "$id" pg_isready -q -h 127.0.0.1 -U cairn -d cairn; do n=$((n + 1)); [ $n -lt 60 ] || { echo "database did not start" >&2; exit 1; }; sleep 1; done
docker exec -i "$id" pg_restore -U cairn -d cairn --no-owner --no-acl --exit-on-error < "$dump"
docker run --rm --network "$id" -e CAIRN_DB_DSN="host=$id dbname=cairn user=cairn" cairn-mcp python -m cairn.admin check
echo "RESTORE VERIFIED: history and current state agree"
