#!/bin/sh
# Dump the database, prove that the dump can be read, then prune old ones. Old dumps are deleted only after a good new one,
# and the newest KEEP are always kept. Run it daily from cron, in the folder with compose.yaml.
#   CAIRN_BACKUP_DIR  where dumps go (default ~/cairn-backups)      CAIRN_KEEP  how many to keep (default 14)
#   CAIRN_OFFSITE     optional rsync target on ANOTHER machine, e.g. user@host:cairn/
set -eu
umask 077
cd "$(dirname "$0")/.."
dir=${CAIRN_BACKUP_DIR:-$HOME/cairn-backups}; keep=${CAIRN_KEEP:-14}; f="$dir/cairn-$(date +%F).dump"
mkdir -p "$dir"
fail() { echo "$(date +%FT%T) FAILED: $1 (nothing was deleted)" >&2; rm -f "$f.tmp"; exit 1; }
db() { docker compose exec -T db "$@"; }
db pg_dump -U cairn -Fc cairn > "$f.tmp" || fail "pg_dump"
db pg_restore -f /dev/null < "$f.tmp" || fail "the dump cannot be read back"
db pg_restore --list < "$f.tmp" | grep -q 'TABLE DATA public facts' || fail "the dump has no facts table"
mv "$f.tmp" "$f"
db psql -qU cairn -d cairn -c "INSERT INTO kg.metric VALUES ('backup.ok', 1, now()) ON CONFLICT (name) DO UPDATE SET at=now()" >/dev/null  # for the dashboard
ls -1 "$dir"/cairn-????-??-??.dump | sort -r | tail -n +$((keep + 1)) | while read -r old; do rm -f -- "$old"; done
if [ -n "${CAIRN_OFFSITE:-}" ]; then
  rsync -a "$f" "$CAIRN_OFFSITE" && [ -z "$(rsync -acni "$f" "$CAIRN_OFFSITE")" ] || { echo "$(date +%FT%T) FAILED: off-machine copy" >&2; exit 1; }
fi
echo "$(date +%FT%T) ok $(wc -c < "$f") bytes"
