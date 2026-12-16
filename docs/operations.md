# Operations

Admin commands run in the server container: `docker compose exec mcp python -m cairn.admin <command>`.

## Keys

`create-key <user> [--read-only]`, `list-keys`, `revoke <user>`. A key is shown once and only its hash is stored. Give every person and
every unattended agent its own key: the author of each fact comes from the key.

## Sharing with a team

By default only your own computer can connect. Do not publish port 8780 directly, because keys would travel unencrypted. Put a reverse
proxy with TLS in front, ideally on a private network or VPN. With [Caddy](https://caddyserver.com):

```
memory.example.com {
    reverse_proxy 127.0.0.1:8780
}
```

Then set these in `.env` and run `docker compose up -d`:

```
CAIRN_PUBLIC_URL=https://memory.example.com
CAIRN_ALLOWED_HOSTS=memory.example.com,127.0.0.1:*,localhost:*
```

## Backups

`ops/backup.sh` writes a dump, proves that it can be read, and only then removes old ones. Run it daily:

```
15 2 * * * CAIRN_OFFSITE=user@other-host:cairn/ /path/to/cairn/ops/backup.sh >> ~/cairn-backup.log 2>&1
```

Without `CAIRN_OFFSITE` the dumps stay on the same machine and are lost with it. A backup counts only once it has been restored:

```bash
ops/verify_restore.sh ~/cairn-backups/cairn-2030-01-31.dump
```

Dumps contain everything in the memory. Protect them like the database.

## Changing the embedding model

1. Set `CAIRN_EMBED_MODEL` in `.env` (available: `granite-107m`, `e5-small`, `e5-small-int8`, `bge-small-en`).
2. `docker compose up -d --build embed`. Until step 3 is done, search works without meaning.
3. `reindex --activate`.

The old index stays, so you can go back with `activate <config_id>`. Compare models on your own questions before you decide.

## Health

- `check` replays the history and compares it with the current state. Every number except `texts_waiting_for_index` must be 0.
- Set `CAIRN_MONITOR_PASSWORD` to create the read-only role `cairn_monitor`. It sees the views in schema `mon` (calls, writes, latency,
  index) and no stored text. The database port is not published, so connect your dashboard to the Compose network.
  A Grafana dashboard is in [`ops/grafana/`](../ops/grafana/).
