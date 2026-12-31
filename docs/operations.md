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
After a change, calibrate `brief` again (below): its `c0` and `c1` belong to one model.

## Settings: ids and calibration

`CAIRN_SETTINGS_FILE` (default `./settings.json`) names the ids that mean something in your work, and how `brief` measures relevance. The
format is in [`server/cairn/settings.py`](../server/cairn/settings.py); an example is [`examples/settings/software-team.json`](../examples/settings/software-team.json).
A file that does not parse stops the server at startup. Restart after changing it.

- **Identifier links.** A fact whose text names a configured id or a `type:name` ref of a configured type gets an `APPLIES_TO` link, kept by
  the server when the text changes. To add them to facts written before, rehearse on a restored copy, then: `idlink` (counts only),
  `idlink --apply`. `idlink --undo --apply` removes them again. Links written with `link` are never touched.
- **Calibration.** `c0` and `c1` are typical cosines of unrelated and matching question/fact pairs. Measure them on your own development
  questions: `python -I benchmarks/brief/calibrate.py pairs.json out.json`, then put the values in the settings file.

## Usage log and learned weights

Reads are logged in schema `usage`: which facts a read returned, never their text or the question. The log is kept for
`CAIRN_USAGE_RETENTION_DAYS` (90) days. `cairn_monitor` cannot read it. Logging is best effort: it never delays or changes a reply.

`brief` can learn which kinds of fact were needed, from the facts assistants cite in `commit_task`. **Learning is off until a person turns it on:**

1. `learn counts --since D --until D`: what a version would be computed from, by observation source.
2. `learn publish --since D --until D --version N --by you --benchmark <result>`: stores version N. It never activates it. Observations from tests
   or benchmarks make a version synthetic, and a synthetic version can never be active.
3. Run the benchmark (`benchmarks/brief/run.py`) with and without it. Then `learn activate --version N --expected R --by you --reviewed-provenance`.
   `--version 0` turns learning off again.

## Benchmark

`benchmarks/brief/run.py` compares `get_state`, `search` and each `brief` profile on your questions, on a throwaway database it creates and
removes itself. Keep a held-out set that you never tune on. Count needed facts found and must-show facts missed (must be 0).

## Health

- `check` replays the history and compares it with the current state. Every number except `texts_waiting_for_index` must be 0.
- Set `CAIRN_MONITOR_PASSWORD` to create the read-only role `cairn_monitor`. It sees the views in schema `mon` (calls, writes, latency,
  index) and no stored text. The database port is not published, so connect your dashboard to the Compose network.
  A Grafana dashboard is in [`ops/grafana/`](../ops/grafana/).
