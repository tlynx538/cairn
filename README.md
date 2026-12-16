# Cairn

Shared, long-term memory for AI assistants.

A cairn is a pile of stones that travellers leave to mark the way for whoever comes next. Cairn does that for AI assistants: what one
assistant learns in one tool today, another assistant can use in a different tool next month.

It runs on your own computer or server. Claude Code, Codex, Cursor and anything else that speaks
[MCP](https://modelcontextprotocol.io) over HTTP can connect to it.

> **Status:** early. The tests pass, but the API may still change.

## What it is good for

| You want to | Cairn |
|---|---|
| Continue yesterday's work in another assistant | keeps decisions, open tasks and reasons in one place |
| Ask "what is still waiting for someone?" | returns every match with a total, not the ten most similar texts |
| Know why something is believed | stores the source with each fact, and when it was last checked |
| Notice that a conclusion is out of date | flags it when something it depends on changes |
| See what was known last month | keeps every version |

It suits software projects, research, client work, household admin, or any work that several assistants or people share.

## How it differs from a vector store

Most memory tools store text and return what looks similar. That works for "find the note about X". It fails for "list everything that is
still open", where missing one answer makes the whole list wrong. Cairn keeps three things in one PostgreSQL database and changes them
in one transaction:

1. **A graph of what is true now.** Small facts, linked to the things they concern, their sources and each other.
2. **An append-only history** of every change.
3. **A search index** over meaning, words, exact codes and message-ids.

Lists and counts read the graph. Search is only for finding a starting point.

## Quick start

You need Docker with Compose. The first build downloads an embedding model. After that, no text leaves your machine.

```bash
git clone <this repository> cairn && cd cairn
cp .env.example .env && chmod 600 .env
openssl rand -hex 32                  # paste the result after CAIRN_DB_PASSWORD= in .env
docker compose up -d --build
docker compose exec mcp python -m cairn.admin create-key alice    # shown once
```

Connect an assistant. For Claude Code:

```bash
export CAIRN_TOKEN=cairn_...
claude mcp add --transport http cairn http://127.0.0.1:8780/mcp --header "Authorization: Bearer $CAIRN_TOKEN"
```

Settings for other tools are in [`examples/`](examples/). Then tell the assistant how to use its memory: copy
[`examples/AGENTS.md`](examples/AGENTS.md) into your project's `AGENTS.md` or `CLAUDE.md`.

## A short example

An assistant finishes a kickoff call and records everything in one step:

```json
{"task": "kickoff-call", "idempotency_key": "call-2030-03-01", "ops": [
  {"op": "assert", "entity": "project:atlas", "key": "deadline", "type": "attribute", "value": "Launch on 1 June 2030.",
   "sources": [{"kind": "user", "ref": "kickoff call"}]},
  {"op": "assert", "entity": "project:atlas", "key": "ask.staging", "type": "action", "waiting_on": "them", "topic": "access",
   "value": "Give us access to the staging server."},
  {"op": "assert", "entity": "project:atlas", "key": "can-start", "type": "conclusion", "rule": "all_closed", "value": "pending",
   "depends_on": ["project:atlas/ask.staging"]}]}
```

Later, a different assistant asks `find_facts(type="action", state="open", waiting_on="them")` and gets the complete list. When the access
arrives, it closes that one action, and `can-start` becomes true by itself.

## Make it yours: the vocabulary

The engine knows nothing about your kind of work. It stores `entity / key / value` and gives no meaning to the names. What an entity is, which
keys you use and who can be waited on is written in one file, [`vocabulary.md`](vocabulary.md), which every connected assistant reads.

Edit that file, or start from an example for [research](examples/vocabularies/research.md), a
[software team](examples/vocabularies/software-team.md) or a [household](examples/vocabularies/household.md). Then run
`docker compose restart mcp`. No code changes are needed.

## Documentation

- [Guide for assistants](docs/agent-guide.md): which tool to use, and how to write good facts
- [Design](docs/design.md): data model, guarantees and limits
- [Foundations](docs/foundations.md): the formal model, equations and algorithms
- [Why not Apache AGE](docs/adr/0001-relational-graph-not-apache-age.md): the decision and the test behind it
- [Operations](docs/operations.md): keys, sharing with a team, backups, changing the model

## Limits

- Cairn knows only what someone records. It does not read your mail or files by itself.
- Every key can read everything. There are read-only keys, but no per-project permissions. Use separate installations for separate audiences.
- Writers take turns. That suits a team of assistants, not thousands of writes per second.
- "Recorded" does not mean "true". Assistants can record mistakes, so check sources before important decisions.

## Development

```bash
pip install -e "./server[test]"
docker run -d --name cairn-test -e POSTGRES_HOST_AUTH_METHOD=trust -p 127.0.0.1:5433:5432 pgvector/pgvector:pg18
CAIRN_TEST_PG="host=127.0.0.1 port=5433 user=postgres" pytest tests
```

Each test creates and drops its own database. Use a throwaway server, never one with real data.
The tests in `test_embedding.py` are skipped unless the embedder's packages and models are installed.
