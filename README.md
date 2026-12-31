# Cairn

Shared, long-term memory for AI assistants.

A cairn is a pile of stones that travellers leave to mark the way for whoever comes next. Cairn does that for AI assistants: what one
assistant learns in one tool today, another assistant can use in a different tool next month.

It runs on your own computer or server. Claude Code, Codex, Cursor and anything else that speaks
[MCP](https://modelcontextprotocol.io) over HTTP can connect to it.

[The math behind it](#the-math-behind-it) · [Quick start](#quick-start) · [Make it yours](#make-it-yours-the-vocabulary) · [Documentation](#documentation)

> **Status:** early. The tests pass, but the API may still change.

## What it is good for

| You want to | Cairn |
|---|---|
| Continue yesterday's work in another assistant | keeps decisions, open tasks and reasons in one place |
| Ask "what is still waiting for someone?" | returns every match with a total, not the ten most similar texts |
| Know why something is believed | stores the source with each fact, and when it was last checked |
| Notice that a conclusion is out of date | flags it when something it depends on changes |
| See what was known last month | keeps every version |
| Answer within a small context | `brief` returns what must be seen (holds, blockers, contradictions) and the most relevant rest, within a token budget |

It suits software projects, research, client work, household admin, or any work that several assistants or people share.

## How it differs from a vector store

Most memory tools store text and return what looks similar. That works for "find the note about X". It fails for "list everything that is
still open", where missing one answer makes the whole list wrong. Cairn keeps three things in one PostgreSQL database and changes them
in one transaction:

1. **A graph of what is true now.** Small facts, linked to the things they concern, their sources and each other.
2. **An append-only history** of every change.
3. **A search index** over meaning, words, exact codes and message-ids.

Lists and counts read the graph. Search is only for finding a starting point. `brief` answers one question within a token budget: rules
decide what must be shown, and a score decides the rest ([retrieval model](docs/retrieval-model.md)).

## The math behind it

This is the short version. [MATH.md](MATH.md) has the full model, with definitions, algorithms, costs and limits.

**The memory is three structures that change together.** After event $n$,

```math
\mathcal{K}_n = \left( G_n,\; L_n,\; V_n \right)
```

where $G_n$ is the graph of current facts, $L_n$ the ordered history and $V_n$ the search index.

**A change touches only what it affects.** Let $M_n(f)$ be the stored state of fact $f$, and $U_n$ the facts that a task changes, including the
conclusions that depend on them:

```math
M_{n+1}(f) =
\begin{cases}
\mathrm{apply}\left( M_n(f),\, \Delta_f \right), & f \in U_n \\[4pt]
M_n(f), & f \notin U_n
\end{cases}
```

Reading the present never requires replaying the past. Replaying the past must give exactly the present, and Cairn checks that every hour:

```math
\mathrm{fold}\left( \mathrm{apply},\; M_0,\; \Delta_1, \ldots, \Delta_n \right) = M_n
```

**Small facts keep storage linear.** Adding $n$ statements of length $b$ to a note that is copied on every edit costs quadratic space. Storing
each statement once, with event metadata of size $c$, does not:

```math
\underbrace{\frac{b\,n(n+1)}{2}}_{\text{growing note}} = \Theta\left( b\,n^2 \right)
\qquad \text{versus} \qquad
\underbrace{n(b+c)}_{\text{separate facts}} = \Theta\left( n(b+c) \right)
```

**"I don't know" is a valid answer.** A conclusion with the rule `all_closed` looks at its inputs, of which $o$ are open, $u$ are unknown and $m$
exist in total:

```math
\mathrm{allClosed} =
\begin{cases}
\text{false}, & o > 0 \\[4pt]
\text{unknown}, & o = 0 \;\text{ and }\; (u > 0 \;\text{ or }\; m = 0) \\[4pt]
\text{true}, & \text{otherwise}
\end{cases}
```

An input becomes unknown when it is retracted, expired, contradicted or needs checking. Having no inputs is also unknown, not true.

**Search combines evidence by rank.** Meaning, words, exact codes and message-ids each produce their own ranking. A result found at rank $r$ by one
of them earns a share of the final score, and a missing term counts as zero:

```math
S = \frac{1}{60 + r_{\text{meaning}}} + \frac{1}{60 + r_{\text{words}}} + \frac{2}{60 + r_{\text{code}}} + \frac{4}{60 + r_{\text{message}}}
```

The score says how relevant a result is, not whether it is true.

**`brief` reads within a budget.** Open holds and blockers, contradictions and open actions that block something in scope are always
returned. The rest is ordered by

```math
S = D + a\,N + P + L
```

where $D$ is the fact's own relevance (meaning and words), $N = 1 - \prod_{3\text{ largest}}(1 - x)$ is support from linked facts, $P$ a
prior and $L$ a learned adjustment, off until a person turns it on. With $a = 0.2$, $|P| \le 0.1$ and $|L| < 0.05$, a fact more than 0.5
more relevant always ranks higher. These claims are proven in Lean ([`formal/`](formal/README.md)).

## Quick start

You need Docker with Compose. The first build downloads an embedding model. After that, no text leaves your machine.

```bash
git clone https://github.com/tlynx538/cairn && cd cairn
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

Ids that name things in your work (ticket numbers, invoice ids, `project:` refs in text) go in a second file, `settings.json`: facts that
mention them are linked to those entities, and `brief` adds them to its scope when a question names them. See [operations](docs/operations.md#settings-ids-and-calibration).

## Documentation

- [Guide for assistants](docs/agent-guide.md): which tool to use, and how to write good facts
- [Design](docs/design.md): data model, guarantees and limits
- [Cairn as a mathematical model: reading within a token budget](docs/retrieval-model.md): how `brief` chooses what to return
- [Conformance](docs/conformance.md): tests that tie the server to the Lean model
- [Formal proofs](formal/README.md): Lean proofs of the memory model and the retrieval claims, with every claim listed. Sources only; the usual setup does not install Lean
- [The math](MATH.md): the full formal model, equations, algorithms and costs
- [Operations](docs/operations.md): keys, sharing with a team, backups, changing the model, settings, learned weights, benchmark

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
The tests in `test_embedding.py` are skipped unless the embedder's packages and models are installed. The conformance tests (and the
Lean-backed cases in other files) are skipped unless `formal/` is built: run `formal/check.sh` first ([conformance](docs/conformance.md)).

## License

Copyright 2026 Vinayak Jaiwant Mooliyil. Licensed under the [Apache License, Version 2.0](LICENSE). The embedding models are downloaded
separately and have their own licenses.
