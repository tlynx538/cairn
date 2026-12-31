# Design

For the formal model and equations, see [MATH.md](../MATH.md).

```
assistants -> MCP server (server.py) -> graph.py (writes) / retrieval.py (reads) -> PostgreSQL
                                            \-> vectors.py -> embedder (local model)
```

## Guarantees

| Guarantee | How |
|---|---|
| Reading the current state needs no history | `kg.fact` has one row per fact, updated in place |
| Nothing is lost | every text is a revision in `public.facts`; triggers refuse UPDATE and DELETE on revisions, events and changes |
| All or nothing | one `commit_task` is one transaction and one event |
| Two writers cannot overwrite each other | each change names the version it read; the second one gets a conflict |
| A retry is harmless | `idempotency_key`; repeating stored information creates no new revision |
| Outdated conclusions are noticed | see "When something changes" |
| Lists are complete | `find_facts` filters stored columns and returns a total and a cursor |
| Holds are never ranked away | `brief` decides must-show facts by rules on stored fields, before any score; they are returned over any budget |
| A read is one moment | reads run in one REPEATABLE READ snapshot, settled at its own time; a date that passed during the read makes it retry |
| Recorded is not verified | `truth` and `verified_at` are separate from `recorded_at` |
| Unchanged text is not embedded twice | vectors are keyed by a hash of the model setup and the exact text |

The test suite replays the event history after almost every graph test and compares it with the current state.
`python -m cairn.admin check` does the same on a live database, and the server does it every hour.

## Vocabulary

The engine fixes only the structure: fact types, states, relationships and dates. Entity types, keys, topics, source kinds and the values of
`waiting_on` and `owner` are free text that the engine compares but never interprets. Their meaning comes from the vocabulary file
(`CAIRN_VOCABULARY`), which the server adds to the instructions every assistant receives. One exception: message-ids in angle brackets are
normalized for the source kind `email`.

## Nodes

`entity` (`project:atlas`), `fact` (`project:atlas/deadline`), `evidence` (`email:<message-id>`, `url:...`, `file:...`), `episode` (what a
task did) and `document` (long text).

## Fact types

| Type | Use | State |
|---|---|---|
| `action` | someone must do something: `waiting_on`, `topic`, `owner`, `due_on` | open, done, cancelled |
| `blocker`, `hold` | stops progress / paused on purpose | open, done, cancelled |
| `decision` | a choice and who made it | |
| `conclusion` | derived from other facts, optionally computed by a rule | |
| `attribute` | one property | |
| `note` | free text; filters see only its key | |

Typed facts hold one statement: at most 600 characters, no lists, no pasted history.

## Relationships

| Type | From -> to | Meaning |
|---|---|---|
| `BELONGS_TO` | fact -> entity | stored as a foreign key |
| `SUPPORTED_BY` | fact -> evidence | per revision, so old sources stay with the old text |
| `DEPENDS_ON` | fact -> fact | valid only while the other holds. The only type along which changes spread |
| `BLOCKS` | fact -> fact, entity | stops it from progressing |
| `RESOLVES` | evidence, fact -> fact | why it was closed |
| `CONTRADICTS` | fact -> fact | cannot both be true; unresolved |
| `RESPONDS_TO` | evidence -> evidence | a reply |
| `APPLIES_TO` | fact, episode, document -> entity | also concerns it |
| `RELATED_TO` | any | context only |

Relationships are closed, never deleted.

## When something changes

Changes spread along `DEPENDS_ON`, in the same transaction. A conclusion with a rule is recomputed. Any other dependent fact becomes
`needs_verification` until someone revises or verifies it. Cycles are refused. Nothing is rewritten by guesswork.

Rules have three results. One trusted open input settles both rules: `any_open` is true and `all_closed` is false. Otherwise every input
must be trusted and closed. If one is retracted, expired, unverified or contradicted, or there are none, the result is unknown.

**Time.** `occurred_at` is when something happened, `recorded_at` when it was written down. News that is older than the stored fact is kept
as history and does not replace it. A fact holds from `valid_from` until `valid_to`. When such a date passes, the next read or write records
that first, so conclusions are right even if nobody wrote anything.

## Search

Results from vectors, words, exact codes and message-ids are merged by reciprocal rank fusion. An entity named in the question is searched
first. Vectors are compared exactly, not approximately, so no row is missed. Consider an HNSW index only when measured latency requires it.
If the embedder is down, writes and the other kinds of search still work, and new text is queued.

## Why plain PostgreSQL

The graph needs at most five hops, strict transactions, and backups that restore with standard tools. Foreign keys, unique constraints and
recursive queries cover this without a second database.

## Limits

- Writers take turns on one row, which keeps the history in strict order.
- The vector column has 384 dimensions. A model with another size needs a schema change.
- History only grows. There is no tool to erase text yet, which matters if you must be able to delete personal data.
