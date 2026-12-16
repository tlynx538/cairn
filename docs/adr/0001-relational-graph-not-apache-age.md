# ADR 0001: the knowledge graph uses relational tables, not Apache AGE

**Status:** accepted 2026-12-15.

## Decision

Cairn stores its graph in ordinary PostgreSQL tables (schema `kg`): nodes, current facts and typed edges, with foreign keys,
uniqueness constraints, indexes in both directions and depth-limited recursive queries. Apache AGE is not installed in
Cairn. Assistants and other services only see the MCP tools, and only `graph.py` and `retrieval.py` know
the tables, so another engine can be evaluated later without changing a client.

## Why

AGE was built and tested in an isolated database. Two findings rule it out for a store whose first duty is not to lose knowledge:

1. **A normal dump and restore gives a damaged graph, without an error.** `pg_dump` and `pg_restore` exit 0, yet most graph
   operations then fail. Our backups and restores depend on exactly these tools.
2. **Concurrent updates of one node lost most of the writes' effect** unless the client retried on an internal error.

## Versions tested

PostgreSQL 18.7, pgvector 0.8.7, Apache AGE tag `PG18/v1.8.0-rc0` (commit `e43dc1a12b78fba4acef9835b2b10379b8d243b4`). Later
AGE versions have not been tested.

## Reproduce

On an isolated server that has both extensions: `python validation/age.py "host=... port=... user=..."`.
The same cases on our graph: `python validation/graph.py "host=... port=... user=..." <database>` and
`tests/test_graph.py`.

| Case | Expected | AGE | Relational graph |
|---|---|---|---|
| `pg_dump -Fc`, restore into a new database, return a node | the node | `graph with oid N does not exist` | identical |
| ... then `label()`, `count(b)`, update, create | work | same error (reading one property works) | all reads identical, writes work |
| 8 writers x 25 increments of one node | 200, or explicit errors | 25 of 200, 7 workers stopped with `Entity failed to be updated: 3` | 200 of 200; losers get an explicit conflict and retry |
| 8 writers create the same node (`MERGE`) at once, 10 rounds | 1 node | duplicates in 10 of 10 rounds (none with a unique index added by hand) | 1 node in 10 of 10 |
| Traversal, 5,000 nodes and 20,000 edges, median | - | 1.2-3.2 ms | 0.1-0.3 ms, same answers |
| `all(r IN relationships(p) WHERE ...)` | filtered paths | `no relation entry for relid 2` | a `WHERE` clause |
| Use by an ordinary database role | works | `LOAD 'age'` is refused until a superuser configures it | works |
| Rollback of a transaction that touches graph and tables | both undone | both undone | both undone |

Cause of the first case: the AGE catalogue stores raw object ids (`ag_graph.graphid`, `ag_label.graph`), and a restore assigns
new ones. `age_prepare_pg_upgrade()`/`age_finish_pg_upgrade()` did not repair it. Rewriting those two columns by hand did, but a
restore that needs manual catalogue surgery is not a backup.

## Upstream (checked 2026-12-15)

[apache/age#2503](https://github.com/apache/age/issues/2503) (open: the same restore failure),
[#1422](https://github.com/apache/age/issues/1422) (open: `pg_upgrade`),
[#2465](https://github.com/apache/age/issues/2465) (open: race when labels are created concurrently),
[PR #2178](https://github.com/apache/age/pull/2178) (open: lock for label creation in `MERGE`).

## Limits of this comparison

- One version, one machine, a synthetic graph of 5,000 nodes. Loading took 177 s against 0.3 s, but our AGE load query may not
  have been the best possible one, so that number is not used as an argument.
- openCypher is easier to read than recursive SQL for deep patterns. We need at most 5 hops, and assistants never write queries.

## Reconsider when

#2503 is fixed in a release, `validation/age.py` passes including restore and concurrency, **and** there is a question assistants
need that the relational graph answers too slowly or not at all.
