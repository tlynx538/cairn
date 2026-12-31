# Conformance: the server against the Lean model

Tests: `tests/test_conformance.py`, plus the Lean-backed cases in `tests/test_scope.py`, `tests/test_rank.py`, `tests/test_brief.py` and
`tests/test_learn.py`. Oracle: `tests/conformance/Oracle.lean`.

**Running them.** They need `formal/` built (`formal/check.sh`); without it they are skipped. `CAIRN_FORMAL=<path>` points at another built
copy. Everything else in the suite runs without Lean.

## Three kinds of assurance

1. **Proved:** The Lean theorems in `formal/` hold for the Lean model (`formal/check.sh`). They say nothing about the Python and SQL by themselves.
2. **Tested conformance** (this document): on the cases below, the server's Python and SQL give the state that the executable Lean
   definitions give for the same operations. This covers those inputs only. It is not a proof about the implementation.
3. **Usefulness** (retrieval benchmark): not covered here.

## How the expected results are produced

`tests/conformance/Oracle.lean` imports `CairnFormal` and is run with `lake env lean --run` in `formal/` (tests only; Lean is never
part of the server). It defines no model. It decodes JSON, calls Cairn definitions and encodes their results:
`ledgerRun` (one occurrence at a time, plus the whole history in one call, whose event count and memory must agree), `commitLedger`, `clockLedger`, `replay`,
`serveFull`, `results`, `readPage`, `ruleAnswer`/`anyOpen`/`allClosed`, `recompute`, `reviseCurrent`, `archiveLate`, `overSize`, `reachB`.

The only translation is `stepOf`: a server fact operation becomes a Cairn `Step`. Its record is the current record with the named
fields changed (a new text starts from Cairn's `reviseEdit`); it is hard per the definition in `memory-model.tex` ("not a verify,
and the text, state, mark, truth label or waiting flag changes"); it restates for assert, revise and verify; it writes a rule when
it names one. This translation is an assumption of the harness, written once and kept small.

Python builds both inputs, runs the server's code on a throwaway PostgreSQL, maps its state to the model's fields and compares:
- **Record per fact:** truth, state (none = `absent`), invalid mark, waiting (`outOfTime`), rule and its kind, verified, and for a
  rule its result (`facts.data.result`).
- **Versions** (`kg.fact.event_id`), accepted or refused, events and their chain, per event the facts written (`kg.change`) and the
  facts the operations changed in order, revision chains and heads of facts without a rule (ids numbered by creation),
  `DEPENDS_ON` rows (ends, opened, closed, live), `CONTRADICTS` rows (pair, opened, closed).
- **Replay:** The server's history folded from `kg.change` deltas against Cairn's `replay` of its log, and both against the current state.

Representation-only normalisation: fact names to model numbers, revision ids to creation order, strings to their rank in byte
order (filters), times to epoch seconds, dates to ordinals, cursor queries to a number, change-set digests to a number.
Fuel is 100000 (the walk is never cut short by fuel; the server's own limit is the size gate, compared separately).

Two modes:
- **Whole histories** (deterministic cases): the model starts empty and runs the same occurrences; every step is compared on the captured projections listed above, and a
  step outside the model fails the test.
- **Conditional transition checks** (generated cases, 25 seeds, up to 16 tasks of 1 to 3 operations on 5 facts): the model starts
  from the server's state before the step (an input; it does not show that this state is right, the whole histories do that) and runs that
  one task. Compared: accepted or refused; for a refusal, that every row of the ledger tables (`kg.event`, `kg.change`, `kg.edge`, `kg.fact`, `kg.node`, `kg.support`, `kg.head`, `facts`) is unchanged; for an
  acceptance, the event chain and the head, every scenario fact (present on both sides or neither, record, version), unexpected facts, the facts
  the event wrote, `DEPENDS_ON` and `CONTRADICTS` rows. Two model limitations (findings 4 and 5) are exempted only for the facts, fields and direction they explain (exact
  versions), on positive evidence; everything else in such a step is still compared, and a test checks that a defect next
  to an exemption is reported.

Input restrictions the cases keep (outside them the translation is not claimed): texts are always new (a revise with the same text,
which the server stores as no new revision, is not used); `assert` only on facts that are absent, retracted or expired; `verify` not on
rules or contradicted facts; `valid_from` only in the future; within one task, `contradict`/`resolve` come last and no operation
follows a retract on that fact's contradiction partner (finding 6). A change of dates only is given to the model as a write that
changes no modelled field (a fixture assumption).

## Traceability

What is compared is a projection of each theorem's conclusion on the listed cases; the theorem itself is not re-proved for the server.

| Proposition | Lean theorems | Server | Conformance tests | What is compared | |
|---|---|---|---|---|---|
| 1 Replay | `ledgerRun_replay` | `graph.commit`, `expire_due`, `kg.change`, `check_consistency` | whole-history cases | per step: the server's deltas folded = Cairn's `replay` of its log = current memory (memory only; contradiction rows compared directly) | |
| 2 Append-only history | `history_chains`, `ledgerRun_chains` | `facts.supersedes_id`, `kg.event`, `kg.change` | `test_p1_p2_p3_…`, whole histories | captured projections of earlier events, change rows and revisions unchanged (server); revision chains and heads of facts without a rule; facts and versions of each event's deltas | |
| 3 Locality | `commitAll_local`, `commitFull_local` | `Tx.propagate` | `test_p1_p2_p3_…`, `test_p7_…`, generated | every scenario fact after each step, on concrete graphs | |
| 4 No lost update | `commitAll_no_lost_update`, `stale_refused` | `check_version`, head lock | `test_p4_…`, generated stale operations, `test_concurrent_commits_…`; existing concurrency tests | refusal of the whole task with every row of the ledger tables unchanged (deterministic and generated); same-task skip. Concurrent: the accepted requests in event order are accepted by the model and give the final memory (not the full interleaving) | |
| 5 Idempotent retry | `full_idempotent_retry`, `full_retry_different` | `commit`, `_replay` | `test_p5_…`; existing parallel retry test | reply, event count and memory after every request | |
| 6 Rules | `rules_open`, `rules_all_closed`, `recompute_keeps_verified` | `inputs`, `conclude`, `unsound` | `test_p6_…` | 37 input sets (at most two of 8 kinds) × 2 rules, verified true and false, prior truth `recorded` only | |
| 7 Only dependencies spread | `reactions_downstream` | `propagate` (`IN_EFFECT`) | `test_p7_…`, generated | closed edge, `BLOCKS`, soft verify, two levels | |
| 8 Late news | `late_keeps_current`, `archive_is_late` | `op_revise`, `late` | `test_p8_…` | five time cases; archive mark, end, link and text | |
| 9 Complete filter | `complete_is_all`, `pages_complete`, `changed_restarts`, `other_query_refused` | `find_facts` | `test_p9_…` | 7 queries (equality, state, due, `valid_at`), every page of each side's own cursor chain, change between pages, other query at an unchanged head | |
| 10 Usefulness is not truth | `index_not_input`, `reindex_keeps_world` | `vectors`, `search`, `usage` | `test_p10_…` | The server against itself: with and without an index, reindex, search, usage rows and feedback leave the captured projection of facts, edges, events and changes unchanged; both runs conform to the same `ledgerRun` (not `serveIndexed`) | |
| Cycles, size | `reachB_iff`, `commitFull_cycle_refused`, `chain_fifty_blocked`, `chain_forty_nine_allowed` | `reaches`, size check | `test_gates_cycles_and_size` | 49/50 depth boundary, cycles incl. a waiting edge; not the 2000-fact bound or the clock exemption at the limit | |
| Contradictions | `ledger_contradict`, `ledger_resolve_last`, `ledger_retract_closes`, `commitLedger_keeps_closed_rows`, `clockLedger_expire_closes` | `op_contradict`, `op_link`, `close_edge`, `invalidate` | `test_contradictions_…`, `test_link_contradicts_…`, generated | rows and truth labels per step | |
| Clock | `clockLedger_appends`, `rebased_flags` | `expire_due` | `test_clock_…`, `test_contradictions_…` | started fact, ended and started edges, rebased dependent, expiry closing a contradiction | |
| Score C1–C6 | `c1`–`c6`, `c5_tight` (`Support`, `Score`, `ScoreLink`) | `rank.meaning`, `relevance`, `support`, `score` | `test_rank.py` | 302 seeded cases plus the built-in profiles end to end: V, D, N, S equal to Cairn's `meaning`, `relevance`, `support`, `Terms.score` (exact fractions; no cosine → D = X); C2/C3 properties; C5 tie at a gap of exactly 1/2. Separately (not C6): L = 0 keeps the base order. C6 with L ≠ 0: `test_learn.py` | |
| Selection C9–C13 | `c9`–`c13` (`Select`) | `rank.select` | `test_rank.py` | 401 cases: reply and left-out ids in order equal to `reply`/`leftOut`, signed budgets, ties, 0-token items; must-show never scored; reversed and shuffled input. The all-fit shortcut, finished counts and omission labels are `brief`'s | |

## Findings

| # | What | Reproduced by | Class | Action |
|---|---|---|---|---|
| 1 | `link` with `CONTRADICTS` skipped `contradict`'s check: a retracted fact got an open contradiction and its partner became `contradicted` (model: `disputeStep` refuses; `ledger_retract_closes`) | `test_link_contradicts_refuses_what_contradict_refuses` | Implementation defect | Fixed in `graph.op_link` (same check as `contradict`, waiting facts included) |
| 2 | `check_consistency` read state and history in separate snapshots: a commit between them reported `state_differs_from_history` | `test_consistency_check_reads_one_snapshot` | Implementation defect (false alarm in the hourly check and the test fixture) | Fixed: one REPEATABLE READ transaction |
| 3 | A validity end passing between `settle()` and the read: the fact was already filtered out while its dependent conclusion still showed the old result | `test_a_boundary_after_settle_is_settled_before_the_read`, `test_scope.py` (edge start, contradiction partner, refusal) | Implementation defect (a read must describe one coherent moment) | Fixed: `graph.read_tx` checks, as the first statement of the read's REPEATABLE READ transaction and at its fixed `now()`, that nothing is due; otherwise it settles and retries (3 tries), then refuses with a conflict. Used by `get_state`, `find_facts`, `context`, `search` and `scope.read` |
| 4 | A recompute that changes only the list of open or unknown inputs: the server adds a revision and treats it as a hard change (as `memory-model.tex` specifies), so handwritten dependents can be flagged; the model has no rule text and sees no change | generated steps (`rule text only`) | Formal model limitation (README: not modelled) | Documented; exempted for that rule and its downstream facts only (version, write, flag) |
| 5 | A write that changes nothing (contradicting an already contradicted fact, a set to the same state): the model gives the fact the event's version, the server does not | generated steps (`unchanged write`) | Formal model limitation (model's `bump`); the server follows "version = the event that last changed it" | Documented; exempted for that fact's version and write only |
| 6 | Task order: the model runs fact operations, then retract's releases, then `contradict`/`resolve`; the server runs the task's order. Differs when a task resolves and then retracts one pair (model refuses), revises a fact after its last contradiction closed, or retracts a fact and then revises its partner (model: `needs_verification`, server: `recorded`) | `test_task_order_differs_from_the_model_order` | Formal model limitation, broader than `formal/README.md` stated | Pinned by a test; conformance tasks avoid these orders |
| 7 | `valid_at` counts facts that held then and expired since: the server and the executable `Filter.lean` agree; the prose in `formal/README.md` called it an open difference | `test_p9_…` | Specification conflict in prose only | Executable model used as the oracle; `formal/README.md` corrected |
| 8 | Contradicting a fact waiting to start: the server refuses, the model allows | `test_link_contradicts_…` | Formal model limitation (README) | The server keeps refusing |
| 9 | Late news inside one event; `evidence`, `episode`, `document` operations | `test_late_news_inside_one_event_is_kept_apart` (same-event late news only) | Not modelled | Same-event late news pinned; the other operations are not tested here; nothing claimed as verified |
| 10 | Spread fuel vs depth 50 | `test_gates_cycles_and_size` | Model limitation (abstract fuel) | Gate compared; fuel set high |

## `brief`, learning and concurrency

- **brief** (`tests/test_brief.py`): for ranked replies, the inputs `brief` built from one settled snapshot (ids, token sizes, must-show flags,
  scores) are run through the executable `reply`/`leftOut`, and the facts returned are exactly that reply in that order. Must-show survives
  budgets 0, 1, 40 and 200 under all four profiles. Not covered: that the SQL finds every candidate in every database (tested on fixtures,
  not proved); D's inputs (cosine, X) are measured, and c0, c1 are provisional.
- **Learned weights** (`tests/test_learn.py`): `rank.learned` is compared exactly with the executable `learned` on count sets under two
  priors; C7 and C8 are also checked on generated counts. Counting, versioned publishing and compare-and-set activation are tested on
  synthetic observations only. Not covered: whether real feedback is unbiased (position bias). Learning is off by default.
- **Concurrency** (`tests/test_claims_concurrency.py`): claims are ordinary facts, so no lost update and idempotent retry cover them;
  one winner among 8 concurrent claims, retries of one key give one event, expiry frees a claim. Every `brief` reply under concurrent writes
  matches `state_at(as_of_event)`. The model is sequential, so these test snapshot isolation; they prove nothing.

## Not covered (not modelled, not claimed)

The link-to-contribution adapter (`rank.contributions`) is checked by fixed Python cases, not by Lean, which takes contributions as given;
`w` and `P` come from a profile with provisional values. Rule revision text; `evidence`, `episode`, `document`; sources and support;
embeddings and search ranking; `context`, `get_state`, `search` (no memory theorem); `RELATED_TO`, `BLOCKS`, `RESOLVES`, `RESPONDS_TO` (no truth);
`due_on`, owner, topic beyond the filter; the clock's own timing (`settle`); `record` (`expected_head`) paths; the `source`, `entity_prefix`,
`related_by` and `unverified_since` filters (modelled as arbitrary conditions, not compared).
