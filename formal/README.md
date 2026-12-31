# Formal proofs

Lean 4 proofs of the claims in [the memory model](../docs/memory-model.tex) and [the retrieval model](../docs/retrieval-model.md): 408 theorems in 17 files. This directory holds the sources only, about 250 KB. Lean, Mathlib and the build cache are not in the repository, and Cairn's usual setup does not download them.

The proofs are about models of Cairn written by reading `server/cairn/graph.py` and `retrieval.py`. They show that the models have these properties. They do not show that the Python and SQL match the models: that needs conformance tests, which don't exist yet (see [Limits](#limits)).

## The claims

### Memory model

The ten propositions in `docs/memory-model.tex`, section "Properties of the organization". They describe how Cairn stores and changes facts today.

| Proposition | What it says | Main theorems | File |
|---|---|---|---|
| Replay | The event log rebuilds the memory, over any history of tasks and clock events, contradiction rows included | `ledgerRun_replay` | Disputes |
| Append-only history | Earlier events, revisions and deltas never change; the revisions of a fact form one chain | `history_chains`, `ledgerRun_chains` | History, Disputes |
| Locality | A commit leaves every fact outside its live dependency cone unchanged | `commitAll_local`, `commitFull_local` | Commit, Link |
| No lost update | A stale version refuses the whole task and changes nothing, the log included. `record` compares the revision id, the other operations the event id; a fact the same task already changed skips the check | `commitAll_no_lost_update`, `stale_refused` | History, Commit, Link, Disputes |
| Idempotent retry | The same key and digest return the original event and change nothing; the same key with another digest is refused | `full_idempotent_retry`, `full_retry_different` | Serve, Settle |
| Rules | "Any input open" and "all inputs closed" give the stated answers; the inputs split into open, closed and unsound; recomputing keeps a verification | `rules_open`, `rules_all_closed`, `recompute_keeps_verified` | Rules |
| Only dependencies spread | Change spreads from prerequisite to dependent, along live `DEPENDS_ON` edges only | `reactions_downstream` | Maintain |
| Late news preserves the newer fact | An older submitted time leaves the current fact and stores the older text as a fact marked late | `late_keeps_current`, `archive_is_late` | Bounds |
| Complete filter | `find_facts` returns exactly the matching facts with the right total; reading every page returns the whole answer once; a changed event number restarts the read; a cursor from another query is refused | `complete_is_all`, `pages_complete`, `changed_restarts`, `other_query_refused` | Filter |
| Usefulness is not truth | The search index is not an input to a commit, so ranking and learning cannot change what is stored as true | `index_not_input`, `reindex_keeps_world` | Serve |

Definitions in the model that are also proved:
- **Cycles.** Every graph a commit leaves is acyclic. The cycle test is computed, and proved equal to reachability (`reachB_iff`, `commitFull_acyclic`).
- **Size.** A chain of 50 edges is refused and one of 49 is allowed; the clock is exempt (`chain_fifty_blocked`, `chain_forty_nine_allowed`).
- **Contradictions.** Opening one sets both facts to `contradicted`, even after the recompute and the spread (`contradict_both`). Resolving the last one leaves a current handwritten fact at `needs_verification` (`ledger_resolve_last`). Retract and expiry close every open row of the fact in the same event (`ledger_retract_closes`). A closed row never changes (`commitLedger_keeps_closed_rows`).

### Retrieval model

C1 to C13 from `docs/retrieval-model.md`. They describe the score `S = D + a·N + P + L` and budgeted selection that the `brief` tool uses (`server/cairn/rank.py`, exact fractions). `search` still ranks by reciprocal rank fusion (`TUNE`, k = 60); these claims are not about it.

Symbols: `D` own relevance, `N` support from linked facts, `P` prior, `L` learned weight, `a`, `Pmax`, `Lmax` their caps, `B` the token budget, `M` the facts that must be shown.

| Claim | What it says | Theorem | File |
|---|---|---|---|
| C1 | N is between 0 and 1 | `c1` | Support |
| C2 | Adding a link, or raising one, never lowers N. Each link has one source key (the first source of the linked fact) | `c2` | Support |
| C3 | N does not depend on the order of the links | `c3` | Support |
| C4 | `-(Pmax + Lmax) ≤ S ≤ 1 + a + Pmax + Lmax` | `c4` | Score |
| C5 | If D differs by more than `a + 2(Pmax + Lmax)`, the more relevant fact scores higher. The bound is tight (`c5_tight`, when it is at most 1) | `c5`, `c5_tight` | Score |
| C6 | Learning cannot reverse a score difference larger than `2·Lmax` | `c6` | Score |
| C7 | `abs(L) < Lmax`; L is 0 for a kind never shown; L is positive exactly when the kind is needed more often than average | `c7_bound`, `c7_zero`, `c7_sign` | Learn |
| C8 | L rises when a kind is needed more often, with the showings fixed, and also when that need counts in the average too | `c8`, `c8_total` | Learn |
| C9 | Every must-show fact is returned, for any scores and any budget | `c9` | Select |
| C10 | The optional facts fit in what M leaves of the budget; if M fits, the whole reply fits | `c10` | Select |
| C11 | If everything fits, nothing is left out | `c11` | Select |
| C12 | Returned and left-out facts together are exactly the candidates | `c12` | Select |
| C13 | The order of the candidates changes nothing (ids must be distinct) | `c13` | Select |

`ScoreLink.lean` builds D, N and L from their definitions and proves each is in range (`termsOf_ok`), so C4 to C6 hold for the computed terms, not only for numbers assumed to be in range. P has no definition yet and its range is assumed. The weights in `suggested` are an open decision; nothing depends on them.

What the proofs assume, and what is left out on purpose:
- C9 takes "must show" as given. `MustShow.lean` states the server's rule on the stored fields it reads (`mustRow`) and proves that every row it marks is returned (`mandatory_returned`); that the SQL assembles the right rows is tested, not proved (`tests/test_scope.py`).
- In Lean `x / 0 = 0`. D's calibration needs `c0 < c1`; the settings check (`settings.py`) and `rank.meaning` refuse anything else. The range proof holds either way.
- A larger budget can return fewer of the facts a smaller one returned. This is not claimed, and is false.

## Limits

- **Models, not the server.** A bug in the Python or SQL would not show. Conformance tests generated from the executable Lean definitions are the bridge.
- **Not modelled:** `evidence` and `episode` operations, late news inside the same event, and the open and unknown input lists in a rule's revision text.
- **Simplified:** the spread runs on abstract fuel rather than a depth of 50; `Disputes.lean` runs retract before `contradict` and `resolve`, while the server runs operations in task order; the model does not refuse contradicting a fact that is waiting to start.
- **`valid_at`:** the server counts facts that held at that time but have expired since. The executable `Filter.lean` does too, and the conformance tests use it; earlier prose here said otherwise.
- **Compared with the server by tests, not proofs:** the server runs the same definitions' results through [conformance tests](../docs/conformance.md) (they need this directory built). A bug outside the cases they cover would not show.

## Files

| File | Covers |
|---|---|
| `Rules.lean` | the two truth rules, the input partition, recomputing |
| `Maintain.lean` | one commit: replay, locality, spread along `DEPENDS_ON` |
| `Bounds.lean` | the cycle gate, the size gate (2000 facts, 50 edges), late news |
| `Contradict.lean` | opening and closing contradictions |
| `History.lean` | append-only history, revision chains, the version check |
| `Commit.lean` | one commit as the server runs it: version check, operations, size gate, spread, one event |
| `Serve.lean` | idempotent retry; the index is not an input |
| `Link.lean` | `link` and `unlink` inside the commit, the computed cycle test |
| `Settle.lean` | rule-edit recomputes, the clock event, mixed histories, retry on the full commit |
| `Filter.lean` | the complete filter and paging |
| `Disputes.lean` | contradiction rows inside the commit, over any history |
| `Support.lean`, `Score.lean`, `ScoreLink.lean`, `Learn.lean`, `Select.lean` | C1 to C13 |
| `MustShow.lean` | the server's must-show rule, linked to C9 |

## How the proofs work

Each claim is written as a `Prop`, for example `def C4 : Prop := ...`. That only *states* it. It is proven when there is a `theorem c4 : C4`. `#guard` lines are worked examples that run at build time; they are tests, not proofs.

**Rules**
- No `sorry`, `admit` or new axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- If a proof gets stuck, look for a counterexample first: the statement may be false.
- If a claim needs a new assumption, change the model document too.
- In Lean `x / 0 = 0`. Prove divisors positive separately.

## Checking the proofs

Checking the proofs is optional. The first check downloads Lean and the Mathlib modules this package imports, which takes several gigabytes, and later checks reuse that cache. Nothing else in Cairn runs this.

```bash
export PATH="$HOME/.elan/bin:$PATH"
./check.sh        # builds, refuses sorry, lists the axioms of each theorem
```

Only some Mathlib modules are downloaded, and only if you run the check. For a new import, run `lake exe cache get Mathlib.Some.Module` first, or the build compiles it from source.
