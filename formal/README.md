# Formal statements

Lean 4 statements of the claims in [the retrieval model](../docs/retrieval-model.md). This directory is part of the Cairn repository. It holds the sources only, about 40 KB. Lean, Mathlib and the build cache are not in the repository, and Cairn's usual setup does not download them.

| File | Claims | Proven so far |
|---|---|---|
| `CairnFormal/Support.lean` | C1 to C3 | `combine_mem`, `le_combine` (steps towards C1) |
| `CairnFormal/Score.lean` | C4 to C6, and that the C5 bound is tight | - |
| `CairnFormal/Learn.lean` | C7, C8 | every divisor is positive (part of C7) |
| `CairnFormal/Select.lean` | C9 to C13 | C9 |
| `CairnFormal/Rules.lean` | the two truth rules in the memory model | both rules, the input partition, and that recomputing keeps verification |
| `CairnFormal/Maintain.lean` | one commit: replay, locality, spread along `DEPENDS_ON` | the log rebuilds the memory; facts outside the dependency cone are unchanged |
| `CairnFormal/Bounds.lean` | cycles, the size bound, late news | a new dependency stays acyclic; an assistant task past 2000 facts or 50 edges writes nothing; the clock is exempt; late news leaves the current fact |
| `CairnFormal/Contradict.lean` | contradictions | opening sets both facts to `contradicted`, stored once, no dates; closing the last one leaves a handwritten fact `needs_verification`; `revise` and the spread keep `contradicted` |
| `CairnFormal/History.lean` | append-only history, the version check | earlier revisions, events and deltas stay unchanged; a new text is a successor of the head, which has at most one; a stale version refuses the whole task |
| `CairnFormal/Commit.lean` | one commit, as the server runs it | version check, operations, size gate, spread, one event, in that order; a stale version or an oversized cone leaves the log untouched; the spread sees the operations' writes; replay over the whole log; append-only, revision chains, locality and no lost update for the combined commit |
| `CairnFormal/Serve.lean` | idempotent retry, usefulness is not truth | a bound key returns its event and changes nothing, after any later requests; another digest is refused; a refused task binds no key; the index is not an input to the next world |
| `CairnFormal/Link.lean` | `link` and `unlink` inside the commit | a computed cycle test equal to reachability; a link that closes a cycle refuses the task; every graph a commit leaves is acyclic; closed edge rows never change; the size gate and the spread use the edges after the operations; replay, append-only, revision chains, no lost update and locality hold with links |
| `CairnFormal/Settle.lean` | the rest of one commit | a revise of a rule asks for a recompute, and a set asks only when it writes the rule; the clock expires, starts and rebases without a size refusal; a history of tasks and clock events keeps replay, acyclicity and earlier events; retract and expiry close every unclosed contradiction row of a fact; a rule gains a revision only when its result changes, and the chains stay; with no link, unlink or rule edit, `commitFull` agrees with `commitAll`; retry binds a key only on `commitFull` |

**How it works.** Each claim is written as a `Prop`, for example `def C4 : Prop := ...`. That only *states* it. It is proven when there is a `theorem c4 : C4`. `#guard` lines are worked examples that run at build time; they are tests, not proofs.

**Rules**
- No `sorry`, `admit` or new axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- If a proof gets stuck, look for a counterexample first: the statement may be false.
- If a claim needs a new assumption, change the model document too.
- In Lean `x / 0 = 0`. Prove divisors positive separately.

**Next:** C4 to C6 describe the proposed score; the server still ranks with reciprocal rank fusion, so they wait. Still outside the commit: evidence and episode operations, late news inside the same event, and the spread's fuel, which is still an abstract bound rather than 50.

Checking the proofs is optional. The first check downloads Lean and the Mathlib modules this package imports, which takes several gigabytes, and later checks reuse that cache. Nothing else in Cairn runs this.

```bash
export PATH="$HOME/.elan/bin:$PATH"
./check.sh        # builds, refuses sorry, lists the axioms of each theorem
```

Only some Mathlib modules are downloaded, and only if you run the check. For a new import, run `lake exe cache get Mathlib.Some.Module` first, or the build compiles it from source.
