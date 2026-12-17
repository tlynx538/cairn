# Formal statements

Lean 4 statements of the claims in [the retrieval model](../docs/retrieval-model.md). This directory is part of the Cairn repository. It holds the sources only, about 40 KB. Lean, Mathlib and the build cache are not in the repository, and Cairn's usual setup does not download them.

| File | Claims | Proven so far |
|---|---|---|
| `CairnFormal/Support.lean` | C1 to C3 | `combine_mem`, `le_combine` (steps towards C1) |
| `CairnFormal/Score.lean` | C4 to C6, and that the C5 bound is tight | - |
| `CairnFormal/Learn.lean` | C7, C8 | every divisor is positive (part of C7) |
| `CairnFormal/Select.lean` | C9 to C13 | C9 |

**How it works.** Each claim is written as a `Prop`, for example `def C4 : Prop := ...`. That only *states* it. It is proven when there is a `theorem c4 : C4`. `#guard` lines are worked examples that run at build time; they are tests, not proofs.

**Rules**
- No `sorry`, `admit` or new axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- If a proof gets stuck, look for a counterexample first: the statement may be false.
- If a claim needs a new assumption, change the model document too.
- In Lean `x / 0 = 0`. Prove divisors positive separately.

**Next:** C4, C5 and C6 (short algebra), then C1, C7 and C8, then C10 to C13, and C2 and C3 last.

Checking the proofs is optional. The first check downloads Lean and the Mathlib modules this package imports, which takes several gigabytes, and later checks reuse that cache. Nothing else in Cairn runs this.

```bash
export PATH="$HOME/.elan/bin:$PATH"
./check.sh        # builds, refuses sorry, lists the axioms of each theorem
```

Only some Mathlib modules are downloaded, and only if you run the check. For a new import, run `lake exe cache get Mathlib.Some.Module` first, or the build compiles it from source.
