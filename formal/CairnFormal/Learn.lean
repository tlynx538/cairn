import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # L: the learned adjustment (claims C7 and C8) -/

namespace Cairn

/-- One (kind, intent): shown `n`, needed `u`. The totals `nI`, `uI` of the intent include this kind. -/
structure Counts where
  n : ℕ
  u : ℕ
  nI : ℕ
  uI : ℕ

/-- The last condition says that the other kinds were not needed more often than shown. -/
structure Counts.Ok (k : Counts) : Prop where
  u_le_n : k.u ≤ k.n
  u_le_uI : k.u ≤ k.uI
  others : k.uI + k.n ≤ k.nI + k.u

structure Prior where
  s0 : ℚ
  r0 : ℚ
  s : ℚ
  s0_pos : 0 < s0
  r0_pos : 0 < r0
  r0_lt_one : r0 < 1
  s_pos : 0 < s

def mean (p : Prior) (k : Counts) : ℚ := (k.uI + p.s0 * p.r0) / (k.nI + p.s0)

def rate (p : Prior) (k : Counts) : ℚ := (k.u + p.s * mean p k) / (k.n + p.s)

/-- L. -/
def learned (Lmax : ℚ) (p : Prior) (k : Counts) : ℚ :=
  Lmax * ((rate p k - mean p k) / (rate p k + mean p k))

/-! Every divisor is above 0. Lean would not complain otherwise, because there `x / 0 = 0`. -/

theorem mean_divisor_pos (p : Prior) (k : Counts) : 0 < (k.nI : ℚ) + p.s0 := by
  have := p.s0_pos; positivity

theorem rate_divisor_pos (p : Prior) (k : Counts) : 0 < (k.n : ℚ) + p.s := by
  have := p.s_pos; positivity

theorem mean_pos (p : Prior) (k : Counts) : 0 < mean p k := by
  have := p.s0_pos; have := p.r0_pos; unfold mean; positivity

theorem rate_pos (p : Prior) (k : Counts) : 0 < rate p k := by
  have := p.s_pos; have := mean_pos p k; unfold rate; positivity

theorem learned_divisor_pos (p : Prior) (k : Counts) : 0 < rate p k + mean p k :=
  add_pos (rate_pos p k) (mean_pos p k)

/-- C7, limit: L stays strictly inside its limits. With `Lmax = 0` it is 0, so `0 < Lmax` is needed. -/
def C7_bound : Prop := ∀ (Lmax : ℚ) (p : Prior) (k : Counts), 0 < Lmax → |learned Lmax p k| < Lmax

/-- C7, no data: L is 0. -/
def C7_zero : Prop := ∀ (Lmax : ℚ) (p : Prior) (k : Counts), k.Ok → k.n = 0 → learned Lmax p k = 0

/-- C7, sign: L is positive exactly when the kind is needed more often than the mean. -/
def C7_sign : Prop := ∀ (Lmax : ℚ) (p : Prior) (k : Counts), 0 < Lmax → 0 < k.n →
  (0 < learned Lmax p k ↔ mean p k < (k.u : ℚ) / k.n)

/-- C8: L rises with `u` while `n` and the totals are fixed. -/
def C8 : Prop := ∀ (Lmax : ℚ) (p : Prior) (k k' : Counts), 0 < Lmax →
  k'.n = k.n → k'.nI = k.nI → k'.uI = k.uI → k.u < k'.u → learned Lmax p k < learned Lmax p k'

/-- C8 as it happens in use: the needed fact also counts in the total. -/
def C8_total : Prop := ∀ (Lmax : ℚ) (p : Prior) (k : Counts), 0 < Lmax → k.Ok →
  learned Lmax p k < learned Lmax p { k with u := k.u + 1, uI := k.uI + 1 }

def examplePrior : Prior := ⟨20, 1/5, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩

#guard learned (1/20) examplePrior ⟨40, 20, 40, 20⟩ = 1/260
-- A showing that was needed can lower L, because the mean rises too.
#guard learned (1/20) examplePrior ⟨41, 41, 41, 41⟩ < learned (1/20) examplePrior ⟨40, 40, 40, 40⟩
example : Counts.Ok ⟨40, 20, 40, 20⟩ := by constructor <;> norm_num

end Cairn
