import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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

/-- The share `(r - m) / (r + m)` that `L` scales. -/
theorem share_lt_one {r m : ℚ} (hr : 0 < r) (hm : 0 < m) : |(r - m) / (r + m)| < 1 := by
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- A larger `r` against the same, or a smaller, `m` gives a larger share: compare `r * m'` with `r' * m`. -/
theorem share_lt {r m r' m' : ℚ} (hr : 0 < r) (hm : 0 < m) (hr' : 0 < r') (hm' : 0 < m')
    (h : r * m' < r' * m) : (r - m) / (r + m) < (r' - m') / (r' + m') := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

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

theorem c7_bound : C7_bound := by
  intro Lmax p k hL
  have h := share_lt_one (rate_pos p k) (mean_pos p k)
  rw [abs_lt] at h ⊢
  rw [learned]
  constructor <;> nlinarith [h.1, h.2]

theorem c7_zero : C7_zero := by
  intro Lmax p k hk hn
  have hu : k.u = 0 := by have := hk.u_le_n; omega
  have hr : rate p k = mean p k := by
    have := p.s_pos
    rw [rate, hu, hn]
    push_cast
    field_simp
    ring
  rw [learned, hr, sub_self, zero_div, mul_zero]

theorem c7_sign : C7_sign := by
  intro Lmax p k hL hn
  have hn' : (0 : ℚ) < k.n := by exact_mod_cast hn
  have hd := learned_divisor_pos p k
  have hm := mean_pos p k
  have hs := p.s_pos
  rw [learned, mul_pos_iff_of_pos_left hL, lt_div_iff₀ hn']
  constructor
  · intro h
    have h1 : 0 < rate p k - mean p k := by
      by_cases h0 : 0 < rate p k - mean p k
      · exact h0
      · have : (rate p k - mean p k) / (rate p k + mean p k) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
        linarith
    have h2 : mean p k * (k.n + p.s) < k.u + p.s * mean p k := by
      have : mean p k < rate p k := by linarith
      rwa [rate, lt_div_iff₀ (rate_divisor_pos p k)] at this
    nlinarith
  · intro h
    have h2 : mean p k < rate p k := by
      rw [rate, lt_div_iff₀ (rate_divisor_pos p k)]
      nlinarith
    exact div_pos (by linarith) hd

theorem c8 : C8 := by
  intro Lmax p k k' hL hn hnI huI hu
  have hm : mean p k' = mean p k := by rw [mean, mean, hnI, huI]
  have hu' : (k.u : ℚ) < k'.u := by exact_mod_cast hu
  have hr : rate p k < rate p k' := by
    rw [rate, rate, hm, hn, div_lt_div_iff_of_pos_right (rate_divisor_pos p k)]
    linarith
  unfold learned
  apply mul_lt_mul_of_pos_left _ hL
  rw [hm]
  exact share_lt (rate_pos p k) (mean_pos p k) (rate_pos p k') (mean_pos p k)
    (mul_lt_mul_of_pos_right hr (mean_pos p k))

theorem c8_total : C8_total := by
  intro Lmax p k hL hk
  have hD := mean_divisor_pos p k
  have hs := p.s_pos
  have hsr : 0 < p.s0 * p.r0 := mul_pos p.s0_pos p.r0_pos
  have huI : (k.u : ℚ) ≤ k.uI := by exact_mod_cast hk.u_le_uI
  have hm' : mean p { k with u := k.u + 1, uI := k.uI + 1 } =
      (k.uI + 1 + p.s0 * p.r0) / (k.nI + p.s0) := by
    simp only [mean]; push_cast; ring
  have hmk : mean p k = (k.uI + p.s0 * p.r0) / (k.nI + p.s0) := rfl
  -- the needed fact raises the mean less than it raises this kind's count
  have hcross : (k.u : ℚ) * mean p { k with u := k.u + 1, uI := k.uI + 1 } < (k.u + 1) * mean p k := by
    rw [hm', hmk, mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hD]
    nlinarith
  have hr' : rate p { k with u := k.u + 1, uI := k.uI + 1 } =
      (k.u + 1 + p.s * mean p { k with u := k.u + 1, uI := k.uI + 1 }) / (k.n + p.s) := by
    simp only [rate]; push_cast; ring
  have hrk : rate p k = (k.u + p.s * mean p k) / (k.n + p.s) := rfl
  unfold learned
  apply mul_lt_mul_of_pos_left _ hL
  apply share_lt (rate_pos p k) (mean_pos p k) (rate_pos p _) (mean_pos p _)
  rw [hr', hrk, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right (rate_divisor_pos p k)]
  nlinarith [mean_pos p k, mean_pos p { k with u := k.u + 1, uI := k.uI + 1 }]

end Cairn
