import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # S = D + a*N + P + L (claims C4 to C6) -/

namespace Cairn

def clip01 (x : ℚ) : ℚ := max 0 (min x 1)

/-- The meaning part of D. It is only used with `c0 < c1`: in Lean `x / 0 = 0`, so a bad calibration would not show up as an error. -/
def meaning (c0 c1 cos : ℚ) : ℚ := clip01 ((cos - c0) / (c1 - c0))

/-- D: the fact's own relevance. `V` is the meaning part, `X` the share of question words found. -/
def relevance (b V X : ℚ) : ℚ := b * V + (1 - b) * X

structure Caps where
  a : ℚ
  Pmax : ℚ
  Lmax : ℚ
  a_nonneg : 0 ≤ a
  Pmax_nonneg : 0 ≤ Pmax
  Lmax_nonneg : 0 ≤ Lmax

/-- The four terms of one fact. -/
structure Terms where
  D : ℚ
  N : ℚ
  P : ℚ
  L : ℚ

/-- Every term is in its range. `L` may reach its limit here, which is weaker than what C7 gives. -/
structure Terms.Ok (c : Caps) (t : Terms) : Prop where
  D : 0 ≤ t.D ∧ t.D ≤ 1
  N : 0 ≤ t.N ∧ t.N ≤ 1
  P : -c.Pmax ≤ t.P ∧ t.P ≤ c.Pmax
  L : -c.Lmax ≤ t.L ∧ t.L ≤ c.Lmax

/-- The score without the learned part. -/
def Terms.base (c : Caps) (t : Terms) : ℚ := t.D + c.a * t.N + t.P

/-- S. -/
def Terms.score (c : Caps) (t : Terms) : ℚ := t.base c + t.L

/-- How large a relevance gap the other terms can reverse. -/
def Caps.reach (c : Caps) : ℚ := c.a + 2 * (c.Pmax + c.Lmax)

/-- C4: the range of S. -/
def C4 : Prop := ∀ (c : Caps) (t : Terms), t.Ok c →
  -(c.Pmax + c.Lmax) ≤ t.score c ∧ t.score c ≤ 1 + c.a + c.Pmax + c.Lmax

/-- C5: a relevance gap above the reach always wins. -/
def C5 : Prop := ∀ (c : Caps) (t u : Terms), t.Ok c → u.Ok c →
  c.reach < t.D - u.D → u.score c < t.score c

/-- C5, tight: a gap equal to the reach can be cancelled completely. -/
def C5_tight : Prop := ∀ c : Caps, c.reach ≤ 1 →
  ∃ t u : Terms, t.Ok c ∧ u.Ok c ∧ t.D - u.D = c.reach ∧ t.score c = u.score c

/-- C6: learning cannot reverse a difference above `2 * Lmax`. -/
def C6 : Prop := ∀ (c : Caps) (t u : Terms), t.Ok c → u.Ok c →
  2 * c.Lmax < t.base c - u.base c → u.score c < t.score c

/-! ## Proofs of C4 to C6

These hold for any weights within the ranges `Caps` states, not only for `suggested`. They describe
the proposed score: the server ranks `search` results by reciprocal rank fusion (`TUNE` in
`server/cairn/retrieval.py`), not by S. -/

theorem aN_mem (c : Caps) (t : Terms) (h : t.Ok c) : 0 ≤ c.a * t.N ∧ c.a * t.N ≤ c.a :=
  ⟨mul_nonneg c.a_nonneg h.N.1, by nlinarith [c.a_nonneg, h.N.1, h.N.2]⟩

theorem c4 : C4 := by
  intro c t h
  have := aN_mem c t h
  unfold Terms.score Terms.base
  constructor <;> linarith [h.D.1, h.D.2, h.P.1, h.P.2, h.L.1, h.L.2]

theorem c5 : C5 := by
  intro c t u ht hu hgap
  have h1 := aN_mem c t ht
  have h2 := aN_mem c u hu
  unfold Caps.reach at hgap
  unfold Terms.score Terms.base
  linarith [ht.P.1, hu.P.2, ht.L.1, hu.L.2]

theorem c5_tight : C5_tight := by
  intro c hr
  have hreach : 0 ≤ c.reach := by
    unfold Caps.reach; linarith [c.a_nonneg, c.Pmax_nonneg, c.Lmax_nonneg]
  refine ⟨⟨c.reach, 0, -c.Pmax, -c.Lmax⟩, ⟨0, 1, c.Pmax, c.Lmax⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨hreach, hr⟩, ⟨le_refl 0, zero_le_one⟩, ⟨le_refl _, by linarith [c.Pmax_nonneg]⟩,
      ⟨le_refl _, by linarith [c.Lmax_nonneg]⟩⟩
  · exact ⟨⟨le_refl 0, zero_le_one⟩, ⟨zero_le_one, le_refl 1⟩,
      ⟨by linarith [c.Pmax_nonneg], le_refl _⟩, ⟨by linarith [c.Lmax_nonneg], le_refl _⟩⟩
  · simp
  · simp only [Terms.score, Terms.base, Caps.reach]; ring

theorem c6 : C6 := by
  intro c t u ht hu hgap
  unfold Terms.score
  linarith [ht.L.1, hu.L.2]

/-- Suggested values (an open decision). -/
def suggested : Caps := ⟨1/5, 1/10, 1/20, by norm_num, by norm_num, by norm_num⟩

#guard suggested.reach = 1/2
-- The assumptions can be met.
example : Terms.Ok suggested ⟨1, 0, 0, 0⟩ := by constructor <;> norm_num [suggested]

end Cairn
