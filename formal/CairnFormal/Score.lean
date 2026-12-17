import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

/-- Suggested values (an open decision). -/
def suggested : Caps := ⟨1/5, 1/10, 1/20, by norm_num, by norm_num, by norm_num⟩

#guard suggested.reach = 1/2
-- The assumptions can be met.
example : Terms.Ok suggested ⟨1, 0, 0, 0⟩ := by constructor <;> norm_num [suggested]

end Cairn
