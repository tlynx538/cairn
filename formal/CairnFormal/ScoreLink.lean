import CairnFormal.Score
import CairnFormal.Support
import CairnFormal.Learn

/-! # The real N and L meet what C4 to C6 assume

`Score.lean` takes the four terms as numbers in their ranges. Here they are built from the
definitions: D from `relevance` and `meaning`, N from `support`, L from `learned`. C1 puts N in
`[0, 1]`, and the bound behind C7 keeps L within `Lmax`, so C4 to C6 hold for the computed terms.
P has no definition yet; its range is assumed. -/

namespace Cairn

theorem clip01_mem (x : ℚ) : 0 ≤ clip01 x ∧ clip01 x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem meaning_mem (c0 c1 cos : ℚ) : 0 ≤ meaning c0 c1 cos ∧ meaning c0 c1 cos ≤ 1 :=
  clip01_mem _

theorem relevance_mem {b V X : ℚ} (hb : 0 ≤ b ∧ b ≤ 1) (hV : 0 ≤ V ∧ V ≤ 1) (hX : 0 ≤ X ∧ X ≤ 1) :
    0 ≤ relevance b V X ∧ relevance b V X ≤ 1 := by
  unfold relevance
  constructor <;> nlinarith [mul_nonneg hb.1 hV.1, mul_nonneg (sub_nonneg.mpr hb.2) hX.1,
    mul_le_mul_of_nonneg_left hV.2 hb.1, mul_le_mul_of_nonneg_left hX.2 (sub_nonneg.mpr hb.2)]

/-- L stays within its limit for every `Lmax ≥ 0`, including 0. -/
theorem learned_mem (Lmax : ℚ) (hL : 0 ≤ Lmax) (p : Prior) (k : Counts) :
    -Lmax ≤ learned Lmax p k ∧ learned Lmax p k ≤ Lmax := by
  have h := share_lt_one (rate_pos p k) (mean_pos p k)
  rw [abs_lt] at h
  unfold learned
  constructor <;> nlinarith [h.1, h.2]

/-- The terms of one fact, from the definitions. -/
def termsOf {σ : Type} [DecidableEq σ] (b V X : ℚ) (ls : List (Link σ)) (P Lmax : ℚ) (p : Prior)
    (k : Counts) : Terms :=
  ⟨relevance b V X, support ls, P, learned Lmax p k⟩

theorem termsOf_ok {σ : Type} [DecidableEq σ] (c : Caps) (b V X : ℚ) (ls : List (Link σ)) (P : ℚ)
    (p : Prior) (k : Counts) (hb : 0 ≤ b ∧ b ≤ 1) (hV : 0 ≤ V ∧ V ≤ 1) (hX : 0 ≤ X ∧ X ≤ 1)
    (hv : Valid ls) (hP : -c.Pmax ≤ P ∧ P ≤ c.Pmax) : (termsOf b V X ls P c.Lmax p k).Ok c :=
  ⟨relevance_mem hb hV hX, c1 σ ls hv, hP, learned_mem c.Lmax c.Lmax_nonneg p k⟩

/-- C5 for computed terms, with the meaning part taken from `meaning`. -/
theorem c5_computed {σ : Type} [DecidableEq σ] (c : Caps) (b X X' c0 c1 cos cos' : ℚ)
    (ls ls' : List (Link σ)) (P P' : ℚ) (p : Prior) (k k' : Counts) (hb : 0 ≤ b ∧ b ≤ 1)
    (hX : 0 ≤ X ∧ X ≤ 1) (hX' : 0 ≤ X' ∧ X' ≤ 1) (hv : Valid ls) (hv' : Valid ls')
    (hP : -c.Pmax ≤ P ∧ P ≤ c.Pmax) (hP' : -c.Pmax ≤ P' ∧ P' ≤ c.Pmax)
    (hgap : c.reach < relevance b (meaning c0 c1 cos) X - relevance b (meaning c0 c1 cos') X') :
    (termsOf b (meaning c0 c1 cos') X' ls' P' c.Lmax p k').score c <
      (termsOf b (meaning c0 c1 cos) X ls P c.Lmax p k).score c :=
  c5 c _ _ (termsOf_ok c b _ X ls P p k hb (meaning_mem _ _ _) hX hv hP)
    (termsOf_ok c b _ X' ls' P' p k' hb (meaning_mem _ _ _) hX' hv' hP') hgap

end Cairn
