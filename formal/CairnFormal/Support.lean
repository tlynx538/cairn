import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-! # N: support from linked facts (claims C1 to C3) -/

namespace Cairn

/-- Combine two independent supports. -/
def combine (a b : ℚ) : ℚ := 1 - (1 - a) * (1 - b)

theorem combine_mem {a b : ℚ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ combine a b ∧ combine a b ≤ 1 := by
  unfold combine
  constructor <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2),
      mul_nonneg hb.1 (sub_nonneg.mpr ha.2), ha.1]

theorem le_combine {a b : ℚ} (ha : a ≤ 1) (hb : 0 ≤ b) : a ≤ combine a b := by
  unfold combine
  nlinarith [mul_nonneg hb (sub_nonneg.mpr ha)]

/-- A link to a neighbour: one source key, and `x = w * D(neighbour)`. -/
structure Link (σ : Type) where
  key : σ
  x : ℚ

variable {σ : Type} [DecidableEq σ]

/-- The largest `x` among the links with this source key. -/
def best (ls : List (Link σ)) (k : σ) : ℚ :=
  ((ls.filter (fun l => l.key = k)).map Link.x).foldr max 0

/-- The three largest values, one per source key. -/
def strongest (ls : List (Link σ)) : List ℚ :=
  (((ls.map Link.key).dedup.map (best ls)).insertionSort (· ≥ ·)).take 3

/-- N. -/
def support (ls : List (Link σ)) : ℚ := (strongest ls).foldr combine 0

def Valid (ls : List (Link σ)) : Prop := ∀ l ∈ ls, 0 ≤ l.x ∧ l.x ≤ 1

/-- `ls'` has every link of `ls`, possibly stronger, and possibly more links. -/
def Raises (ls ls' : List (Link σ)) : Prop :=
  ∀ l ∈ ls, ∃ l' ∈ ls', l'.key = l.key ∧ l.x ≤ l'.x

/-- C1: N is between 0 and 1. -/
def C1 : Prop := ∀ (σ : Type) [DecidableEq σ] (ls : List (Link σ)),
  Valid ls → 0 ≤ support ls ∧ support ls ≤ 1

/-- C2: adding a link, or raising some `x`, never lowers N. -/
def C2 : Prop := ∀ (σ : Type) [DecidableEq σ] (ls ls' : List (Link σ)),
  Valid ls → Valid ls' → Raises ls ls' → support ls ≤ support ls'

/-- C3: N does not depend on the order of the links. -/
def C3 : Prop := ∀ (σ : Type) [DecidableEq σ] (ls ls' : List (Link σ)),
  Valid ls → ls.Perm ls' → support ls = support ls'

-- The definition computes. Same key: only the larger counts. Four keys: only three count.
#guard support ([] : List (Link ℕ)) = 0
#guard support [⟨1, 1/2⟩, ⟨1, 1/4⟩] = 1/2
#guard support [⟨1, 1/2⟩, ⟨2, 1/2⟩] = 3/4
#guard support [⟨1, 1/2⟩, ⟨2, 1/2⟩, ⟨3, 1/2⟩, ⟨4, 1/2⟩] = 7/8

end Cairn
