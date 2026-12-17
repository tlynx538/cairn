import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-! # Selection within a budget (claims C9 to C13)

`must` is a field of the item and the score is a separate function, so nothing about scores can change what must be shown. -/

namespace Cairn

structure Item where
  id : ℕ
  tokens : ℕ
  must : Bool
deriving DecidableEq, Repr

def total (fs : List Item) : ℕ := (fs.map Item.tokens).sum

/-- Higher score first, then smaller id. -/
def Before (S : Item → ℚ) (f g : Item) : Prop := S g < S f ∨ (S f = S g ∧ f.id ≤ g.id)

instance (S : Item → ℚ) : DecidableRel (Before S) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Take each fact that still fits. Returns what was taken and what was left out. -/
def greedy : ℕ → List Item → List Item × List Item
  | _, [] => ([], [])
  | room, f :: fs =>
    if f.tokens ≤ room then
      let r := greedy (room - f.tokens) fs
      (f :: r.1, r.2)
    else
      let r := greedy room fs
      (r.1, f :: r.2)

/-- M, sorted by id. It has no score and no budget among its arguments. -/
def mustShow (C : List Item) : List Item :=
  (C.filter (·.must)).insertionSort (fun f g => f.id ≤ g.id)

def optional (S : Item → ℚ) (C : List Item) : List Item :=
  (C.filter (!·.must)).insertionSort (Before S)

/-- The budget may be negative; `Int.toNat` is `max 0`. -/
def room (B : ℤ) (C : List Item) : ℕ := (B - total (mustShow C)).toNat

def taken (S : Item → ℚ) (B : ℤ) (C : List Item) : List Item := (greedy (room B C) (optional S C)).1

def leftOut (S : Item → ℚ) (B : ℤ) (C : List Item) : List Item := (greedy (room B C) (optional S C)).2

def reply (S : Item → ℚ) (B : ℤ) (C : List Item) : List Item := mustShow C ++ taken S B C

/-- C9: what must be shown is returned, for any scores and any budget. -/
def C9 : Prop := ∀ (S : Item → ℚ) (B : ℤ) (C : List Item), ∀ f ∈ C, f.must = true → f ∈ reply S B C

theorem c9 : C9 := by
  intro S B C f hf hm
  simp [reply, mustShow, List.mem_insertionSort, hf, hm]

/-- C10: the optional part fits in the room that is left; if M fits, the whole reply fits. -/
def C10 : Prop := ∀ (S : Item → ℚ) (B : ℤ) (C : List Item),
  total (taken S B C) ≤ room B C ∧ ((total (mustShow C) : ℤ) ≤ B → (total (reply S B C) : ℤ) ≤ B)

/-- C11: if everything fits, nothing is left out. -/
def C11 : Prop := ∀ (S : Item → ℚ) (B : ℤ) (C : List Item), (total C : ℤ) ≤ B → leftOut S B C = []

/-- C12: returned and left-out facts together are exactly the candidates. With distinct candidates they are also disjoint. -/
def C12 : Prop := ∀ (S : Item → ℚ) (B : ℤ) (C : List Item), (reply S B C ++ leftOut S B C).Perm C

/-- C13: the order of the candidates changes nothing. Ids must be distinct. -/
def C13 : Prop := ∀ (S : Item → ℚ) (B : ℤ) (C C' : List Item), (C.map Item.id).Nodup → C.Perm C' →
  reply S B C = reply S B C' ∧ leftOut S B C = leftOut S B C'

-- Not a claim: a larger budget keeps earlier facts. Budget 5 returns only fact 2, budget 10 only fact 1.
private def two : List Item := [⟨1, 10, false⟩, ⟨2, 5, false⟩]
private def twoScores (f : Item) : ℚ := if f.id = 1 then 9/10 else 8/10
#guard (reply twoScores 5 two).map Item.id = [2]
#guard (reply twoScores 10 two).map Item.id = [1]
-- A fact that must be shown is returned even with a negative budget.
#guard (reply (fun _ => 0) (-1) [⟨1, 10, true⟩, ⟨2, 1, false⟩]).map Item.id = [1]

end Cairn
