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

/-! ## Proofs of C10 to C13 -/

theorem total_cons (f : Item) (fs : List Item) : total (f :: fs) = f.tokens + total fs := by
  simp [total]

theorem total_append (fs gs : List Item) : total (fs ++ gs) = total fs + total gs := by
  simp [total]

theorem total_perm {fs gs : List Item} (h : fs.Perm gs) : total fs = total gs :=
  List.Perm.sum_nat (h.map _)

/-- What greedy takes fits in the room it was given. -/
theorem greedy_fits : ∀ (r : ℕ) (fs : List Item), total (greedy r fs).1 ≤ r
  | _, [] => by simp [greedy, total]
  | r, f :: fs => by
    unfold greedy
    split
    · rename_i hf
      have := greedy_fits (r - f.tokens) fs
      simp only [total_cons]
      omega
    · exact greedy_fits r fs

/-- Greedy splits its input: what it takes and what it leaves are the input, rearranged. -/
theorem greedy_perm : ∀ (r : ℕ) (fs : List Item), ((greedy r fs).1 ++ (greedy r fs).2).Perm fs
  | _, [] => by simp [greedy]
  | r, f :: fs => by
    unfold greedy
    split
    · exact (greedy_perm (r - f.tokens) fs).cons f
    · exact List.perm_middle.trans ((greedy_perm r fs).cons f)

/-- When everything fits, greedy leaves nothing out. -/
theorem greedy_all : ∀ (r : ℕ) (fs : List Item), total fs ≤ r → (greedy r fs).2 = []
  | _, [], _ => by simp [greedy]
  | r, f :: fs, h => by
    rw [total_cons] at h
    unfold greedy
    split
    · exact greedy_all (r - f.tokens) fs (by omega)
    · omega

theorem total_split (C : List Item) :
    total C = total (mustShow C) + total (optional (fun _ => 0) C) := by
  rw [mustShow, optional, total_perm (List.perm_insertionSort _ _),
    total_perm (List.perm_insertionSort _ _), ← total_append]
  exact (total_perm (List.filter_append_perm (·.must) C)).symm

theorem total_optional (S T : Item → ℚ) (C : List Item) : total (optional S C) = total (optional T C) := by
  rw [optional, optional, total_perm (List.perm_insertionSort _ _),
    total_perm (List.perm_insertionSort _ _)]

theorem c10 : C10 := by
  intro S B C
  refine ⟨greedy_fits _ _, fun hM => ?_⟩
  have h1 := greedy_fits (room B C) (optional S C)
  have h2 : ((room B C : ℕ) : ℤ) = B - total (mustShow C) := by
    rw [room, Int.toNat_of_nonneg (by omega)]
  rw [reply, total_append, taken]
  push_cast
  omega

theorem c11 : C11 := by
  intro S B C hC
  apply greedy_all
  have hs := total_split C
  rw [total_optional (fun _ => 0) S] at hs
  have h2 : ((room B C : ℕ) : ℤ) = B - total (mustShow C) := by
    rw [room, Int.toNat_of_nonneg (by omega)]
  omega

theorem c12 : C12 := by
  intro S B C
  rw [reply, leftOut, taken, List.append_assoc]
  refine List.Perm.trans ?_ (List.filter_append_perm (·.must) C)
  refine List.Perm.append (List.perm_insertionSort _ _) ?_
  exact (greedy_perm _ _).trans (List.perm_insertionSort _ _)

instance byId : Std.Total (fun f g : Item => f.id ≤ g.id) := ⟨fun _ _ => Nat.le_total _ _⟩
instance byIdTrans : IsTrans Item (fun f g => f.id ≤ g.id) := ⟨fun _ _ _ => Nat.le_trans⟩

instance beforeTotal (S : Item → ℚ) : Std.Total (Before S) := by
  refine ⟨fun f g => ?_⟩
  rcases lt_trichotomy (S f) (S g) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases Nat.le_total f.id g.id with hi | hi
    · exact Or.inl (Or.inr ⟨h, hi⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
  · exact Or.inl (Or.inl h)

instance beforeTrans (S : Item → ℚ) : IsTrans Item (Before S) := by
  refine ⟨fun f g h hfg hgh => ?_⟩
  rcases hfg with h1 | ⟨h1, i1⟩ <;> rcases hgh with h2 | ⟨h2, i2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (by rw [← h2]; exact h1)
  · exact Or.inl (by rw [h1]; exact h2)
  · exact Or.inr ⟨h1.trans h2, Nat.le_trans i1 i2⟩

theorem c13 : C13 := by
  intro S B C C' hnd hp
  have hsame : ∀ a b : Item, a ∈ C → b ∈ C' → a.id = b.id → a = b := fun a b ha hb hid =>
    List.inj_on_of_nodup_map hnd ha (hp.symm.mem_iff.mp hb) hid
  have hM : mustShow C = mustShow C' := by
    refine List.Perm.eq_of_pairwise ?_ (List.pairwise_insertionSort _ _)
      (List.pairwise_insertionSort _ _)
      (((List.perm_insertionSort _ _).trans (hp.filter _)).trans (List.perm_insertionSort _ _).symm)
    intro a b ha hb hab hba
    rw [mustShow, List.mem_insertionSort, List.mem_filter] at ha
    rw [mustShow, List.mem_insertionSort, List.mem_filter] at hb
    exact hsame a b ha.1 hb.1 (Nat.le_antisymm hab hba)
  have hO : optional S C = optional S C' := by
    refine List.Perm.eq_of_pairwise ?_ (List.pairwise_insertionSort _ _)
      (List.pairwise_insertionSort _ _)
      (((List.perm_insertionSort _ _).trans (hp.filter _)).trans (List.perm_insertionSort _ _).symm)
    intro a b ha hb hab hba
    rw [optional, List.mem_insertionSort, List.mem_filter] at ha
    rw [optional, List.mem_insertionSort, List.mem_filter] at hb
    refine hsame a b ha.1 hb.1 ?_
    rcases hab with h1 | ⟨h1, i1⟩ <;> rcases hba with h2 | ⟨h2, i2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
    · rw [h1] at h2; exact absurd h2 (lt_irrefl _)
    · exact Nat.le_antisymm i1 i2
  have hR : room B C = room B C' := by rw [room, room, hM]
  exact ⟨by rw [reply, reply, taken, taken, hM, hO, hR], by rw [leftOut, leftOut, hO, hR]⟩

-- Not a claim: a larger budget keeps earlier facts. Budget 5 returns only fact 2, budget 10 only fact 1.
private def two : List Item := [⟨1, 10, false⟩, ⟨2, 5, false⟩]
private def twoScores (f : Item) : ℚ := if f.id = 1 then 9/10 else 8/10
#guard (reply twoScores 5 two).map Item.id = [2]
#guard (reply twoScores 10 two).map Item.id = [1]
-- A fact that must be shown is returned even with a negative budget.
#guard (reply (fun _ => 0) (-1) [⟨1, 10, true⟩, ⟨2, 1, false⟩]).map Item.id = [1]

end Cairn
