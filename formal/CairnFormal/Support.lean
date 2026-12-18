import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-! ## Proofs of C1 and C3 -/

theorem foldr_max_mem (xs : List ℚ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ xs.foldr max 0 ∧ xs.foldr max 0 ≤ 1 := by
  induction xs with
  | nil => exact ⟨le_refl 0, zero_le_one⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    exact ⟨le_max_of_le_right hr.1, max_le hx.2 hr.2⟩

theorem best_mem (ls : List (Link σ)) (hv : Valid ls) (k : σ) : 0 ≤ best ls k ∧ best ls k ≤ 1 := by
  apply foldr_max_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hx
  exact hv l hl

theorem strongest_mem (ls : List (Link σ)) (hv : Valid ls) : ∀ x ∈ strongest ls, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  have hx' := List.mem_of_mem_take hx
  rw [List.mem_insertionSort, List.mem_map] at hx'
  obtain ⟨k, _, rfl⟩ := hx'
  exact best_mem ls hv k

theorem foldr_combine_mem (xs : List ℚ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ xs.foldr combine 0 ∧ xs.foldr combine 0 ≤ 1 := by
  induction xs with
  | nil => exact ⟨le_refl 0, zero_le_one⟩
  | cons x xs ih =>
    exact combine_mem (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem c1 : C1 := by
  intro σ _ ls hv
  exact foldr_combine_mem _ (strongest_mem ls hv)

theorem best_perm {ls ls' : List (Link σ)} (hp : ls.Perm ls') (k : σ) : best ls k = best ls' k :=
  ((hp.filter _).map _).foldr_eq 0

theorem c3 : C3 := by
  intro σ _ ls ls' _ hp
  have hb : best ls = best ls' := funext (best_perm hp)
  have hs : strongest ls = strongest ls' := by
    unfold strongest
    congr 1
    refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hba hab)
      (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _) ?_
    refine ((List.perm_insertionSort _ _).trans ?_).trans (List.perm_insertionSort _ _).symm
    rw [hb]
    exact ((hp.map _).dedup).map _
  rw [support, support, hs]

/-! ## Proof of C2

N combines the three largest per-key values. The three largest are the best choice: any choice of
at most three values from the list combines to no more (`top_bounds`), and the three largest are
such a choice (`top_achieved`). A list with every key's value raised, and possibly more keys, offers
every choice the first list did, each raised; so its best is no smaller. -/

/-- `x` is position by position no larger than a prefix of `y`. -/
def Below : List ℚ → List ℚ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x ≤ y ∧ Below xs ys

theorem below_trans : ∀ (xs ys zs : List ℚ), Below xs ys → Below ys zs → Below xs zs
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | _ :: xs, _ :: ys, _ :: zs, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨le_trans h1 h3, below_trans xs ys zs h2 h4⟩

theorem below_take : ∀ (n : ℕ) (xs ys : List ℚ), Below xs ys → Below (xs.take n) (ys.take n)
  | 0, _, _, _ => by simp [Below]
  | _ + 1, [], _, _ => by simp [Below]
  | _ + 1, _ :: _, [], h => h.elim
  | n + 1, _ :: xs, _ :: ys, ⟨h1, h2⟩ => by
    simp only [List.take_succ_cons]
    exact ⟨h1, below_take n xs ys h2⟩

theorem below_self_cons : ∀ (a : ℚ) (L : List ℚ), (a :: L).Pairwise (· ≥ ·) → Below L (a :: L)
  | _, [], _ => trivial
  | a, b :: L, h => by
    have hab : a ≥ b := List.rel_of_pairwise_cons h (by simp)
    exact ⟨hab, below_self_cons b L h.of_cons⟩

/-- A sublist of a list sorted from largest to smallest is position by position no larger. -/
theorem below_sorted {t L : List ℚ} (h : t.Sublist L) (hs : L.Pairwise (· ≥ ·)) : Below t L := by
  induction h with
  | slnil => trivial
  | cons a _ ih => exact below_trans _ _ _ (ih hs.of_cons) (below_self_cons a _ hs)
  | cons_cons a _ ih => exact ⟨le_refl a, ih hs.of_cons⟩

theorem combine_mono {a b c d : ℚ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : c ≤ 1) (hd : d ≤ 1)
    (hac : a ≤ c) (hbd : b ≤ d) : combine a b ≤ combine c d := by
  unfold combine
  nlinarith [mul_le_mul (sub_le_sub_left hac 1) (sub_le_sub_left hbd 1) (by linarith) (by linarith)]

def InUnit (xs : List ℚ) : Prop := ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1

theorem inUnit_tail {x : ℚ} {xs : List ℚ} (h : InUnit (x :: xs)) : InUnit xs :=
  fun y hy => h y (by simp [hy])

theorem combine_below : ∀ (xs ys : List ℚ), Below xs ys → InUnit xs → InUnit ys →
    xs.foldr combine 0 ≤ ys.foldr combine 0
  | [], ys, _, _, hy => (foldr_combine_mem ys hy).1
  | _ :: _, [], h, _, _ => h.elim
  | x :: xs, y :: ys, ⟨h1, h2⟩, hx, hy => by
    have ih := combine_below xs ys h2 (inUnit_tail hx) (inUnit_tail hy)
    exact combine_mono (hx x (by simp)).1 (foldr_combine_mem xs (inUnit_tail hx)).1
      (hy y (by simp)).2 (foldr_combine_mem ys (inUnit_tail hy)).2 h1 ih

instance : LeftCommutative combine := ⟨fun a b c => by unfold combine; ring⟩

theorem combine_perm {xs ys : List ℚ} (h : xs.Perm ys) : xs.foldr combine 0 = ys.foldr combine 0 :=
  h.foldr_eq 0

/-- The combined three largest. -/
def top (xs : List ℚ) : ℚ := ((xs.insertionSort (· ≥ ·)).take 3).foldr combine 0

theorem inUnit_sort {xs : List ℚ} (h : InUnit xs) : InUnit ((xs.insertionSort (· ≥ ·)).take 3) :=
  fun x hx => h x ((List.mem_insertionSort _).mp (List.mem_of_mem_take hx))

/-- No choice of at most three values combines to more than the three largest. -/
theorem top_bounds (xs : List ℚ) (hx : InUnit xs) (s : List ℚ) (hs : s.Sublist xs)
    (hl : s.length ≤ 3) : s.foldr combine 0 ≤ top xs := by
  obtain ⟨t, hts, htL⟩ := hs.subperm.trans (List.perm_insertionSort (· ≥ ·) xs).symm.subperm
  have hb := below_take 3 _ _ (below_sorted htL (List.pairwise_insertionSort _ _))
  rw [List.take_of_length_le (by rw [hts.length_eq]; exact hl)] at hb
  rw [← combine_perm hts]
  exact combine_below _ _ hb (fun x hx' => hx x (hs.subset (hts.subset hx'))) (inUnit_sort hx)

/-- The three largest are a choice of at most three values. -/
theorem top_achieved (xs : List ℚ) :
    ∃ s : List ℚ, s.Sublist xs ∧ s.length ≤ 3 ∧ top xs = s.foldr combine 0 := by
  obtain ⟨s, hs, hsub⟩ := ((List.take_sublist 3 _).subperm).trans
    (List.perm_insertionSort (· ≥ ·) xs).subperm
  refine ⟨s, hsub, ?_, ?_⟩
  · rw [hs.length_eq]; exact List.length_take_le _ _
  · rw [top, combine_perm hs]

theorem le_foldr_max {x : ℚ} {ys : List ℚ} (h : x ∈ ys) : x ≤ ys.foldr max 0 := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

theorem foldr_max_nonneg (ys : List ℚ) : 0 ≤ ys.foldr max 0 := by
  induction ys with
  | nil => exact le_refl 0
  | cons y ys ih => exact le_max_of_le_right ih

theorem best_le (ls ls' : List (Link σ)) (hr : Raises ls ls') (k : σ) : best ls k ≤ best ls' k := by
  unfold best
  induction ls with
  | nil => exact foldr_max_nonneg _
  | cons l ls ih =>
    have ih' := ih (fun l0 hl0 => hr l0 (by simp [hl0]))
    by_cases hk : l.key = k
    · obtain ⟨l', hl', hkey, hx⟩ := hr l (by simp)
      rw [List.filter_cons_of_pos (by simpa using hk), List.map_cons, List.foldr_cons]
      refine max_le (le_trans hx (le_foldr_max ?_)) ih'
      simp only [List.mem_map, List.mem_filter]
      exact ⟨l', ⟨hl', by simp [hkey, hk]⟩, rfl⟩
    · rw [List.filter_cons_of_neg (by simpa using hk)]
      exact ih'

theorem map_combine_le {κ : Type} (f g : κ → ℚ) : ∀ (ks : List κ),
    (∀ k ∈ ks, 0 ≤ f k ∧ f k ≤ g k ∧ g k ≤ 1) →
    (ks.map f).foldr combine 0 ≤ (ks.map g).foldr combine 0
  | [], _ => le_refl _
  | k :: ks, h => by
    have hk := h k (by simp)
    have ih := map_combine_le f g ks (fun j hj => h j (by simp [hj]))
    have hf : InUnit (ks.map f) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := h j (by simp [hj]); exact ⟨this.1, by linarith [this.2.1, this.2.2]⟩
    have hg : InUnit (ks.map g) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := h j (by simp [hj]); exact ⟨by linarith [this.1, this.2.1], this.2.2⟩
    simp only [List.map_cons, List.foldr_cons]
    exact combine_mono hk.1 (foldr_combine_mem _ hf).1 hk.2.2 (foldr_combine_mem _ hg).2 hk.2.1 ih

theorem c2 : C2 := by
  intro σ _ ls ls' hv hv' hr
  show top _ ≤ top _
  obtain ⟨s, hs, hl, heq⟩ := top_achieved ((ls.map Link.key).dedup.map (best ls))
  rw [heq]
  obtain ⟨K0, hK0, rfl⟩ := List.sublist_map_iff.mp hs
  have hsub : K0 ⊆ (ls'.map Link.key).dedup := by
    intro k hk
    have hk' := List.mem_dedup.mp (hK0.subset hk)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨l', hl', hkey, _⟩ := hr l hl
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨l', hl', hkey⟩)
  obtain ⟨K1, hK1, hK1sub⟩ := List.subperm_of_subset ((List.nodup_dedup _).sublist hK0) hsub
  have hstep : (K0.map (best ls)).foldr combine 0 ≤ (K0.map (best ls')).foldr combine 0 :=
    map_combine_le _ _ K0 fun k _ =>
      ⟨(best_mem ls hv k).1, best_le ls ls' hr k, (best_mem ls' hv' k).2⟩
  refine le_trans hstep ?_
  rw [← combine_perm (hK1.map (best ls'))]
  refine top_bounds _ ?_ _ (hK1sub.map _) ?_
  · intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact best_mem ls' hv' k
  · rw [List.length_map, hK1.length_eq, ← List.length_map (best ls)]
    exact hl

-- The definition computes. Same key: only the larger counts. Four keys: only three count.
#guard support ([] : List (Link ℕ)) = 0
#guard support [⟨1, 1/2⟩, ⟨1, 1/4⟩] = 1/2
#guard support [⟨1, 1/2⟩, ⟨2, 1/2⟩] = 3/4
#guard support [⟨1, 1/2⟩, ⟨2, 1/2⟩, ⟨3, 1/2⟩, ⟨4, 1/2⟩] = 7/8

end Cairn
