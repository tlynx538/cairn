import CairnFormal.Bounds

/-! # Contradictions

`Definition Contradictions` and the `CONTRADICTS` paragraph of `docs/memory-model.tex`, as
`server/cairn/graph.py` runs them (`op_link`, `close_edge`, `op_revise`).

A `CONTRADICTS` edge is stored once, with the smaller fact first. It takes no dates, so it has
no validity interval and no waiting flag: it is in effect from the event that opens it until the
event that closes it. It is not a `DEPENDS_ON` edge, so `Dep.live` never applies to it.

Opening one sets both facts to `contradicted`. Closing the last unclosed contradiction on a
current fact sets that fact to `needs_verification`. A new text on `revise` keeps
`contradicted`. The spread of one commit never turns `contradicted` into anything else. -/

namespace Cairn

/-! ## What the spread cannot change -/

/-- A property of one record that `react` cannot break. -/
def Kept (P : Record → Prop) : Prop :=
  ∀ (hard : Bool) (r : Record) (restated : Bool) (result : Answer) (r' : Record) (h' : Bool),
    react hard r restated result = some (r', h') → P r → P r'

theorem foldWrites_keeps (P : Record → Prop) (M : Memory) (ws : List Write) (j : Nat)
    (hM : P (M j)) (hw : ∀ w ∈ ws, w.id = j → P w.record) : P (foldWrites M ws j) := by
  induction ws generalizing M with
  | nil => exact hM
  | cons w ws ih =>
    rw [foldWrites]
    apply ih
    · by_cases hj : j = w.id
      · have hr : write M w.id w.record j = w.record := by simp [write, hj]
        rw [hr]
        exact hw w (by simp) hj.symm
      · have hr : write M w.id w.record j = M j := by simp [write, hj]
        rw [hr]
        exact hM
    · intro w' hw' hid
      exact hw w' (List.mem_cons_of_mem _ hw') hid

/-- Every write of `reactions` comes from `react` on the record it replaces. -/
theorem reactions_keep (P : Record → Prop) (hP : Kept P) (all : List Dep) (restated : List Nat)
    (M : Memory) (i : Nat) (hard : Bool) (scan : List Dep) :
    ∀ w ∈ reactions all restated M i hard scan, P (M w.id) → P w.record := by
  induction scan with
  | nil => simp [reactions]
  | cons e es ih =>
    intro w hw hMw
    unfold reactions at hw
    cases hcond : e.live && e.prerequisite == i
    · simp [hcond] at hw
      exact ih w hw hMw
    · simp [hcond] at hw
      split at hw
      · exact ih w hw hMw
      · rename_i r h' hreact
        rcases List.mem_cons.mp hw with rfl | htail
        · exact hP _ _ _ _ _ _ hreact hMw
        · exact ih w htail hMw

theorem run_keeps (P : Record → Prop) (hP : Kept P) (fuel : Nat) (deps : List Dep)
    (restated : List Nat) (M : Memory) (queue : List (Nat × Bool)) (seen : List (Nat × Bool))
    (j : Nat) (hM : P (M j)) : P ((run fuel deps restated M queue seen).1 j) := by
  induction fuel generalizing M queue seen with
  | zero => simpa [run] using hM
  | succ fuel ih =>
    cases queue with
    | nil => simpa [run] using hM
    | cons p qs =>
      cases p with
      | mk i hard =>
        by_cases hs : seenEnough seen i hard
        · simpa [run, hs] using ih M qs seen hM
        · have hM1 : P (foldWrites M (reactions deps restated M i hard deps) j) :=
            foldWrites_keeps P M _ j hM fun w hw hid =>
              reactions_keep P hP deps restated M i hard deps w hw (hid ▸ hM)
          simpa [run, hs] using ih _ _ _ hM1

/-- What the named edits leave at `j`, the spread of the commit keeps. -/
theorem commit_keeps (P : Record → Prop) (hP : Kept P) (fuel : Nat) (deps : List Dep)
    (restated : List Nat) (M : Memory) (edits : List Write) (j : Nat)
    (h : P (foldWrites M edits j)) : P ((commit fuel deps restated M edits).1 j) := by
  simpa [commit] using
    run_keeps P hP fuel deps restated (foldWrites M edits) (edits.map fun w => (w.id, w.hard)) [] j h

/-- Only clearing the contradiction resolves it: a rule recomputes to `contradicted` again, and a
handwritten fact is flagged only from `recorded`. -/
theorem kept_contradicted : Kept fun r => r.truth = Truth.contradicted := by
  intro hard r restated result r' h' h hc
  unfold react at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        simp [hc, nextTruth]
      · split at h
        · rename_i hflag
          simp [hc] at hflag
        · cases h

/-- A handwritten fact that waits for a person stays that way: the spread can only flag it. -/
theorem kept_waiting :
    Kept fun r => r.hasRule = false ∧ r.truth = Truth.needsVerification := by
  intro hard r restated result r' h' h hc
  unfold react at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hrule
        simp [hc.1] at hrule
      · split at h
        · cases h
          exact ⟨hc.1, rfl⟩
        · cases h

/-! ## The edge store -/

/-- One `CONTRADICTS` row. There are no date fields: the edge takes none. -/
structure Contra where
  lo : Nat
  hi : Nat
  opened : Nat
  closedBy : Option Nat
  deriving DecidableEq, Repr

/-- The unclosed row for the pair `(lo, hi)`. -/
def Contra.is (e : Contra) (lo hi : Nat) : Bool :=
  e.lo == lo && e.hi == hi && e.closedBy.isNone

/-- An unclosed row that has `i` on one side. -/
def Contra.on (e : Contra) (i : Nat) : Bool :=
  (e.lo == i || e.hi == i) && e.closedBy.isNone

def stillContradicted (es : List Contra) (i : Nat) : Bool :=
  es.any (·.on i)

/-- Opening at event `n`. `none` refuses the operation: a fact cannot contradict itself, and a
contradiction takes no dates. An unclosed row for the pair is kept as it is. -/
def openContra (n : Nat) (es : List Contra) (a b : Nat) (validFrom validTo : Option Nat) :
    Option (List Contra) :=
  if a = b ∨ validFrom.isSome = true ∨ validTo.isSome = true then none
  else if es.any (·.is (min a b) (max a b)) then some es
  else some (es ++ [⟨min a b, max a b, n, none⟩])

theorem open_self_refused (n : Nat) (es : List Contra) (a : Nat) (vf vt : Option Nat) :
    openContra n es a a vf vt = none := by
  simp [openContra]

theorem open_from_refused (n : Nat) (es : List Contra) (a b t : Nat) (vt : Option Nat) :
    openContra n es a b (some t) vt = none := by
  simp [openContra]

theorem open_to_refused (n : Nat) (es : List Contra) (a b t : Nat) (vf : Option Nat) :
    openContra n es a b vf (some t) = none := by
  simp [openContra]

/-- The edge is symmetric: `a` against `b` and `b` against `a` store the same row. -/
theorem open_symm (n : Nat) (es : List Contra) (a b : Nat) (vf vt : Option Nat) :
    openContra n es a b vf vt = openContra n es b a vf vt := by
  unfold openContra
  rw [Nat.min_comm a b, Nat.max_comm a b]
  by_cases h : a = b
  · subst h
    rfl
  · have h' : ¬ b = a := fun hba => h hba.symm
    simp [h, h']

/-- Stored once: after opening, the pair has exactly one unclosed row, if it had at most one. -/
theorem open_once (n : Nat) (es es' : List Contra) (a b : Nat) (vf vt : Option Nat)
    (h : openContra n es a b vf vt = some es')
    (hle : es.countP (·.is (min a b) (max a b)) ≤ 1) :
    es'.countP (·.is (min a b) (max a b)) = 1 := by
  unfold openContra at h
  split at h
  · cases h
  · split at h
    · rename_i _ hany
      cases h
      have hpos : 0 < es.countP (·.is (min a b) (max a b)) := List.countP_pos_iff.mpr (by
        simpa using hany)
      omega
    · rename_i _ hany
      cases h
      have hzero : es.countP (·.is (min a b) (max a b)) = 0 := List.countP_eq_zero.mpr (by
        simpa using hany)
      rw [List.countP_append, hzero]
      simp [Contra.is]

/-- Closing at event `n` writes `n` into the unclosed row. The row remains. -/
def closeContra (n : Nat) (es : List Contra) (lo hi : Nat) : List Contra :=
  es.map fun e => if e.is lo hi then { e with closedBy := some n } else e

theorem close_closes (n : Nat) (es : List Contra) (lo hi : Nat) :
    (closeContra n es lo hi).any (·.is lo hi) = false := by
  rw [List.any_eq_false]
  intro e he
  simp only [closeContra, List.mem_map] at he
  obtain ⟨e0, _, rfl⟩ := he
  cases h0 : e0.is lo hi
  · rw [if_bool_false, h0]
    exact Bool.false_ne_true
  · rw [if_bool_true]
    simp [Contra.is]

theorem close_keeps_rows (n : Nat) (es : List Contra) (lo hi : Nat) :
    (closeContra n es lo hi).length = es.length := by
  simp [closeContra]

/-! ## What the edge does to the truth label -/

/-- Set one fact's truth label. The change is hard when the label moves. -/
def setTruth (M : Memory) (i : Nat) (t : Truth) : Write :=
  ⟨i, { M i with truth := t }, (M i).truth != t⟩

def contradictEdits (M : Memory) (a b : Nat) : List Write :=
  [setTruth M a Truth.contradicted, setTruth M b Truth.contradicted]

theorem contradictEdits_at (M : Memory) (a b j : Nat) (hab : a ≠ b) (hj : j = a ∨ j = b) :
    (foldWrites M (contradictEdits M a b) j).truth = Truth.contradicted := by
  rcases hj with rfl | rfl
  · have hba : ¬ j = b := hab
    simp [contradictEdits, foldWrites, write, setTruth, hba]
  · simp [contradictEdits, foldWrites, write, setTruth]

/-- Opening a contradiction: both facts are `contradicted` after the whole commit, whatever the
`DEPENDS_ON` edges are and whether or not they are live. -/
theorem contradict_both (fuel : Nat) (deps : List Dep) (restated : List Nat) (M : Memory)
    (a b : Nat) (hab : a ≠ b) :
    ((commit fuel deps restated M (contradictEdits M a b)).1 a).truth = Truth.contradicted ∧
      ((commit fuel deps restated M (contradictEdits M a b)).1 b).truth = Truth.contradicted :=
  ⟨commit_keeps _ kept_contradicted fuel deps restated M _ a
      (contradictEdits_at M a b a hab (Or.inl rfl)),
    commit_keeps _ kept_contradicted fuel deps restated M _ b
      (contradictEdits_at M a b b hab (Or.inr rfl))⟩

/-- After a close, a side with no unclosed contradiction left, and not retracted or expired,
waits for a person. -/
def release (M : Memory) (es : List Contra) (i : Nat) : List Write :=
  if (M i).mark == Mark.clear && !stillContradicted es i then
    [setTruth M i Truth.needsVerification]
  else
    []

/-- `es` is the store after the close. -/
def closeEdits (M : Memory) (es : List Contra) (lo hi : Nat) : List Write :=
  release M es lo ++ release M es hi

theorem release_ids (M : Memory) (es : List Contra) (i : Nat) :
    ∀ w ∈ release M es i, w.id = i := by
  unfold release
  split <;> simp [setTruth]

theorem release_at (M : Memory) (es : List Contra) (i : Nat) (hm : (M i).mark = Mark.clear)
    (hlast : stillContradicted es i = false) :
    foldWrites M (release M es i) i = { M i with truth := Truth.needsVerification } := by
  simp [release, hm, hlast, foldWrites, write, setTruth]

theorem release_kept (M : Memory) (es : List Contra) (i : Nat)
    (hstill : stillContradicted es i = true) : release M es i = [] := by
  simp [release, hstill]

theorem closeEdits_at (M : Memory) (es : List Contra) (lo hi i : Nat) (hne : lo ≠ hi)
    (hi' : i = lo ∨ i = hi) (hm : (M i).mark = Mark.clear)
    (hlast : stillContradicted es i = false) :
    (foldWrites M (closeEdits M es lo hi) i).truth = Truth.needsVerification := by
  rw [closeEdits, foldWrites_append]
  rcases hi' with rfl | rfl
  · rw [foldWrites_skip _ _ _ (fun w hw => by rw [release_ids M es hi w hw]; exact hne.symm),
      release_at M es i hm hlast]
  · simp [release, hm, hlast, foldWrites, write, setTruth]

theorem release_records (M : Memory) (es : List Contra) (k : Nat) :
    ∀ w ∈ release M es k, w.record = { M w.id with truth := Truth.needsVerification } := by
  unfold release
  split <;> simp [setTruth]

theorem closeEdits_rule (M : Memory) (es : List Contra) (lo hi i : Nat) :
    (foldWrites M (closeEdits M es lo hi) i).hasRule = (M i).hasRule := by
  apply foldWrites_keeps (fun r => r.hasRule = (M i).hasRule) M _ i rfl
  intro w hw hid
  rw [closeEdits, List.mem_append] at hw
  rcases hw with hw | hw
  · rw [release_records M es lo w hw, hid]
  · rw [release_records M es hi w hw, hid]

/-- Closing the last unclosed contradiction on a current handwritten fact leaves it
`needs_verification` after the whole commit. A fact with a rule is set the same way by the close,
and the server then recomputes its rule. -/
theorem close_last_waits (fuel : Nat) (deps : List Dep) (restated : List Nat) (M : Memory)
    (es : List Contra) (lo hi i : Nat) (hne : lo ≠ hi) (hi' : i = lo ∨ i = hi)
    (hm : (M i).mark = Mark.clear) (hlast : stillContradicted es i = false)
    (hR : (M i).hasRule = false) :
    ((commit fuel deps restated M (closeEdits M es lo hi)).1 i).truth = Truth.needsVerification :=
  (commit_keeps _ kept_waiting fuel deps restated M _ i
    ⟨(closeEdits_rule M es lo hi i).trans hR, closeEdits_at M es lo hi i hne hi' hm hlast⟩).2

/-- A side that still has another unclosed contradiction is not written by the close. -/
theorem close_skips_still (M : Memory) (es : List Contra) (lo hi i : Nat)
    (hstill : stillContradicted es i = true) :
    ∀ w ∈ closeEdits M es lo hi, w.id ≠ i := by
  intro w hw heq
  rw [closeEdits, List.mem_append] at hw
  rcases hw with hw | hw
  · have hlo : lo = i := (release_ids M es lo w hw).symm.trans heq
    subst hlo
    rw [release_kept M es lo hstill] at hw
    cases hw
  · have hhi : hi = i := (release_ids M es hi w hw).symm.trans heq
    subst hhi
    rw [release_kept M es hi hstill] at hw
    cases hw

/-- Such a side stays `contradicted` through the whole commit. -/
theorem close_keeps_other (fuel : Nat) (deps : List Dep) (restated : List Nat) (M : Memory)
    (es : List Contra) (lo hi i : Nat) (hstill : stillContradicted es i = true)
    (hc : (M i).truth = Truth.contradicted) :
    ((commit fuel deps restated M (closeEdits M es lo hi)).1 i).truth = Truth.contradicted :=
  commit_keeps _ kept_contradicted fuel deps restated M _ i
    ((foldWrites_skip M _ i (close_skips_still M es lo hi i hstill)).symm ▸ hc)

/-! ## Revise -/

/-- The truth label a new text on `revise` leaves. -/
def reviseTruth (old : Truth) : Truth :=
  if old = Truth.contradicted then Truth.contradicted else Truth.recorded

/-- A new text: a hard change that clears the person's verification. -/
def reviseEdit (M : Memory) (i : Nat) : Write :=
  ⟨i, { M i with truth := reviseTruth (M i).truth, verified := false }, true⟩

theorem revise_records (M : Memory) (i : Nat) (h : (M i).truth ≠ Truth.contradicted) :
    (reviseEdit M i).record.truth = Truth.recorded := by
  simp [reviseEdit, reviseTruth, h]

/-- Contradicted stays contradicted under `revise`, through the whole commit. -/
theorem revise_keeps_contradicted (fuel : Nat) (deps : List Dep) (restated : List Nat)
    (M : Memory) (i : Nat) (hc : (M i).truth = Truth.contradicted) :
    ((commit fuel deps restated M [reviseEdit M i]).1 i).truth = Truth.contradicted :=
  commit_keeps _ kept_contradicted fuel deps restated M _ i
    (by simp [foldWrites, write, reviseEdit, reviseTruth, hc])

-- Fact 1 is a rule over fact 0, and fact 2 is written by hand over fact 1. Contradicting facts 0
-- and 1 keeps both contradicted; the hard change flags fact 2.
#guard ((commit 8 exampleDeps [] exampleMemory (contradictEdits exampleMemory 0 1)).1 0).truth ==
  Truth.contradicted
#guard ((commit 8 exampleDeps [] exampleMemory (contradictEdits exampleMemory 0 1)).1 1).truth ==
  Truth.contradicted
#guard ((commit 8 exampleDeps [] exampleMemory (contradictEdits exampleMemory 0 1)).1 2).truth ==
  Truth.needsVerification
#guard openContra 7 [] 3 1 none none == some [⟨1, 3, 7, none⟩]
#guard openContra 8 [⟨1, 3, 7, none⟩] 1 3 none none == some [⟨1, 3, 7, none⟩]
#guard closeContra 9 [⟨1, 3, 7, none⟩] 1 3 == [⟨1, 3, 7, some 9⟩]

end Cairn
