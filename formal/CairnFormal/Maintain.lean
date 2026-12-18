import CairnFormal.Rules

/-! # How a change spreads

One commit in `docs/memory-model.tex`: named edits are applied, then live `DEPENDS_ON`
edges are followed from the prerequisite back to the dependent. A handwritten conclusion
is flagged only by a hard change. A rule is recomputed from the two truth rules.

`fuel` stops the walk, as the server stops at depth 50. Running out of fuel ends the walk
early. It does not let the walk leave the dependency cone. -/

namespace Cairn

/-- The fields a commit can change. `cached` is the rule value last written. -/
structure Record where
  truth : Truth
  phase : Phase
  mark : Mark
  outOfTime : Bool
  hasRule : Bool
  anyOpenRule : Bool
  verified : Bool
  cached : Answer
  deriving DecidableEq, Repr

def Record.asInput (r : Record) : Input where
  mark := r.mark
  outOfTime := r.outOfTime
  truth := r.truth
  phase := r.phase

abbrev Memory := Nat → Record

def write (M : Memory) (i : Nat) (r : Record) : Memory :=
  fun j => if j = i then r else M j

/-- `dependent` depends on `prerequisite`. The edge spreads change only while `live`. -/
structure Dep where
  dependent : Nat
  prerequisite : Nat
  live : Bool
  deriving DecidableEq, Repr

/-- One write performed by a commit. `hard` is the hardness of the change just written. -/
structure Write where
  id : Nat
  record : Record
  hard : Bool
  deriving DecidableEq, Repr

/-- `g` is `f`, or a fact that depends on `f` through live `DEPENDS_ON` edges. -/
inductive Downstream (deps : List Dep) : Nat → Nat → Prop where
  | refl (i : Nat) : Downstream deps i i
  | step (e : Dep) (he : e ∈ deps) (hl : e.live = true)
      (h : Downstream deps e.prerequisite f) : Downstream deps e.dependent f

theorem Downstream.trans {deps : List Dep} {a b c : Nat}
    (h1 : Downstream deps a b) (h2 : Downstream deps b c) : Downstream deps a c := by
  induction h1 with
  | refl => exact h2
  | step e he hl _ ih => exact Downstream.step e he hl (ih h2)

theorem Downstream.mono {deps : List Dep} {e : Dep} {a b : Nat}
    (h : Downstream deps a b) : Downstream (e :: deps) a b := by
  induction h with
  | refl => exact Downstream.refl _
  | step edge he hl h ih => exact Downstream.step edge (List.mem_cons_of_mem _ he) hl ih

def inputList (deps : List Dep) (M : Memory) (d : Nat) : List Input :=
  deps.filterMap fun e =>
    if e.live && e.dependent == d then some (M e.prerequisite).asInput else none

def ruleAnswer (r : Record) (xs : List Input) : Answer :=
  let o := xs.countP Input.isO
  let u := xs.countP Input.isU
  if r.anyOpenRule then anyOpen o u xs.length else allClosed o u xs.length

def marked (ids : List Nat) (i : Nat) : Bool :=
  ids.any (· == i)

/-- What a changed prerequisite does to one dependent. `none` means the dependent is left alone
and not walked past. -/
def react (hard : Bool) (r : Record) (restated : Bool) (result : Answer) : Option (Record × Bool) :=
  if r.mark != Mark.clear then
    none
  else if r.hasRule && (result == r.cached && nextTruth r.truth result == r.truth) then
    none
  else if r.hasRule then
    some ({ r with truth := nextTruth r.truth result, cached := result },
      !(result == r.cached && nextTruth r.truth result == Truth.recorded))
  else if hard && r.truth == Truth.recorded && !restated then
    some ({ r with truth := Truth.needsVerification }, true)
  else
    none

theorem react_keeps_verified (hard : Bool) (r : Record) (restated : Bool) (result : Answer)
    (r' : Record) (h' : Bool) (h : react hard r restated result = some (r', h')) :
    r'.verified = r.verified := by
  unfold react at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        rfl
      · split at h
        · cases h
          rfl
        · cases h

/-- A fact without a rule is flagged only by a hard change, and only when it was recorded and
this commit did not revise or verify it. -/
theorem react_nonrule (hard : Bool) (r : Record) (restated : Bool) (result : Answer)
    (hR : r.hasRule = false) (hM : r.mark = Mark.clear) :
    react hard r restated result =
      if hard && r.truth == Truth.recorded && !restated then
        some ({ r with truth := Truth.needsVerification }, true)
      else
        none := by
  simp [react, hR, hM]

theorem react_soft_skips_handwritten (r : Record) (restated : Bool) (result : Answer)
    (hR : r.hasRule = false) : react false r restated result = none := by
  cases hM : r.mark <;> simp [react, hR, hM]

def reactions (all : List Dep) (restated : List Nat) (M : Memory) (i : Nat) (hard : Bool) :
    List Dep → List Write
  | [] => []
  | e :: es =>
    let tail := reactions all restated M i hard es
    if e.live && e.prerequisite == i then
      match react hard (M e.dependent) (marked restated e.dependent)
          (ruleAnswer (M e.dependent) (inputList all M e.dependent)) with
      | none => tail
      | some (r, h') => ⟨e.dependent, r, h'⟩ :: tail
    else
      tail

theorem reactions_downstream (all : List Dep) (restated : List Nat) (M : Memory)
    (i : Nat) (hard : Bool) (scan : List Dep) {w : Write}
    (hsub : ∀ e ∈ scan, e ∈ all) (hw : w ∈ reactions all restated M i hard scan) :
    Downstream all w.id i := by
  induction scan generalizing w with
  | nil => simp [reactions] at hw
  | cons e es ih =>
    unfold reactions at hw
    cases hcond : e.live && e.prerequisite == i
    · simp [hcond] at hw
      exact ih (fun e' he => hsub e' (List.mem_cons_of_mem _ he)) hw
    · simp [hcond] at hw
      split at hw
      · exact ih (fun e' he => hsub e' (List.mem_cons_of_mem _ he)) hw
      · rcases List.mem_cons.mp hw with (rfl | htail)
        · have hl : e.live = true := by
            simp [Bool.and_eq_true] at hcond
            exact hcond.1
          have hp : e.prerequisite = i := by
            simp [Bool.and_eq_true, beq_iff_eq] at hcond
            exact hcond.2
          exact Downstream.step e (hsub e (List.mem_cons.mpr (Or.inl rfl))) hl
            (hp ▸ Downstream.refl e.prerequisite)
        · exact ih (fun e' he => hsub e' (List.mem_cons_of_mem _ he)) htail

def foldWrites (M : Memory) : List Write → Memory
  | [] => M
  | w :: ws => foldWrites (write M w.id w.record) ws

theorem foldWrites_append (M : Memory) (a b : List Write) :
    foldWrites M (a ++ b) = foldWrites (foldWrites M a) b := by
  induction a generalizing M with
  | nil => simp [foldWrites]
  | cons w ws ih => simp [foldWrites, ih]

theorem foldWrites_skip (M : Memory) (ws : List Write) (j : Nat)
    (h : ∀ w ∈ ws, w.id ≠ j) : foldWrites M ws j = M j := by
  induction ws generalizing M with
  | nil => rfl
  | cons w ws ih =>
    have hw : w.id ≠ j := h w (by simp)
    have hws : ∀ w' ∈ ws, w'.id ≠ j := fun w' hm => h w' (List.mem_cons_of_mem _ hm)
    rw [foldWrites]
    exact (ih (write M w.id w.record) hws).trans (by simp [write, hw.symm])

def seenEnough (seen : List (Nat × Bool)) (i : Nat) (hard : Bool) : Bool :=
  match seen.findSome? fun p => if p.1 == i then some p.2 else none with
  | some s => s || !hard
  | none => false

def noteSeen (seen : List (Nat × Bool)) (i : Nat) (hard : Bool) : List (Nat × Bool) :=
  (i, hard) :: seen.filter fun p => p.1 != i

def run (fuel : Nat) (deps : List Dep) (restated : List Nat) (M : Memory)
    (queue : List (Nat × Bool)) (seen : List (Nat × Bool)) : Memory × List Write :=
  match fuel with
  | 0 => (M, [])
  | fuel + 1 =>
    match queue with
    | [] => (M, [])
    | (i, hard) :: qs =>
      if seenEnough seen i hard then
        run fuel deps restated M qs seen
      else
        let ups := reactions deps restated M i hard deps
        let M1 := foldWrites M ups
        let (M2, log) := run fuel deps restated M1
          (qs ++ ups.map fun w => (w.id, w.hard)) (noteSeen seen i hard)
        (M2, ups ++ log)

theorem run_replay (fuel : Nat) (deps : List Dep) (restated : List Nat) (M : Memory)
    (queue : List (Nat × Bool)) (seen : List (Nat × Bool)) :
    (run fuel deps restated M queue seen).1 =
      foldWrites M (run fuel deps restated M queue seen).2 := by
  induction fuel generalizing M queue seen with
  | zero => simp [run, foldWrites]
  | succ fuel ih =>
    cases queue with
    | nil => simp [run, foldWrites]
    | cons p qs =>
      cases p with
      | mk i hard =>
        by_cases hs : seenEnough seen i hard
        · simp [run, hs, ih]
        · simp [run, hs, foldWrites_append, ih]

def commit (fuel : Nat) (deps : List Dep) (restated : List Nat) (M : Memory)
    (edits : List Write) : Memory × List Write :=
  let M1 := foldWrites M edits
  let queued := edits.map fun w => (w.id, w.hard)
  let ran := run fuel deps restated M1 queued []
  (ran.1, edits ++ ran.2)

/-- Proposition Replay, for the writes of one commit. Replaying the log rebuilds the memory. -/
theorem commit_replay (fuel : Nat) (deps : List Dep) (restated : List Nat) (M : Memory)
    (edits : List Write) :
    (commit fuel deps restated M edits).1 =
      foldWrites M (commit fuel deps restated M edits).2 := by
  simp [commit, foldWrites_append, run_replay]

theorem run_local (fuel : Nat) (deps : List Dep) (restated : List Nat) (M M0 : Memory)
    (queue : List (Nat × Bool)) (seen : List (Nat × Bool)) (origins : List Nat) (j : Nat)
    (hM : M j = M0 j)
    (hOut : ∀ o ∈ origins, ¬ Downstream deps j o)
    (hQ : ∀ q ∈ queue, ∃ o ∈ origins, Downstream deps q.1 o) :
    (run fuel deps restated M queue seen).1 j = M0 j := by
  induction fuel generalizing M queue seen with
  | zero => simp [run, hM]
  | succ fuel ih =>
    cases queue with
    | nil => simp [run, hM]
    | cons p qs =>
      cases p with
      | mk i hard =>
        by_cases hs : seenEnough seen i hard
        · have hQt : ∀ q ∈ qs, ∃ o ∈ origins, Downstream deps q.1 o :=
            fun q hq => hQ q (List.mem_cons_of_mem _ hq)
          simpa [run, hs] using ih M qs seen hM hQt
        · have hi : ∃ o ∈ origins, Downstream deps i o :=
            hQ (i, hard) (by simp)
          have hsub : ∀ e ∈ deps, e ∈ deps := fun _ he => he
          have hids : ∀ w ∈ reactions deps restated M i hard deps, w.id ≠ j := by
            intro w hw heq
            obtain ⟨o, ho, hd⟩ := hi
            exact hOut o ho
              (heq ▸ Downstream.trans (reactions_downstream deps restated M i hard deps hsub hw) hd)
          have hM1 : foldWrites M (reactions deps restated M i hard deps) j = M0 j := by
            rw [foldWrites_skip _ _ _ hids, hM]
          have hQ1 : ∀ q ∈ qs ++ (reactions deps restated M i hard deps).map (fun w => (w.id, w.hard)),
              ∃ o ∈ origins, Downstream deps q.1 o := by
            intro q hq
            simp only [List.mem_append, List.mem_map] at hq
            cases hq with
            | inl hqs => exact hQ q (List.mem_cons_of_mem _ hqs)
            | inr hups =>
              obtain ⟨w, hw, hq⟩ := hups
              obtain ⟨o, ho, hd⟩ := hi
              cases hq
              exact ⟨o, ho, Downstream.trans (reactions_downstream deps restated M i hard deps hsub hw) hd⟩
          simpa [run, hs] using
            ih (foldWrites M (reactions deps restated M i hard deps))
              (qs ++ (reactions deps restated M i hard deps).map fun w => (w.id, w.hard))
              (noteSeen seen i hard) hM1 hQ1

/-- Proposition Locality and "only dependencies spread". A fact outside the live
`DEPENDS_ON` cone of the named edits is unchanged. -/
theorem commit_local (fuel : Nat) (deps : List Dep) (restated : List Nat) (M : Memory)
    (edits : List Write) (j : Nat) (h : ∀ e ∈ edits, ¬ Downstream deps j e.id) :
    (commit fuel deps restated M edits).1 j = M j := by
  have hM : foldWrites M edits j = M j :=
    foldWrites_skip M edits j fun e he => by
      intro heq
      exact h e he (heq ▸ Downstream.refl e.id)
  have hQ : ∀ q ∈ edits.map fun w => (w.id, w.hard),
      ∃ o ∈ edits.map (fun w : Write => w.id), Downstream deps q.1 o := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨e, he, rfl⟩ := hq
    exact ⟨e.id, List.mem_map.mpr ⟨e, he, rfl⟩, Downstream.refl e.id⟩
  simpa [commit] using run_local fuel deps restated (foldWrites M edits) M
    (edits.map fun w => (w.id, w.hard)) [] (edits.map (fun w : Write => w.id)) j hM
    (by
      intro o ho hdown
      simp only [List.mem_map] at ho
      obtain ⟨e, he, rfl⟩ := ho
      exact h e he hdown)
    hQ

def plain (truth : Truth) (phase : Phase) (rule anyOpen : Bool) (cached : Answer) (verified : Bool) :
    Record where
  truth := truth
  phase := phase
  mark := Mark.clear
  outOfTime := false
  hasRule := rule
  anyOpenRule := anyOpen
  verified := verified
  cached := cached

def exampleMemory : Memory
  | 0 => plain Truth.recorded Phase.open false false Answer.unknown false
  | 1 => plain Truth.recorded Phase.done true false Answer.false true
  | 2 => plain Truth.recorded Phase.done false false Answer.unknown true
  | _ => plain Truth.recorded Phase.absent false false Answer.unknown false

def exampleDeps : List Dep := [⟨1, 0, true⟩, ⟨2, 1, true⟩]

def hardEdit : Write := { id := 0, record := { exampleMemory 0 with phase := Phase.done }, hard := true }

def softDeps : List Dep := [⟨1, 0, true⟩]

def softMemory : Memory
  | 0 => plain Truth.recorded Phase.open false false Answer.unknown false
  | 1 => plain Truth.recorded Phase.done false false Answer.unknown true
  | _ => plain Truth.recorded Phase.absent false false Answer.unknown false

def softEdit : Write := { id := 0, record := { softMemory 0 with phase := Phase.done }, hard := false }

-- A soft change does not flag the handwritten fact that depends on it.
#guard (commit 6 softDeps [] softMemory [softEdit]).1 1 == softMemory 1

-- A hard change recomputes the rule, and that hard result flags the next handwritten fact.
#guard ((commit 8 exampleDeps [] exampleMemory [hardEdit]).1 2).truth == Truth.needsVerification
#guard ((commit 8 exampleDeps [] exampleMemory [hardEdit]).1 2).verified == true
#guard ((commit 8 exampleDeps [] exampleMemory [hardEdit]).1 1).cached == Answer.true
#guard (commit 8 exampleDeps [] exampleMemory [hardEdit]).1 3 == exampleMemory 3

end Cairn
