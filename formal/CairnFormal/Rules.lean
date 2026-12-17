/-! # Truth rules (the memory model, Proposition Rules)

The two rules of `docs/memory-model.tex`. An input is one fact a conclusion depends on.
`absent` is the paper's ⊥: the fact has no state. -/

namespace Cairn

/-- `true`, `false` or `unknown`, as in the paper. -/
inductive Answer where
  | true
  | false
  | unknown
  deriving DecidableEq, Repr

inductive Mark where
  | clear
  | retracted
  | expired
  | late
  deriving DecidableEq, Repr

inductive Truth where
  | recorded
  | needsVerification
  | contradicted
  deriving DecidableEq, Repr

inductive Phase where
  | open
  | done
  | cancelled
  | absent
  deriving DecidableEq, Repr

/-- One input of a conclusion, at the moment of the commit. -/
structure Input where
  mark : Mark
  outOfTime : Bool
  truth : Truth
  phase : Phase
  deriving DecidableEq, Repr

def Input.unsound (g : Input) : Bool :=
  g.mark != Mark.clear || g.outOfTime || g.truth != Truth.recorded

/-- In `O`: trusted and open. -/
def Input.isO (g : Input) : Bool :=
  g.phase == Phase.open && !g.unsound

/-- In `U`: unsound, or no state. -/
def Input.isU (g : Input) : Bool :=
  g.unsound || g.phase == Phase.absent

/-- In `C`: the rest. These are the trusted closed inputs. -/
def Input.isC (g : Input) : Bool :=
  !g.isO && !g.isU

def anyOpen (o u m : Nat) : Answer :=
  if 0 < o then Answer.true
  else if 0 < u ∨ m = 0 then Answer.unknown
  else Answer.false

def allClosed (o u m : Nat) : Answer :=
  if 0 < o then Answer.false
  else if 0 < u ∨ m = 0 then Answer.unknown
  else Answer.true

theorem anyOpen_of_open {o u m : Nat} (h : 0 < o) : anyOpen o u m = Answer.true := by
  simp [anyOpen, h]

theorem allClosed_of_open {o u m : Nat} (h : 0 < o) : allClosed o u m = Answer.false := by
  simp [allClosed, h]

theorem anyOpen_empty (u : Nat) : anyOpen 0 u 0 = Answer.unknown := by
  simp [anyOpen]

theorem allClosed_empty (u : Nat) : allClosed 0 u 0 = Answer.unknown := by
  simp [allClosed]

theorem anyOpen_closed {m : Nat} (h : m ≠ 0) : anyOpen 0 0 m = Answer.false := by
  simp [anyOpen, h]

theorem allClosed_closed {m : Nat} (h : m ≠ 0) : allClosed 0 0 m = Answer.true := by
  simp [allClosed, h]

/-- `false` is returned only for a nonempty set of trusted closed inputs. -/
theorem anyOpen_false_iff {o u m : Nat} :
    anyOpen o u m = Answer.false ↔ o = 0 ∧ u = 0 ∧ m ≠ 0 := by
  unfold anyOpen
  by_cases ho : 0 < o
  · have hne : o ≠ 0 := Nat.ne_of_gt ho
    simp [ho, hne]
  · have ho0 : o = 0 := Nat.eq_zero_of_not_pos ho
    by_cases hu : 0 < u
    · have hne : u ≠ 0 := Nat.ne_of_gt hu
      simp [ho, hu, hne]
    · have hu0 : u = 0 := Nat.eq_zero_of_not_pos hu
      by_cases hm : m = 0
      · simp [ho, hu, hm]
      · simp [hm, ho0, hu0]

/-- `true` is returned only for a nonempty set of trusted closed inputs. -/
theorem allClosed_true_iff {o u m : Nat} :
    allClosed o u m = Answer.true ↔ o = 0 ∧ u = 0 ∧ m ≠ 0 := by
  unfold allClosed
  by_cases ho : 0 < o
  · have hne : o ≠ 0 := Nat.ne_of_gt ho
    simp [ho, hne]
  · have ho0 : o = 0 := Nat.eq_zero_of_not_pos ho
    by_cases hu : 0 < u
    · have hne : u ≠ 0 := Nat.ne_of_gt hu
      simp [ho, hu, hne]
    · have hu0 : u = 0 := Nat.eq_zero_of_not_pos hu
      by_cases hm : m = 0
      · simp [ho, hu, hm]
      · simp [hm, ho0, hu0]

theorem isO_not_isU (g : Input) (h : g.isO = true) : g.isU = false := by
  simp only [Input.isO, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨hp, hu⟩
  simp [Input.isU, hp, hu]

theorem isC_iff (g : Input) :
    g.isC = true ↔ g.unsound = false ∧ (g.phase = Phase.done ∨ g.phase = Phase.cancelled) := by
  cases hp : g.phase <;>
    simp [Input.isC, Input.isO, Input.isU, hp, Bool.and_eq_true]

theorem absent_isU (g : Input) (h : g.phase = Phase.absent) : g.isU = true := by
  simp [Input.isU, h]

private theorem one_bucket (g : Input) :
    (if g.isO = true then 1 else 0) + (if g.isU = true then 1 else 0) +
      (if g.isC = true then 1 else 0) = 1 := by
  cases hO : g.isO <;> cases hU : g.isU
  · simp [Input.isC, hO, hU]
  · simp [Input.isC, hO, hU]
  · simp [Input.isC, hO, hU]
  · exact nomatch (isO_not_isU g hO).symm.trans hU

private theorem add_indicators (a b c i j k : Nat) :
    (a + i) + (b + j) + (c + k) = a + b + c + (i + j + k) := by
  omega

theorem count_partition (xs : List Input) :
    xs.countP Input.isO + xs.countP Input.isU + xs.countP Input.isC = xs.length := by
  induction xs with
  | nil => simp
  | cons g xs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.length_cons, add_indicators]
    rw [one_bucket g, ih]

/-- Proposition Rules, on a real input list: no inputs, so both rules are unknown. -/
theorem rules_empty (xs : List Input) (h : xs = []) :
    anyOpen (xs.countP Input.isO) (xs.countP Input.isU) xs.length = Answer.unknown ∧
      allClosed (xs.countP Input.isO) (xs.countP Input.isU) xs.length = Answer.unknown := by
  simp [h, anyOpen, allClosed]

/-- Proposition Rules: one trusted open input settles both rules, whatever else is unknown. -/
theorem rules_open (xs : List Input) (h : 0 < xs.countP Input.isO) :
    anyOpen (xs.countP Input.isO) (xs.countP Input.isU) xs.length = Answer.true ∧
      allClosed (xs.countP Input.isO) (xs.countP Input.isU) xs.length = Answer.false :=
  ⟨anyOpen_of_open h, allClosed_of_open h⟩

/-- Only trusted closed inputs, and at least one of them. -/
theorem rules_all_closed (xs : List Input) (ho : xs.countP Input.isO = 0)
    (hu : xs.countP Input.isU = 0) (hm : 0 < xs.length) :
    anyOpen (xs.countP Input.isO) (xs.countP Input.isU) xs.length = Answer.false ∧
      allClosed (xs.countP Input.isO) (xs.countP Input.isU) xs.length = Answer.true := by
  have hlen : xs.length ≠ 0 := Nat.ne_of_gt hm
  simp [anyOpen, allClosed, ho, hu, hlen]

def nextTruth (previous : Truth) (result : Answer) : Truth :=
  if previous == Truth.contradicted then Truth.contradicted
  else if result == Answer.unknown then Truth.needsVerification
  else Truth.recorded

theorem nextTruth_contradicted (result : Answer) :
    nextTruth Truth.contradicted result = Truth.contradicted := by
  simp [nextTruth]

theorem nextTruth_unknown {previous : Truth} (hp : previous ≠ Truth.contradicted) :
    nextTruth previous Answer.unknown = Truth.needsVerification := by
  cases previous <;> simp [nextTruth] at hp ⊢

theorem nextTruth_decided {previous : Truth} {result : Answer}
    (hp : previous ≠ Truth.contradicted) (hr : result ≠ Answer.unknown) :
    nextTruth previous result = Truth.recorded := by
  cases previous <;> cases result <;> simp [nextTruth] at hp hr ⊢

/-- Recomputing a rule changes the truth label and leaves the person's verification alone. -/
structure Conclusion where
  truth : Truth
  verified : Bool
  deriving DecidableEq, Repr

def recompute (c : Conclusion) (result : Answer) : Conclusion :=
  { c with truth := nextTruth c.truth result }

theorem recompute_keeps_verified (c : Conclusion) (result : Answer) :
    (recompute c result).verified = c.verified := by
  simp [recompute]

-- The five rows of the rule table. Counts are `(o, u, m)`.
#guard anyOpen 0 0 0 = Answer.unknown && allClosed 0 0 0 = Answer.unknown
#guard anyOpen 1 0 2 = Answer.true && allClosed 1 0 2 = Answer.false
#guard anyOpen 1 1 2 = Answer.true && allClosed 1 1 2 = Answer.false
#guard anyOpen 0 0 2 = Answer.false && allClosed 0 0 2 = Answer.true
#guard anyOpen 0 1 2 = Answer.unknown && allClosed 0 1 2 = Answer.unknown

def openRecorded : Input := ⟨Mark.clear, false, Truth.recorded, Phase.open⟩
def doneRecorded : Input := ⟨Mark.clear, false, Truth.recorded, Phase.done⟩
def openContradicted : Input := ⟨Mark.clear, false, Truth.contradicted, Phase.open⟩
def attributeRecorded : Input := ⟨Mark.clear, false, Truth.recorded, Phase.absent⟩

#guard openRecorded.isO && !openRecorded.isU && !openRecorded.isC
#guard doneRecorded.isC && !doneRecorded.isO && !doneRecorded.isU
#guard openContradicted.isU && !openContradicted.isO
#guard attributeRecorded.isU

end Cairn
