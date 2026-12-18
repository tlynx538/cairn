import CairnFormal.Contradict
import CairnFormal.History

/-! # One commit, as the server runs it

`commit()` in `server/cairn/graph.py` is one transition. It checks the versions, applies the
operations, refuses an oversized assistant task, spreads the change along live `DEPENDS_ON`
edges, and only then appends one event to the log. `Maintain.commit`, `Bounds.commitGated` and
`History.commitTask` are its pieces. `commitAll` puts them together in that order.

What the composition adds:
* a stale version or an oversized cone leaves the whole world untouched, the log included;
* the spread starts from the memory the operations just wrote;
* an accepted task appends exactly one event, which holds the deltas and every write;
* Proposition Replay over the whole log: folding the writes of every event, from the first
  memory, gives the current memory;
* append-only history, the revision chains, locality and no lost update all hold for it.

The `DEPENDS_ON` edges are fixed here: this model has no `link` or `unlink`. A rule's new text
is not stored as a revision; its write is on the log and its fact takes the new version. -/

namespace Cairn

/-- One operation: the version it names and its text, the record it writes, whether that change
is hard, whether it revises or verifies the fact, and whether the operation writes the rule.
`op.text = some _` is a revise. `none` is a set, retract or verify. A set asks for a recompute
only when `writesRule` is set, as `op_set` does when `new.get("rule")`. -/
structure Step where
  op : Op
  record : Record
  hard : Bool
  restates : Bool
  writesRule : Bool

/-- `limited` is `false` only for an event caused by the clock. -/
structure Task where
  steps : List Step
  limited : Bool

def Task.ops (t : Task) : List Op := t.steps.map (·.op)

def Task.edits (t : Task) : List Write := t.steps.map fun s => ⟨s.op.fact, s.record, s.hard⟩

def Task.restated (t : Task) : List Nat := (t.steps.filter (·.restates)).map (·.op.fact)

/-- One event of the log: its number, its predecessor, the deltas of the operations, and every
write of the commit, operations and spread alike. -/
structure Entry where
  id : Nat
  prev : Nat
  deltas : List Delta
  writes : List Write

structure World where
  mem : Memory
  rows : Nat → Row
  revs : List Rev
  log : List Entry
  deps : List Dep

/-- Every fact the commit wrote takes the new version. -/
def bump (rows : Nat → Row) (n : Nat) (ws : List Write) : Nat → Row :=
  fun g => if ws.any (·.id == g) then { rows g with version := n } else rows g

def commitAll (fuel : Nat) (W : World) (t : Task) : World :=
  match runOps (W.log.length + 1) ⟨W.revs, W.rows, [], []⟩ t.ops with
  | none => W
  | some w =>
    if t.limited && overSize W.deps (t.edits.map (·.id)) then W
    else
      { W with
        mem := (commit fuel W.deps t.restated W.mem t.edits).1
        rows := bump w.rows (W.log.length + 1) (commit fuel W.deps t.restated W.mem t.edits).2
        revs := w.revs
        log := W.log ++ [⟨W.log.length + 1, W.log.length, w.deltas,
          (commit fuel W.deps t.restated W.mem t.edits).2⟩] }

def historyAll (fuel : Nat) (W : World) (tasks : List Task) : World :=
  tasks.foldl (commitAll fuel) W

/-- Fold the writes of every event, in order, from the first memory. -/
def replay (M0 : Memory) (log : List Entry) : Memory :=
  log.foldl (fun M e => foldWrites M e.writes) M0

def startOf (W : World) : Work := ⟨W.revs, W.rows, [], []⟩

/-! ## The three outcomes -/

theorem commitAll_refused (fuel : Nat) (W : World) (t : Task)
    (h : runOps (W.log.length + 1) (startOf W) t.ops = none) : commitAll fuel W t = W := by
  unfold commitAll
  rw [startOf] at h
  rw [h]

theorem commitAll_oversized (fuel : Nat) (W : World) (t : Task) (hl : t.limited = true)
    (hs : overSize W.deps (t.edits.map (·.id)) = true) : commitAll fuel W t = W := by
  unfold commitAll
  split
  · rfl
  · rw [hl, hs, Bool.and_self, if_bool_true]

/-- The committed world. The spread runs on the memory the operations just wrote. -/
theorem commitAll_accepted (fuel : Nat) (W : World) (t : Task) (w : Work)
    (hrun : runOps (W.log.length + 1) (startOf W) t.ops = some w)
    (hgate : (t.limited && overSize W.deps (t.edits.map (·.id))) = false) :
    commitAll fuel W t =
      { W with
        mem := (run fuel W.deps t.restated (foldWrites W.mem t.edits)
          (t.edits.map fun w => (w.id, w.hard)) []).1
        rows := bump w.rows (W.log.length + 1) (commit fuel W.deps t.restated W.mem t.edits).2
        revs := w.revs
        log := W.log ++ [⟨W.log.length + 1, W.log.length, w.deltas,
          (commit fuel W.deps t.restated W.mem t.edits).2⟩] } := by
  unfold commitAll
  rw [startOf] at hrun
  rw [hrun]
  dsimp only
  rw [hgate, if_bool_false]
  rfl

/-- The clock is never refused by the size bound. -/
theorem commitAll_clock (fuel : Nat) (W : World) (t : Task) (w : Work) (hl : t.limited = false)
    (hrun : runOps (W.log.length + 1) (startOf W) t.ops = some w) :
    (commitAll fuel W t).log.length = W.log.length + 1 := by
  rw [commitAll_accepted fuel W t w hrun (by rw [hl, Bool.false_and])]
  simp

/-- Either nothing changed, or exactly one event was appended. -/
theorem commitAll_cases (fuel : Nat) (W : World) (t : Task) :
    commitAll fuel W t = W ∨
      ∃ w : Work, runOps (W.log.length + 1) (startOf W) t.ops = some w ∧
        (t.limited && overSize W.deps (t.edits.map (·.id))) = false ∧
        (commitAll fuel W t).log = W.log ++ [⟨W.log.length + 1, W.log.length, w.deltas,
          (commit fuel W.deps t.restated W.mem t.edits).2⟩] ∧
        (commitAll fuel W t).revs = w.revs ∧
        (commitAll fuel W t).mem = (commit fuel W.deps t.restated W.mem t.edits).1 ∧
        (commitAll fuel W t).rows =
          bump w.rows (W.log.length + 1) (commit fuel W.deps t.restated W.mem t.edits).2 := by
  cases hrun : runOps (W.log.length + 1) (startOf W) t.ops with
  | none => exact Or.inl (commitAll_refused fuel W t hrun)
  | some w =>
    cases hgate : (t.limited && overSize W.deps (t.edits.map (·.id)))
    · refine Or.inr ⟨w, rfl, rfl, ?_⟩
      unfold commitAll
      rw [startOf] at hrun
      rw [hrun]
      dsimp only
      rw [hgate, if_bool_false]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · left
      unfold commitAll
      rw [startOf] at hrun
      rw [hrun]
      dsimp only
      rw [hgate, if_bool_true]

/-! ## No lost update -/

theorem version_named (n : Nat) (w0 w' : Work) (h0 : w0.touched = []) (pre post : List Op)
    (o : Op) (v : Nat) (hrun : runOps n w0 (pre ++ o :: post) = some w')
    (hfresh : o.fact ∉ pre.map Op.fact) (hv : o.expectedVersion = some v) :
    (w0.rows o.fact).version = v := by
  obtain ⟨wm, hpre, hpass⟩ := runOps_split _ _ _ _ _ _ hrun
  obtain ⟨hrow, htouch⟩ := runOps_untouched _ _ _ _ hpre o.fact hfresh
  rw [htouch, hrow, h0] at hpass
  simp [passes, hv] at hpass
  exact hpass.symm

/-- A stale version leaves the whole world as it was: memory, versions, revisions and log. -/
theorem commitAll_stale (fuel : Nat) (W : World) (t : Task) (pre post : List Op) (o : Op)
    (v : Nat) (hops : t.ops = pre ++ o :: post) (hfresh : o.fact ∉ pre.map Op.fact)
    (hv : o.expectedVersion = some v) (hstale : (W.rows o.fact).version ≠ v) :
    commitAll fuel W t = W := by
  apply commitAll_refused
  cases hrun : runOps (W.log.length + 1) (startOf W) t.ops with
  | none => rfl
  | some w' =>
    rw [hops] at hrun
    exact absurd (version_named _ (startOf W) w' rfl pre post o v hrun hfresh hv) hstale

/-- Proposition No lost update, for the whole commit: if the event was appended, every fact
named with a version, and not changed earlier in the task, was at that version. -/
theorem commitAll_no_lost_update (fuel : Nat) (W : World) (t : Task) (pre post : List Op)
    (o : Op) (v : Nat) (hops : t.ops = pre ++ o :: post) (hfresh : o.fact ∉ pre.map Op.fact)
    (hv : o.expectedVersion = some v)
    (hgrew : (commitAll fuel W t).log.length = W.log.length + 1) :
    (W.rows o.fact).version = v := by
  cases Nat.decEq (W.rows o.fact).version v with
  | isTrue h => exact h
  | isFalse h =>
    rw [commitAll_stale fuel W t pre post o v hops hfresh hv h] at hgrew
    omega

/-! ## Replay over the whole log -/

theorem replay_append (M0 : Memory) (log : List Entry) (e : Entry) :
    replay M0 (log ++ [e]) = foldWrites (replay M0 log) e.writes := by
  simp [replay, List.foldl_append]

theorem commitAll_replay (fuel : Nat) (W : World) (t : Task) (M0 : Memory)
    (h : W.mem = replay M0 W.log) :
    (commitAll fuel W t).mem = replay M0 (commitAll fuel W t).log := by
  rcases commitAll_cases fuel W t with heq | ⟨w, _, _, hlog, _, hmem, _⟩
  · rw [heq]
    exact h
  · rw [hlog, hmem, replay_append, ← h]
    exact commit_replay fuel W.deps t.restated W.mem t.edits

/-- Proposition Replay: from a world with an empty log, folding every event's writes from the
first memory rebuilds the current memory. -/
theorem history_replay (fuel : Nat) (W : World) (tasks : List Task) (h : W.log = []) :
    (historyAll fuel W tasks).mem = replay W.mem (historyAll fuel W tasks).log := by
  have hinv : ∀ (V : World) (ts : List Task), V.mem = replay W.mem V.log →
      (historyAll fuel V ts).mem = replay W.mem (historyAll fuel V ts).log := by
    intro V ts hV
    induction ts generalizing V with
    | nil => exact hV
    | cons t ts ih => exact ih _ (commitAll_replay fuel V t W.mem hV)
  exact hinv W tasks (by rw [h]; rfl)

/-! ## Append-only history and the revision chains -/

theorem commitAll_grows (fuel : Nat) (W : World) (t : Task) :
    W.revs <+: (commitAll fuel W t).revs ∧ W.log <+: (commitAll fuel W t).log := by
  rcases commitAll_cases fuel W t with heq | ⟨w, hrun, _, hlog, hrevs, _, _⟩
  · rw [heq]
    exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · rw [hlog, hrevs]
    exact ⟨runOps_revs _ (startOf W) w t.ops hrun, List.prefix_append _ _⟩

theorem historyAll_grows (fuel : Nat) (W : World) (tasks : List Task) :
    W.revs <+: (historyAll fuel W tasks).revs ∧ W.log <+: (historyAll fuel W tasks).log := by
  induction tasks generalizing W with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := commitAll_grows fuel W t
    obtain ⟨h3, h4⟩ := ih (commitAll fuel W t)
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- Proposition Append-only history: an event present now, with its deltas and writes, is
present later at the same place, unchanged. -/
theorem historyAll_keeps_events (fuel : Nat) (W : World) (tasks : List Task) (i : Nat)
    (e : Entry) (h : W.log[i]? = some e) : (historyAll fuel W tasks).log[i]? = some e :=
  prefix_get (historyAll_grows fuel W tasks).2 h

theorem historyAll_keeps_revs (fuel : Nat) (W : World) (tasks : List Task) (i : Nat)
    (r : Rev) (h : W.revs[i]? = some r) : (historyAll fuel W tasks).revs[i]? = some r :=
  prefix_get (historyAll_grows fuel W tasks).1 h

theorem chains_same_rev (revs : List Rev) (rows rows' : Nat → Row) (hc : Chains revs rows)
    (hsame : ∀ g, (rows' g).rev = (rows g).rev) : Chains revs rows' :=
  ⟨hc.ids, hc.preds, fun g h hg => hc.heads g h ((hsame g).symm.trans hg),
    fun g1 g2 h h1 h2 => hc.distinct g1 g2 h ((hsame g1).symm.trans h1) ((hsame g2).symm.trans h2),
    hc.one⟩

theorem bump_rev (rows : Nat → Row) (n : Nat) (ws : List Write) (g : Nat) :
    (bump rows n ws g).rev = (rows g).rev := by
  unfold bump
  split <;> rfl

theorem commitAll_chains (fuel : Nat) (W : World) (t : Task) (hc : Chains W.revs W.rows) :
    Chains (commitAll fuel W t).revs (commitAll fuel W t).rows := by
  rcases commitAll_cases fuel W t with heq | ⟨w, hrun, _, _, hrevs, _, hrows⟩
  · rw [heq]
    exact hc
  · rw [hrevs, hrows]
    exact chains_same_rev _ _ _ (chains_runOps _ (startOf W) w t.ops hc hrun) (bump_rev _ _ _)

/-- Definition Revisions holds after any sequence of commits. -/
theorem historyAll_chains (fuel : Nat) (W : World) (tasks : List Task)
    (hc : Chains W.revs W.rows) :
    Chains (historyAll fuel W tasks).revs (historyAll fuel W tasks).rows := by
  induction tasks generalizing W with
  | nil => exact hc
  | cons t ts ih => exact ih _ (commitAll_chains fuel W t hc)

/-- Every fact the event wrote, by an operation or by the spread, now has the event's number as
its version. -/
theorem bump_written (rows : Nat → Row) (n : Nat) (ws : List Write) (w : Write) (hw : w ∈ ws) :
    (bump rows n ws w.id).version = n := by
  have hany : ws.any (·.id == w.id) = true := List.any_eq_true.mpr ⟨w, hw, beq_self_eq_true _⟩
  simp [bump, hany]

/-! ## Locality -/

/-- Proposition Locality, for the whole commit: a fact outside the live `DEPENDS_ON` cone of the
facts the operations name keeps its record, whatever the outcome. -/
theorem commitAll_local (fuel : Nat) (W : World) (t : Task) (j : Nat)
    (h : ∀ e ∈ t.edits, ¬ Downstream W.deps j e.id) : (commitAll fuel W t).mem j = W.mem j := by
  rcases commitAll_cases fuel W t with heq | ⟨w, _, _, _, _, hmem, _⟩
  · rw [heq]
  · rw [hmem]
    exact commit_local fuel W.deps t.restated W.mem t.edits j h

/-- What the operations leave at a fact, the spread keeps when `react` keeps it: a contradicted
fact the operations leave contradicted is still contradicted when the event is appended. -/
theorem commitAll_keeps (P : Record → Prop) (hP : Kept P) (fuel : Nat) (W : World) (t : Task)
    (j : Nat) (hW : P (W.mem j)) (h : P (foldWrites W.mem t.edits j)) :
    P ((commitAll fuel W t).mem j) := by
  rcases commitAll_cases fuel W t with heq | ⟨w, _, _, _, _, hmem, _⟩
  · rw [heq]
    exact hW
  · rw [hmem]
    exact commit_keeps P hP fuel W.deps t.restated W.mem t.edits j h

/-! ## Examples -/

/-- Fact 0 is open, fact 1 is a rule over it, fact 2 is written by hand over fact 1. Fact 0 is at
version 3 with revision 0; one event is on the log. -/
def exampleWorld : World :=
  ⟨exampleMemory, fun f => if f = 0 then ⟨3, some 0⟩ else ⟨1, none⟩, [⟨0, 0, 10, none⟩],
    [⟨1, 0, [], []⟩], exampleDeps⟩

def closeFact0 (v : Nat) : Task :=
  ⟨[⟨⟨0, none, some v, none⟩, { exampleMemory 0 with phase := Phase.done }, true, false, false⟩], true⟩

-- The right version: one event, and the spread saw fact 0 closed. The rule became true and
-- that hard result flagged fact 2. Fact 2 now has the new version.
#guard (commitAll 8 exampleWorld (closeFact0 3)).log.length == 2
#guard ((commitAll 8 exampleWorld (closeFact0 3)).mem 1).cached == Answer.true
#guard ((commitAll 8 exampleWorld (closeFact0 3)).mem 2).truth == Truth.needsVerification
#guard ((commitAll 8 exampleWorld (closeFact0 3)).rows 2).version == 2
-- A stale version: nothing at all changes.
#guard (commitAll 8 exampleWorld (closeFact0 2)).log.length == 1
#guard ((commitAll 8 exampleWorld (closeFact0 2)).mem 2).truth == Truth.recorded

end Cairn
