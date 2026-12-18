import CairnFormal.Link

/-! # The rest of one commit

What `commitFull` still left out, as `op_set`, `op_revise`, `expire_due`, `invalidate` and
`_replay` run it in `server/cairn/graph.py`.

* Setting or revising a rule asks for a recompute, as `link` and `unlink` already do.
* The clock is its own event. It expires facts, starts facts, closes edges whose dates have
  fallen due and brings waiting edges into effect. The dependents of those edges are rebased:
  a handwritten conclusion there is flagged even when no input is unsound. The clock is never
  refused for size.
* Retracting a fact closes every unclosed `CONTRADICTS` row it belongs to. The row remains.
  A side left with no open contradiction, and not itself retracted or expired, is set to
  `needs_verification`.
* A rule whose result changes gains a revision. The text is the rule value. Earlier revisions
  stay.
* A task with no `link` or `unlink`, and no rule edit, is the same transition as `commitAll`.
* Retry around `commitFull` binds a key only when that commit appends an event.
-/

namespace Cairn

/-! ## A rule edit asks for a recompute -/

theorem ruleTouched_of_rule (M : Memory) (ws : List Write) (w : Write) (hw : w ∈ ws)
    (h : w.record.hasRule = true) : w.id ∈ ruleTouched M ws := by
  refine List.mem_map.mpr ⟨w, ?_, rfl⟩
  refine List.mem_filter.mpr ⟨hw, ?_⟩
  simp [h]

theorem ruleTouched_of_old (M : Memory) (ws : List Write) (w : Write) (hw : w ∈ ws)
    (h : (M w.id).hasRule = true) : w.id ∈ ruleTouched M ws := by
  refine List.mem_map.mpr ⟨w, ?_, rfl⟩
  refine List.mem_filter.mpr ⟨hw, ?_⟩
  simp [h]

theorem ruleTouched_empty (M : Memory) (ws : List Write)
    (h : ∀ w ∈ ws, w.record.hasRule = false ∧ (M w.id).hasRule = false) : ruleTouched M ws = [] := by
  induction ws with
  | nil => simp [ruleTouched]
  | cons w ws ih =>
    obtain ⟨hr, ho⟩ := h w (by simp)
    rw [ruleTouched, List.filter_cons, hr, ho, Bool.or_false, if_bool_false]
    exact ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw')

/-- A rebased handwritten fact is flagged even when every input is sound. -/
theorem rebased_flags (deps : List Dep) (restated : List Nat) (M : Memory) (s : Nat)
    (hR : (M s).hasRule = false) (hm : (M s).mark = Mark.clear)
    (ht : (M s).truth = Truth.recorded) (hrs : marked restated s = false) :
    recomputeOne deps restated [s] M s =
      [⟨s, { M s with truth := Truth.needsVerification }, true⟩] := by
  rw [recomputeOne, hR, if_bool_false, hm, ht, hrs, Bool.not_false]
  simp [marked, Bool.true_or]

/-! ## No links: `commitFull` is `commitAll` -/

def asGraph (W : World) : Graph where
  mem := W.mem
  rows := W.rows
  revs := W.revs
  log := W.log
  links := W.deps.map fun d => ⟨d, 0, none⟩

def asActions (t : Task) : List Action :=
  t.steps.map Action.fact

def grown (p : Pending) (w : Work) (steps : List Step) : Pending :=
  { p with
    work := w
    edits := p.edits ++ steps.map (fun s => ⟨s.op.fact, s.record, s.hard⟩)
    restated := p.restated ++ (steps.filter (·.restates)).map (·.op.fact) }

theorem actAll_only_facts (n : Nat) (M0 : Memory) (p : Pending) (steps : List Step) :
    actAll n M0 p (steps.map Action.fact) =
      match runOps n p.work (steps.map (·.op)) with
      | none => none
      | some w => some (grown p w steps) := by
  induction steps generalizing p with
  | nil => simp [actAll, runOps, grown]
  | cons s ss ih =>
    by_cases hp : passes (p.work.touched.contains s.op.fact) (p.work.rows s.op.fact) s.op = true
    · simp only [List.map_cons, actAll, act, ite_eq_left hp, runOps, ih]
      cases hrun : runOps n (applyOp n p.work s.op) (ss.map (·.op)) with
      | none => rfl
      | some w =>
        simp only [grown]
        cases hr : s.restates
        · have hneg : ¬ s.restates = true := by simp [hr]
          simp [List.filter_cons_of_neg hneg, List.map_cons, List.append_assoc]
        · simp [List.filter_cons_of_pos hr, List.map_cons, List.append_assoc]
    · simp only [List.map_cons, actAll, act, ite_eq_right hp, runOps]

theorem unclosed_open (ds : List Dep) :
    unclosed (ds.map fun d => (⟨d, 0, none⟩ : EdgeRow)) = ds := by
  induction ds with
  | nil => simp [unclosed]
  | cons d ds ih =>
    rw [List.map_cons, unclosed, List.filter_cons]
    simp
    rw [← unclosed, ih]

theorem unclosed_asGraph (W : World) : unclosed (asGraph W).links = W.deps := by
  simp [asGraph, unclosed_open]

theorem asGraph_mem (W : World) : (asGraph W).mem = W.mem := rfl

theorem asGraph_rows (W : World) : (asGraph W).rows = W.rows := rfl

theorem asGraph_revs (W : World) : (asGraph W).revs = W.revs := rfl

theorem asGraph_log (W : World) : (asGraph W).log = W.log := rfl

theorem agrees_fields (fuel : Nat) (W : World) (t : Task)
    (hR : ∀ s ∈ t.steps, s.record.hasRule = false ∧ (W.mem s.op.fact).hasRule = false) :
    let G := commitFull fuel (asGraph W) (asActions t) t.limited
    let V := commitAll fuel W t
    G.mem = V.mem ∧ G.rows = V.rows ∧ G.revs = V.revs ∧ G.log = V.log := by
  intro G V
  have hstart : (startPending (asGraph W)).work = ⟨W.revs, W.rows, [], []⟩ := by
    rw [startPending, asGraph]
  have hact := actAll_only_facts (W.log.length + 1) W.mem (startPending (asGraph W)) t.steps
  rw [hstart] at hact
  cases hrun : runOps (W.log.length + 1) ⟨W.revs, W.rows, [], []⟩ (t.steps.map (·.op)) with
  | none =>
    have hn : actAll (W.log.length + 1) W.mem (startPending (asGraph W)) (asActions t) = none := by
      simpa [asActions, hrun] using hact
    simp only [G, V]
    rw [commitFull.eq_def, asGraph_log, asGraph_mem, hn, commitAll.eq_def, Task.ops, hrun]
    rw [asGraph_mem, asGraph_rows, asGraph_revs, asGraph_log]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some w =>
    have hs : actAll (W.log.length + 1) W.mem (startPending (asGraph W)) (asActions t) =
        some (grown (startPending (asGraph W)) w t.steps) := by
      simpa [asActions, hrun] using hact
    have hedit : (grown (startPending (asGraph W)) w t.steps).edits = t.edits := by
      simp [grown, startPending, Task.edits]
    have hrest : (grown (startPending (asGraph W)) w t.steps).restated = t.restated := by
      simp [grown, startPending, Task.restated]
    have hmarks : (grown (startPending (asGraph W)) w t.steps).marks = [] := by
      simp [grown, startPending]
    have htouch : ruleTouched W.mem (grown (startPending (asGraph W)) w t.steps).edits = [] := by
      rw [hedit]
      apply ruleTouched_empty
      intro e he
      simp only [Task.edits, List.mem_map] at he
      obtain ⟨s, hsm, rfl⟩ := he
      exact hR s hsm
    have hall : allWrites (asGraph W) (grown (startPending (asGraph W)) w t.steps) = t.edits := by
      have htouch' : ruleTouched W.mem t.edits = [] := hedit ▸ htouch
      rw [allWrites, hedit, hmarks, asGraph, htouch', List.nil_append, recomputeAll]
      simp
    have hdeps : unclosed (grown (startPending (asGraph W)) w t.steps).links = W.deps := by
      rw [grown, startPending, unclosed_asGraph]
    have hwork : (grown (startPending (asGraph W)) w t.steps).work = w := rfl
    have hgate :
        (t.limited && overSize (unclosed (grown (startPending (asGraph W)) w t.steps).links)
          ((allWrites (asGraph W) (grown (startPending (asGraph W)) w t.steps)).map (·.id))) =
        (t.limited && overSize W.deps (t.edits.map (·.id))) := by
      rw [hall, hdeps]
    simp only [G, V]
    rw [commitFull.eq_def, asGraph_log, asGraph_mem, hs]
    dsimp only
    rw [commitAll.eq_def, Task.ops, hrun]
    dsimp only
    rw [hgate]
    cases t.limited && overSize W.deps (t.edits.map (·.id))
    · rw [if_bool_false, hall, hdeps, hrest, hwork]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [if_bool_true, asGraph_mem, asGraph_rows, asGraph_revs, asGraph_log]
      exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## A changed rule value is a new revision -/

def answerText : Answer → Nat
  | Answer.true => 1
  | Answer.false => 0
  | Answer.unknown => 2

def changedRule (before : Memory) (w : Write) : Bool :=
  w.record.hasRule && (w.record.cached != (before w.id).cached || w.record.truth != (before w.id).truth)

def noteWrites (before : Memory) (revs : List Rev) (rows : Nat → Row) : List Write → List Rev × (Nat → Row)
  | [] => (revs, rows)
  | w :: ws =>
    if changedRule before w then
      noteWrites before (revs ++ [⟨revs.length, w.id, answerText w.record.cached, (rows w.id).rev⟩])
        (setRow rows w.id { rows w.id with rev := some revs.length }) ws
    else
      noteWrites before revs rows ws

def withRuleText (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool) : Graph :=
  let G' := commitFull fuel G acts limited
  if G'.log.length = G.log.length then G' else
    let noted := noteWrites G.mem G'.revs G'.rows (G'.log.getLast?.map (·.writes) |>.getD [])
    { G' with revs := noted.1, rows := noted.2 }

theorem note_skip (before : Memory) (revs : List Rev) (rows : Nat → Row) (w : Write)
    (h : changedRule before w = false) :
    noteWrites before revs rows [w] = (revs, rows) := by
  simp [noteWrites, h]

theorem note_one (before : Memory) (revs : List Rev) (rows : Nat → Row) (w : Write)
    (h : changedRule before w = true) :
    noteWrites before revs rows [w] =
      (revs ++ [⟨revs.length, w.id, answerText w.record.cached, (rows w.id).rev⟩],
        setRow rows w.id { rows w.id with rev := some revs.length }) := by
  simp [noteWrites, h]

theorem note_prefix (before : Memory) (revs : List Rev) (rows : Nat → Row) (ws : List Write) :
    revs <+: (noteWrites before revs rows ws).1 := by
  induction ws generalizing revs rows with
  | nil => simp [noteWrites]
  | cons w ws ih =>
    rw [noteWrites]
    split
    · exact List.IsPrefix.trans (List.prefix_append revs _) (ih _ _)
    · exact ih _ _

/-- The revision a changed rule gains points at the previous head, and its text is the rule value. -/
theorem rule_text_is_revision (before : Memory) (revs : List Rev) (rows : Nat → Row) (w : Write)
    (h : changedRule before w = true) :
    ((noteWrites before revs rows [w]).1).getLast? =
      some ⟨revs.length, w.id, answerText w.record.cached, (rows w.id).rev⟩ ∧
      ((noteWrites before revs rows [w]).2 w.id).rev = some revs.length := by
  rw [note_one before revs rows w h]
  simp [setRow]

/-! ## The clock -/

structure Moment where
  endedFacts : List Nat
  startedFacts : List Nat
  endedEdges : List (Nat × Nat)
  startedEdges : List (Nat × Nat)

def Moment.quiet (m : Moment) : Bool :=
  m.endedFacts.isEmpty && m.startedFacts.isEmpty && m.endedEdges.isEmpty && m.startedEdges.isEmpty

def closeEdges (n : Nat) (es : List (Nat × Nat)) (rows : List EdgeRow) : List EdgeRow :=
  es.foldl (fun rs e => closeRow n e.1 e.2 rs) rows

def setLive (rows : List EdgeRow) (d q : Nat) : List EdgeRow :=
  rows.map fun r =>
    if r.closedBy.isNone && r.dep.dependent == d && r.dep.prerequisite == q then
      { r with dep := { r.dep with live := true } }
    else r

def openEdges (es : List (Nat × Nat)) (rows : List EdgeRow) : List EdgeRow :=
  es.foldl (fun rs e => setLive rs e.1 e.2) rows

def clockEdits (G : Graph) (m : Moment) : List Write :=
  (m.endedFacts.map fun i => ⟨i, { G.mem i with mark := Mark.expired }, true⟩) ++
  (m.startedFacts.map fun i => ⟨i, { G.mem i with outOfTime := false }, true⟩)

def rebasedOf (m : Moment) : List Nat :=
  (m.endedEdges ++ m.startedEdges).map (·.1)

def clockEvent (fuel : Nat) (G : Graph) (m : Moment) : Graph :=
  if m.quiet then G else
    let n := G.log.length + 1
    let links := openEdges m.startedEdges (closeEdges n m.endedEdges G.links)
    let edits := clockEdits G m
    let ws := edits ++ recomputeAll (unclosed links) [] (rebasedOf m) (foldWrites G.mem edits) (rebasedOf m)
    let ran := commit fuel (unclosed links) [] G.mem ws
    { mem := ran.1
      rows := bump G.rows n ran.2
      revs := G.revs
      log := G.log ++ [⟨n, G.log.length, [], ran.2⟩]
      links := links }

theorem clock_quiet (fuel : Nat) (G : Graph) (m : Moment) (h : m.quiet = true) :
    clockEvent fuel G m = G := by
  simp [clockEvent, h]

theorem clock_appends (fuel : Nat) (G : Graph) (m : Moment) (h : m.quiet = false) :
    (clockEvent fuel G m).log.length = G.log.length + 1 := by
  simp [clockEvent, h]

theorem clock_expire_one (G : Graph) (i : Nat) :
    (foldWrites G.mem (clockEdits G ⟨[i], [], [], []⟩) i).mark = Mark.expired := by
  simp [clockEdits, foldWrites, write]

theorem clock_start_one (G : Graph) (i : Nat) :
    (foldWrites G.mem (clockEdits G ⟨[], [i], [], []⟩) i).outOfTime = false := by
  simp [clockEdits, foldWrites, write]

theorem close_one (n d q : Nat) (live : Bool) (opened : Nat) :
    closeRow n d q [⟨⟨d, q, live⟩, opened, none⟩] = [⟨⟨d, q, live⟩, opened, some n⟩] := by
  simp [closeRow]

theorem start_one (d q : Nat) (live : Bool) (opened : Nat) :
    setLive [⟨⟨d, q, live⟩, opened, none⟩] d q = [⟨⟨d, q, true⟩, opened, none⟩] := by
  simp [setLive]

/-! ## Retract closes contradictions -/

structure ContraRow where
  lo : Nat
  hi : Nat
  opened : Nat
  closedBy : Option Nat
  deriving DecidableEq, Repr

def touches (c : ContraRow) (i : Nat) : Bool :=
  c.lo == i || c.hi == i

def alreadyContra (cs : List ContraRow) (lo hi : Nat) : Bool :=
  cs.any fun c => c.closedBy.isNone && c.lo == lo && c.hi == hi

/-- Stored once, smaller fact first. A fact cannot contradict itself. There is no date and no
waiting flag on the row. -/
def openDispute (n a b : Nat) (cs : List ContraRow) : Option (List ContraRow) :=
  if a = b then none else
    let lo := min a b
    let hi := max a b
    if alreadyContra cs lo hi then some cs else some (cs ++ [⟨lo, hi, n, none⟩])

def retractCloses (n i : Nat) (cs : List ContraRow) : List ContraRow :=
  cs.map fun c =>
    if c.closedBy.isNone && touches c i then { c with closedBy := some n } else c

def stillOpen (cs : List ContraRow) (i : Nat) : Bool :=
  cs.any fun c => c.closedBy.isNone && touches c i

def releaseSide (M : Memory) (j : Nat) (after : List ContraRow) : List Write :=
  if stillOpen after j || (M j).mark != Mark.clear then []
  else [⟨j, { M j with truth := Truth.needsVerification }, true⟩]

theorem dispute_self (n a : Nat) (cs : List ContraRow) : openDispute n a a cs = none := by
  simp [openDispute]

theorem dispute_once (n a b : Nat) (cs : List ContraRow) (hne : a ≠ b)
    (hd : alreadyContra cs (min a b) (max a b) = true) : openDispute n a b cs = some cs := by
  simp [openDispute, hne, hd]

theorem dispute_adds (n a b : Nat) (cs : List ContraRow) (hne : a ≠ b)
    (hd : alreadyContra cs (min a b) (max a b) = false) :
    openDispute n a b cs = some (cs ++ [⟨min a b, max a b, n, none⟩]) := by
  simp [openDispute, hne, hd]

theorem retract_closes_touching (n : Nat) (c : ContraRow) (ho : c.closedBy = none)
    (ht : touches c c.lo = true) :
    retractCloses n c.lo [c] = [{ c with closedBy := some n }] := by
  simp [retractCloses, ho, ht]

theorem retract_keeps_closed (n i : Nat) (c : ContraRow) (hc : c.closedBy.isSome = true) :
    retractCloses n i [c] = [c] := by
  cases hc' : c.closedBy
  · simp [hc'] at hc
  · simp [retractCloses, hc']

theorem release_last (M : Memory) (j : Nat) (after : List ContraRow)
    (hs : stillOpen after j = false) (hm : (M j).mark = Mark.clear) :
    releaseSide M j after = [⟨j, { M j with truth := Truth.needsVerification }, true⟩] := by
  simp [releaseSide, hs, hm]

/-! ## Retry around the full commit -/

structure Service where
  graph : Graph
  keys : List (Nat × Nat × Nat)

def serveFull (fuel : Nat) (S : Service) (key : Option Nat) (digest : Nat) (acts : List Action)
    (limited : Bool) : Service × Reply :=
  match key with
  | none =>
    if (commitFull fuel S.graph acts limited).log.length = S.graph.log.length + 1 then
      (⟨commitFull fuel S.graph acts limited, S.keys⟩, Reply.event (S.graph.log.length + 1) false)
    else
      (S, Reply.refused)
  | some k =>
    match lookup S.keys k with
    | some (d, j) => if d = digest then (S, Reply.event j true) else (S, Reply.refused)
    | none =>
      if (commitFull fuel S.graph acts limited).log.length = S.graph.log.length + 1 then
        (⟨commitFull fuel S.graph acts limited, S.keys ++ [(k, digest, S.graph.log.length + 1)]⟩,
          Reply.event (S.graph.log.length + 1) false)
      else
        (S, Reply.refused)

theorem full_retry_same (fuel : Nat) (S : Service) (k h j : Nat) (acts : List Action) (limited : Bool)
    (hb : lookup S.keys k = some (h, j)) :
    serveFull fuel S (some k) h acts limited = (S, Reply.event j true) := by
  simp [serveFull, hb]

theorem full_retry_different (fuel : Nat) (S : Service) (k h h' j : Nat) (acts : List Action)
    (limited : Bool) (hb : lookup S.keys k = some (h, j)) (hne : h ≠ h') :
    serveFull fuel S (some k) h' acts limited = (S, Reply.refused) := by
  simp [serveFull, hb, hne]

theorem full_refused_binds_nothing (fuel : Nat) (S : Service) (k digest : Nat) (acts : List Action)
    (limited : Bool) (hfree : lookup S.keys k = none)
    (hno : commitFull fuel S.graph acts limited = S.graph) :
    serveFull fuel S (some k) digest acts limited = (S, Reply.refused) := by
  simp [serveFull, hfree, hno]

def serveFullAll (fuel : Nat) (S : Service) : List (Option Nat × Nat × List Action × Bool) → Service
  | [] => S
  | (k, d, acts, limited) :: rs => serveFullAll fuel (serveFull fuel S k d acts limited).1 rs

theorem serveFull_keys_grow (fuel : Nat) (S : Service) (key : Option Nat) (digest : Nat)
    (acts : List Action) (limited : Bool) :
    ∃ more, (serveFull fuel S key digest acts limited).1.keys = S.keys ++ more := by
  unfold serveFull
  split
  · split <;> exact ⟨[], by simp⟩
  · split
    · split <;> exact ⟨[], by simp⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨[], by simp⟩

theorem serveFullAll_keeps_binding (fuel : Nat) (S : Service)
    (rs : List (Option Nat × Nat × List Action × Bool)) (k : Nat) (x : Nat × Nat)
    (h : lookup S.keys k = some x) : lookup (serveFullAll fuel S rs).keys k = some x := by
  induction rs generalizing S with
  | nil => exact h
  | cons r rs ih =>
    apply ih
    obtain ⟨more, hm⟩ := serveFull_keys_grow fuel S r.1 r.2.1 r.2.2.1 r.2.2.2
    rw [hm]
    exact lookup_append _ _ _ _ h

/-- A key bound on the full commit still answers with its event after any later requests. -/
theorem full_idempotent_retry (fuel : Nat) (S : Service)
    (rs : List (Option Nat × Nat × List Action × Bool)) (k h j : Nat) (acts : List Action)
    (limited : Bool) (hb : lookup S.keys k = some (h, j)) :
    serveFull fuel (serveFullAll fuel S rs) (some k) h acts limited =
      (serveFullAll fuel S rs, Reply.event j true) :=
  full_retry_same fuel _ k h j acts limited (serveFullAll_keeps_binding fuel S rs k _ hb)

-- Setting fact 1's rule asks for a recompute of fact 1. The clock expires fact 0 and does append.
def ruleEdit : Write :=
  ⟨1, { exampleMemory 1 with hasRule := true }, true⟩

#guard ruleTouched exampleMemory [ruleEdit] == [1]

def quietMoment : Moment := ⟨[], [], [], []⟩

#guard (clockEvent 4 exampleGraph quietMoment).log.length == 1
#guard (clockEvent 4 exampleGraph quietMoment).links == exampleGraph.links

def endZero : Moment := ⟨[0], [], [], []⟩

#guard (clockEvent 4 exampleGraph endZero).log.length == 2
#guard ((clockEvent 4 exampleGraph endZero).mem 0).mark == Mark.expired

def oneContra : List ContraRow := [⟨0, 1, 1, none⟩]

#guard openDispute 2 1 0 oneContra == some oneContra
#guard openDispute 2 0 0 [] == none
#guard retractCloses 3 0 oneContra == [⟨0, 1, 1, some 3⟩]
#guard releaseSide exampleMemory 1 (retractCloses 3 0 oneContra) ==
  [⟨1, { exampleMemory 1 with truth := Truth.needsVerification }, true⟩]

end Cairn
