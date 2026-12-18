import CairnFormal.Link

/-! # The rest of one commit

What `commitFull` still left out, as `op_set`, `op_revise`, `expire_due`, `invalidate` and
`_replay` run it in `server/cairn/graph.py`.

* A revise of a rule asks for a recompute, as does a set that writes the rule. A set that only
  changes the state of a fact which already has a rule does not.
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

/-! ## Who asks for a recompute -/

/-- A set that does not write the rule asks for nothing, even when the fact already has one. -/
theorem set_does_not_recompute (before : Memory) (s : Step) (ht : s.op.text = none)
    (hw : s.writesRule = false) : asksRecompute before s = false := by
  simp [asksRecompute, ht, hw]

/-- A revise of a fact that already has a rule asks for a recompute. -/
theorem revise_old_rule (before : Memory) (s : Step) (ht : (s.op.text).isSome = true)
    (ho : (before s.op.fact).hasRule = true) : asksRecompute before s = true := by
  simp [asksRecompute, ht, ho, Bool.or_true]

/-- A set that writes the rule asks for a recompute. -/
theorem set_writes_rule (before : Memory) (s : Step) (ht : s.op.text = none)
    (hw : s.writesRule = true) : asksRecompute before s = true := by
  simp [asksRecompute, ht, hw]

theorem fold_no_rule (M : Memory) (edits : List Write) (j : Nat) (hM : (M j).hasRule = false)
    (he : ∀ w ∈ edits, w.record.hasRule = false) : (foldWrites M edits j).hasRule = false := by
  induction edits generalizing M with
  | nil => simp [foldWrites, hM]
  | cons w ws ih =>
    have hw := he w (by simp)
    by_cases hj : w.id = j
    · exact ih (write M w.id w.record) (by simp [write, hj, hw])
        fun w' hw' => he w' (List.mem_cons_of_mem _ hw')
    · have hne : j ≠ w.id := fun h => hj h.symm
      exact ih (write M w.id w.record) (by rw [write, ite_eq_right hne]; exact hM)
        fun w' hw' => he w' (List.mem_cons_of_mem _ hw')

/-- The facts a run of steps puts in the recompute set. -/
def asked (M0 : Memory) (edits : List Write) : List Step → List Nat
  | [] => []
  | s :: ss =>
    (if asksRecompute (foldWrites M0 edits) s then [s.op.fact] else []) ++
      asked M0 (edits ++ [⟨s.op.fact, s.record, s.hard⟩]) ss

theorem asked_empty (M0 : Memory) (edits : List Write) (steps : List Step)
    (hM : ∀ s ∈ steps, (M0 s.op.fact).hasRule = false)
    (he : ∀ w ∈ edits, w.record.hasRule = false)
    (hs : ∀ s ∈ steps, s.writesRule = false ∧ s.record.hasRule = false) :
    asked M0 edits steps = [] := by
  induction steps generalizing edits with
  | nil => simp [asked]
  | cons s ss ih =>
    have hs0 := hs s (by simp)
    have hcur : asksRecompute (foldWrites M0 edits) s = false := by
      have ho := fold_no_rule M0 edits s.op.fact (hM s (by simp)) he
      cases ht : s.op.text with
      | none => simp [asksRecompute, ht, hs0.1]
      | some t => simp [asksRecompute, ht, hs0.1, hs0.2, ho]
    rw [asked, hcur, if_bool_false]
    apply ih
    · intro s' hs'
      exact hM s' (List.mem_cons_of_mem _ hs')
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact he w hw
      · rw [List.mem_singleton] at hw
        subst hw
        exact hs0.2
    · intro s' hs'
      exact hs s' (List.mem_cons_of_mem _ hs')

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

def grown (M0 : Memory) (p : Pending) (w : Work) (steps : List Step) : Pending :=
  { p with
    work := w
    edits := p.edits ++ steps.map (fun s => ⟨s.op.fact, s.record, s.hard⟩)
    marks := p.marks ++ asked M0 p.edits steps
    restated := p.restated ++ (steps.filter (·.restates)).map (·.op.fact) }

theorem actAll_only_facts (n : Nat) (M0 : Memory) (p : Pending) (steps : List Step) :
    actAll n M0 p (steps.map Action.fact) =
      match runOps n p.work (steps.map (·.op)) with
      | none => none
      | some w => some (grown M0 p w steps) := by
  induction steps generalizing p with
  | nil => simp [actAll, runOps, grown, asked]
  | cons s ss ih =>
    by_cases hp : passes (p.work.touched.contains s.op.fact) (p.work.rows s.op.fact) s.op = true
    · simp only [List.map_cons, actAll, act, ite_eq_left hp, runOps]
      by_cases ha : asksRecompute (foldWrites M0 p.edits) s = true
      · simp only [ite_eq_left ha, ih]
        cases hrun : runOps n (applyOp n p.work s.op) (ss.map (·.op)) with
        | none => rfl
        | some w =>
          simp only [grown, asked, ha]
          cases hr : s.restates
          · have hneg : ¬ s.restates = true := by simp [hr]
            simp [List.filter_cons_of_neg hneg, List.map_cons, List.append_assoc]
          · simp [List.filter_cons_of_pos hr, List.map_cons, List.append_assoc]
      · simp only [ite_eq_right ha, ih]
        cases hrun : runOps n (applyOp n p.work s.op) (ss.map (·.op)) with
        | none => rfl
        | some w =>
          simp only [grown, asked, ha, if_bool_false]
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
    (hR : ∀ s ∈ t.steps, s.writesRule = false ∧ s.record.hasRule = false ∧
      (W.mem s.op.fact).hasRule = false) :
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
        some (grown W.mem (startPending (asGraph W)) w t.steps) := by
      simpa [asActions, hrun] using hact
    have hedit : (grown W.mem (startPending (asGraph W)) w t.steps).edits = t.edits := by
      simp [grown, startPending, Task.edits]
    have hrest : (grown W.mem (startPending (asGraph W)) w t.steps).restated = t.restated := by
      simp [grown, startPending, Task.restated]
    have hmarks : (grown W.mem (startPending (asGraph W)) w t.steps).marks = [] := by
      have hask : asked W.mem [] t.steps = [] :=
        asked_empty W.mem [] t.steps
          (fun s hs => (hR s hs).2.2) (by simp)
          (fun s hs => ⟨(hR s hs).1, (hR s hs).2.1⟩)
      simp [grown, startPending, hask]
    have hall : allWrites (asGraph W) (grown W.mem (startPending (asGraph W)) w t.steps) = t.edits := by
      rw [allWrites, hedit, hmarks, asGraph, recomputeAll]
      simp
    have hdeps : unclosed (grown W.mem (startPending (asGraph W)) w t.steps).links = W.deps := by
      rw [grown, startPending, unclosed_asGraph]
    have hwork : (grown W.mem (startPending (asGraph W)) w t.steps).work = w := rfl
    have hgate :
        (t.limited && overSize (unclosed (grown W.mem (startPending (asGraph W)) w t.steps).links)
          ((allWrites (asGraph W) (grown W.mem (startPending (asGraph W)) w t.steps)).map (·.id))) =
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

/-- A revision is added only when the rule's result changes. A change of the truth label alone
is an update. The comparison is with the record this write replaces. -/
def changedRule (replaced : Record) (w : Write) : Bool :=
  w.record.hasRule && w.record.cached != replaced.cached

def noteWrites (cur : Memory) (revs : List Rev) (rows : Nat → Row) : List Write → List Rev × (Nat → Row)
  | [] => (revs, rows)
  | w :: ws =>
    if changedRule (cur w.id) w then
      noteWrites (write cur w.id w.record)
        (revs ++ [⟨revs.length, w.id, answerText w.record.cached, (rows w.id).rev⟩])
        (setRow rows w.id { rows w.id with rev := some revs.length }) ws
    else
      noteWrites (write cur w.id w.record) revs rows ws

def withRuleText (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool) : Graph :=
  let G' := commitFull fuel G acts limited
  if G'.log.length = G.log.length then G' else
    let noted := noteWrites G.mem G'.revs G'.rows (G'.log.getLast?.map (·.writes) |>.getD [])
    { G' with revs := noted.1, rows := noted.2 }

theorem truth_keeps_text (replaced : Record) (w : Write) (hr : w.record.hasRule = true)
    (hc : w.record.cached = replaced.cached) : changedRule replaced w = false := by
  simp [changedRule, hr, hc]

theorem note_skip (cur : Memory) (revs : List Rev) (rows : Nat → Row) (w : Write)
    (h : changedRule (cur w.id) w = false) :
    noteWrites cur revs rows [w] = (revs, rows) := by
  simp [noteWrites, h]

theorem note_one (cur : Memory) (revs : List Rev) (rows : Nat → Row) (w : Write)
    (h : changedRule (cur w.id) w = true) :
    noteWrites cur revs rows [w] =
      (revs ++ [⟨revs.length, w.id, answerText w.record.cached, (rows w.id).rev⟩],
        setRow rows w.id { rows w.id with rev := some revs.length }) := by
  simp [noteWrites, h]

theorem note_prefix (cur : Memory) (revs : List Rev) (rows : Nat → Row) (ws : List Write) :
    revs <+: (noteWrites cur revs rows ws).1 := by
  induction ws generalizing cur revs rows with
  | nil => simp [noteWrites]
  | cons w ws ih =>
    rw [noteWrites]
    split
    · exact List.IsPrefix.trans (List.prefix_append revs _) (ih _ _ _)
    · exact ih _ _ _

/-- The revision a changed rule gains points at the previous head, and its text is the rule value. -/
theorem rule_text_is_revision (cur : Memory) (revs : List Rev) (rows : Nat → Row) (w : Write)
    (h : changedRule (cur w.id) w = true) :
    ((noteWrites cur revs rows [w]).1).getLast? =
      some ⟨revs.length, w.id, answerText w.record.cached, (rows w.id).rev⟩ ∧
      ((noteWrites cur revs rows [w]).2 w.id).rev = some revs.length := by
  rw [note_one cur revs rows w h]
  simp [setRow]

theorem note_chains (cur : Memory) (revs : List Rev) (rows : Nat → Row) (ws : List Write)
    (hc : Chains revs rows) :
    Chains (noteWrites cur revs rows ws).1 (noteWrites cur revs rows ws).2 := by
  induction ws generalizing cur revs rows with
  | nil => simp [noteWrites, hc]
  | cons w ws ih =>
    rw [noteWrites]
    split
    · exact ih _ _ _
        (chains_add revs rows w.id (answerText w.record.cached) (rows w.id).version hc)
    · exact ih _ _ _ hc

theorem withRuleText_chains (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool)
    (hc : Chains G.revs G.rows) :
    Chains (withRuleText fuel G acts limited).revs (withRuleText fuel G acts limited).rows := by
  have hc' := commitFull_chains fuel G acts limited hc
  unfold withRuleText
  by_cases hlen : (commitFull fuel G acts limited).log.length = G.log.length
  · simp [hlen, hc']
  · simp [hlen]
    exact note_chains G.mem _ _ _ hc'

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

theorem reaches_same_ends {es es' : List Dep}
    (hs : ∀ e' ∈ es', ∃ e ∈ es, e.dependent = e'.dependent ∧ e.prerequisite = e'.prerequisite)
    {node start : Nat} (h : Reaches es' node start) : Reaches es node start := by
  induction h with
  | refl => exact Reaches.refl _
  | step e' he' _ ih =>
    obtain ⟨e, he, hd, hp⟩ := hs e' he'
    have step := Reaches.step e he (hd ▸ ih)
    exact hp ▸ step

theorem acyclic_same_ends (es es' : List Dep) (hA : Acyclic es)
    (hs : ∀ e' ∈ es', ∃ e ∈ es, e.dependent = e'.dependent ∧ e.prerequisite = e'.prerequisite) :
    Acyclic es' := by
  intro e' he' hc
  obtain ⟨e, he, hd, hp⟩ := hs e' he'
  have hreach : Reaches es e'.dependent e'.prerequisite := reaches_same_ends hs hc
  rw [← hd, ← hp] at hreach
  exact hA e he hreach

def retouch (r : EdgeRow) (d q : Nat) : EdgeRow :=
  if r.closedBy.isNone && r.dep.dependent == d && r.dep.prerequisite == q then
    { r with dep := { r.dep with live := true } }
  else r

theorem retouch_closed (r : EdgeRow) (d q : Nat) : (retouch r d q).closedBy = r.closedBy := by
  unfold retouch
  split <;> rfl

theorem retouch_ends (r : EdgeRow) (d q : Nat) :
    (retouch r d q).dep.dependent = r.dep.dependent ∧
      (retouch r d q).dep.prerequisite = r.dep.prerequisite := by
  unfold retouch
  split <;> exact ⟨rfl, rfl⟩

theorem setLive_eq (rows : List EdgeRow) (d q : Nat) :
    setLive rows d q = rows.map (retouch · d q) := by
  simp [setLive, retouch]

theorem unclosed_setLive (rows : List EdgeRow) (d q : Nat) :
    ∀ x ∈ unclosed (setLive rows d q),
      ∃ e ∈ unclosed rows, e.dependent = x.dependent ∧ e.prerequisite = x.prerequisite := by
  induction rows with
  | nil =>
    intro x hx
    simp [setLive, unclosed] at hx
  | cons r rs ih =>
    intro x hx
    rw [setLive_eq, List.map_cons, ← setLive_eq] at hx
    have hcl : (retouch r d q).closedBy.isNone = r.closedBy.isNone := by
      rw [retouch_closed]
    by_cases hop : r.closedBy.isNone = true
    · have hpos : (retouch r d q).closedBy.isNone = true := by rw [hcl]; exact hop
      rw [unclosed, List.filter_cons, hpos, if_bool_true, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨r.dep, ?_, (retouch_ends r d q).1.symm, (retouch_ends r d q).2.symm⟩
        rw [unclosed, List.filter_cons, hop, if_bool_true]
        exact List.mem_cons_self
      · have hx' : x ∈ unclosed (setLive rs d q) := by rw [unclosed]; exact hx
        obtain ⟨e, he, hd, hp⟩ := ih x hx'
        refine ⟨e, ?_, hd, hp⟩
        rw [unclosed, List.filter_cons, hop, if_bool_true, List.map_cons]
        exact List.mem_cons_of_mem _ (by rw [unclosed] at he; exact he)
    · have hneg : (retouch r d q).closedBy.isNone = false := by
        cases h : (retouch r d q).closedBy.isNone
        · rfl
        · rw [hcl] at h
          exact absurd h hop
      rw [unclosed, List.filter_cons, hneg, if_bool_false] at hx
      have hx' : x ∈ unclosed (setLive rs d q) := by rw [unclosed]; exact hx
      obtain ⟨e, he, hd, hp⟩ := ih x hx'
      refine ⟨e, ?_, hd, hp⟩
      have hdrop : r.closedBy.isNone = false := by
        cases h : r.closedBy.isNone
        · rfl
        · exact absurd h hop
      rw [unclosed, List.filter_cons, hdrop, if_bool_false]
      rw [unclosed] at he
      exact he

theorem unclosed_openEdges (es : List (Nat × Nat)) (rows : List EdgeRow) :
    ∀ x ∈ unclosed (openEdges es rows),
      ∃ e ∈ unclosed rows, e.dependent = x.dependent ∧ e.prerequisite = x.prerequisite := by
  induction es generalizing rows with
  | nil =>
    intro x hx
    exact ⟨x, hx, rfl, rfl⟩
  | cons e es ih =>
    intro x hx
    simp only [openEdges, List.foldl_cons] at hx
    obtain ⟨y, hy, hd, hp⟩ := ih _ x hx
    obtain ⟨z, hz, hd', hp'⟩ := unclosed_setLive rows e.1 e.2 y hy
    exact ⟨z, hz, hd'.trans hd, hp'.trans hp⟩

theorem unclosed_closeEdges (n : Nat) (es : List (Nat × Nat)) (rows : List EdgeRow) :
    ∀ x ∈ unclosed (closeEdges n es rows), x ∈ unclosed rows := by
  induction es generalizing rows with
  | nil =>
    intro x hx
    exact hx
  | cons e es ih =>
    intro x hx
    simp only [closeEdges, List.foldl_cons] at hx
    exact unclosed_closeRow n e.1 e.2 rows x (ih _ x hx)

theorem clock_not_quiet {m : Moment} (h : ¬ m.quiet = true) : m.quiet = false := by
  cases hm : m.quiet
  · rfl
  · exact absurd hm h

theorem clock_edge_ends (fuel : Nat) (G : Graph) (m : Moment) (h : m.quiet = false) :
    ∀ x ∈ unclosed (clockEvent fuel G m).links,
      ∃ e ∈ unclosed G.links, e.dependent = x.dependent ∧ e.prerequisite = x.prerequisite := by
  intro x hx
  simp only [clockEvent, h, if_bool_false] at hx
  obtain ⟨y, hy, hd, hp⟩ := unclosed_openEdges m.startedEdges _ x hx
  exact ⟨y, unclosed_closeEdges (G.log.length + 1) m.endedEdges G.links y hy, hd, hp⟩

theorem clock_acyclic (fuel : Nat) (G : Graph) (m : Moment) (hA : Acyclic (unclosed G.links)) :
    Acyclic (unclosed (clockEvent fuel G m).links) := by
  by_cases hq : m.quiet = true
  · simp [clockEvent, hq, hA]
  · exact acyclic_same_ends _ _ hA (clock_edge_ends fuel G m (clock_not_quiet hq))

theorem clock_log_prefix (fuel : Nat) (G : Graph) (m : Moment) :
    G.log <+: (clockEvent fuel G m).log := by
  by_cases hq : m.quiet = true
  · simp [clockEvent, hq]
  · simp [clockEvent, clock_not_quiet hq, List.prefix_append]

theorem clock_keeps_events (fuel : Nat) (G : Graph) (m : Moment) (i : Nat) (e : Entry)
    (h : G.log[i]? = some e) : (clockEvent fuel G m).log[i]? = some e :=
  prefix_get (clock_log_prefix fuel G m) h

theorem clock_keeps_revs (fuel : Nat) (G : Graph) (m : Moment) :
    (clockEvent fuel G m).revs = G.revs := by
  by_cases hq : m.quiet = true
  · simp [clockEvent, hq]
  · simp [clockEvent, clock_not_quiet hq]

theorem clock_replay (fuel : Nat) (G : Graph) (m : Moment) (M0 : Memory)
    (h : G.mem = replay M0 G.log) :
    (clockEvent fuel G m).mem = replay M0 (clockEvent fuel G m).log := by
  by_cases hq : m.quiet = true
  · simp [clockEvent, hq, h]
  · simp only [clockEvent, clock_not_quiet hq, if_bool_false]
    rw [replay_append, ← h]
    exact commit_replay _ _ _ _ _

inductive Happening where
  | task (acts : List Action) (limited : Bool)
  | clock (m : Moment)

def mixedHistory (fuel : Nat) (G : Graph) : List Happening → Graph
  | [] => G
  | Happening.task acts limited :: hs => mixedHistory fuel (commitFull fuel G acts limited) hs
  | Happening.clock m :: hs => mixedHistory fuel (clockEvent fuel G m) hs

theorem mixedHistory_replay (fuel : Nat) (G : Graph) (hs : List Happening) (h : G.log = []) :
    (mixedHistory fuel G hs).mem = replay G.mem (mixedHistory fuel G hs).log := by
  have hinv : ∀ (V : Graph) (us : List Happening), V.mem = replay G.mem V.log →
      (mixedHistory fuel V us).mem = replay G.mem (mixedHistory fuel V us).log := by
    intro V us hV
    induction us generalizing V with
    | nil => exact hV
    | cons u us ih =>
      cases u with
      | task acts limited => exact ih _ (commitFull_replay fuel V acts limited G.mem hV)
      | clock m => exact ih _ (clock_replay fuel V m G.mem hV)
  exact hinv G hs (by rw [h]; rfl)

theorem mixedHistory_acyclic (fuel : Nat) (G : Graph) (hs : List Happening)
    (hA : Acyclic (unclosed G.links)) : Acyclic (unclosed (mixedHistory fuel G hs).links) := by
  induction hs generalizing G with
  | nil => exact hA
  | cons u us ih =>
    cases u with
    | task acts limited => exact ih _ (commitFull_acyclic fuel G acts limited hA)
    | clock m => exact ih _ (clock_acyclic fuel G m hA)

theorem mixedHistory_keeps_events (fuel : Nat) (G : Graph) (hs : List Happening) (i : Nat)
    (e : Entry) (h : G.log[i]? = some e) : (mixedHistory fuel G hs).log[i]? = some e := by
  induction hs generalizing G with
  | nil => exact h
  | cons u us ih =>
    cases u with
    | task acts limited => exact ih _ (prefix_get (commitFull_grows fuel G acts limited).2 h)
    | clock m => exact ih _ (clock_keeps_events fuel G m i e h)

/-! ## Retract and expiry close contradictions

The rows are `Contra` from `Contradict.lean`. Retract and the clock's expiry both close every
unclosed row a fact belongs to. The row remains. A side left with no open contradiction, and
not itself retracted or expired, is set to `needs_verification`. These rows are not a field of
`Graph`. -/

def retractCloses (n i : Nat) (es : List Contra) : List Contra :=
  es.map fun e => if e.on i then { e with closedBy := some n } else e

/-- Expiry closes the same rows retract closes, once for each fact whose date has fallen due. -/
def closeTouched (n : Nat) : List Nat → List Contra → List Contra
  | [], es => es
  | i :: is, es => closeTouched n is (retractCloses n i es)

def releaseSide (M : Memory) (j : Nat) (after : List Contra) : List Write :=
  if stillContradicted after j || (M j).mark != Mark.clear then []
  else [⟨j, { M j with truth := Truth.needsVerification }, true⟩]

theorem retract_closes_all (n i : Nat) (es : List Contra) :
    stillContradicted (retractCloses n i es) i = false := by
  rw [stillContradicted, List.any_eq_false]
  intro e he
  simp only [retractCloses, List.mem_map] at he
  obtain ⟨e0, _, rfl⟩ := he
  cases h0 : e0.on i
  · rw [if_bool_false, h0]
    exact Bool.false_ne_true
  · rw [if_bool_true]
    simp [Contra.on]

theorem retract_keeps_rows (n i : Nat) (es : List Contra) :
    (retractCloses n i es).length = es.length := by
  simp [retractCloses]

theorem retract_no_reopen (n k : Nat) (es : List Contra) (j : Nat)
    (h : stillContradicted es j = false) :
    stillContradicted (retractCloses n k es) j = false := by
  rw [stillContradicted, List.any_eq_false] at h ⊢
  intro e he
  simp only [retractCloses, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  cases h0 : e0.on k
  · rw [if_bool_false]
    exact h e0 he0
  · rw [if_bool_true]
    simp [Contra.on]

theorem closeTouched_keeps (n : Nat) (facts : List Nat) (es : List Contra) (j : Nat)
    (h : stillContradicted es j = false) :
    stillContradicted (closeTouched n facts es) j = false := by
  induction facts generalizing es with
  | nil => simpa [closeTouched] using h
  | cons i is ih =>
    rw [closeTouched]
    exact ih _ (retract_no_reopen n i es j h)

/-- Every fact the clock expires, or a retract names, is left with no open contradiction. -/
theorem expire_closes (n : Nat) (facts : List Nat) (es : List Contra) (i : Nat) (hi : i ∈ facts) :
    stillContradicted (closeTouched n facts es) i = false := by
  induction facts generalizing es with
  | nil => simp at hi
  | cons j js ih =>
    rw [closeTouched]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact closeTouched_keeps n js _ i (retract_closes_all n i es)
    · exact ih _ hi

theorem release_last (M : Memory) (j : Nat) (after : List Contra)
    (hs : stillContradicted after j = false) (hm : (M j).mark = Mark.clear) :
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

-- A set that only changes state on a rule does not ask. A revise of that rule does.
def setState : Step :=
  ⟨⟨1, none, some 1, none⟩, { exampleMemory 1 with phase := Phase.open }, false, false, false⟩

def reviseRule : Step :=
  ⟨⟨1, some 4, some 1, none⟩, exampleMemory 1, true, false, false⟩

#guard asksRecompute exampleMemory setState == false
#guard asksRecompute exampleMemory reviseRule == true

def quietMoment : Moment := ⟨[], [], [], []⟩

#guard (clockEvent 4 exampleGraph quietMoment).log.length == 1
#guard (clockEvent 4 exampleGraph quietMoment).links == exampleGraph.links

def endZero : Moment := ⟨[0], [], [], []⟩

#guard (clockEvent 4 exampleGraph endZero).log.length == 2
#guard ((clockEvent 4 exampleGraph endZero).mem 0).mark == Mark.expired

def twoContra : List Contra := [⟨0, 1, 1, none⟩, ⟨0, 2, 1, none⟩]

#guard openContra 2 twoContra 1 0 none none == some twoContra
#guard openContra 2 [] 0 0 none none == none
#guard stillContradicted (retractCloses 3 0 twoContra) 0 == false
#guard stillContradicted (closeTouched 4 [0] twoContra) 0 == false
#guard (retractCloses 3 0 twoContra).length == 2
#guard releaseSide exampleMemory 1 (retractCloses 3 0 twoContra) ==
  [⟨1, { exampleMemory 1 with truth := Truth.needsVerification }, true⟩]

end Cairn
