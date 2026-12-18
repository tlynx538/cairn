import CairnFormal.Serve

/-! # Links inside the commit

`commitAll` kept the `DEPENDS_ON` edges fixed. The server's `link` and `unlink` change them inside
the task, and the rest of the commit then works on the edges the operations left:

* `link` refuses the whole task when either fact is retracted or expired, when the edge would be
  a self-edge, or when the new prerequisite already reaches the new dependent through unclosed
  edges, waiting ones included. An edge that is already open is kept as it is.
* `unlink` closes the open edge, and the row remains. No such edge refuses the task.
* Both put the dependent in the recompute set. A `set` or `revise` that leaves a rule, or edits a
  fact that already has one, does too. After the operations, a rule there is recomputed, and a
  handwritten fact there that is `recorded` and was not revised or verified in this task is flagged
  when an input is unsound or, for the clock, when the fact was rebased.
* The size gate measures the live cone on the edges after the operations, and the spread follows
  those same edges.

The cycle test is computed, not assumed: `reachB` is a bounded closure, proved equal to
`Reaches`. So every graph the commit leaves is acyclic when the one before was. -/

namespace Cairn

/-! ## A cycle test that computes -/

/-- The prerequisites, one step away, of the facts in `S`, through any edge in `es`. -/
def up (es : List Dep) (S : List Nat) : List Nat :=
  (es.filter fun e => S.contains e.dependent).map (·.prerequisite)

theorem mem_up (es : List Dep) (S : List Nat) (j : Nat) :
    j ∈ up es S ↔ ∃ e ∈ es, e.dependent ∈ S ∧ e.prerequisite = j := by
  simp [up, List.mem_filter, and_assoc]

def grow (es : List Dep) (S : List Nat) : List Nat :=
  insertAll S (up es S)

def iter (es : List Dep) (S : List Nat) : Nat → List Nat
  | 0 => S
  | k + 1 => grow es (iter es S k)

/-- `start` reaches `node` through the edges of `es`, live or not. -/
def reachB (es : List Dep) (start node : Nat) : Bool :=
  (iter es [start] (es.length + 1)).contains node

theorem insertAll_length_ge (seen js : List Nat) : seen.length ≤ (insertAll seen js).length := by
  induction js generalizing seen with
  | nil => simp [insertAll]
  | cons k js ih =>
    unfold insertAll
    split
    · exact ih seen
    · have := ih (seen ++ [k])
      simp at this
      omega

theorem insertAll_grows (seen js : List Nat) (j : Nat) (hj : j ∈ js) (hn : j ∉ seen) :
    seen.length < (insertAll seen js).length := by
  induction js generalizing seen with
  | nil => cases hj
  | cons k js ih =>
    unfold insertAll
    split
    · rename_i hc
      have hk : k ∈ seen := List.contains_iff_mem.mp hc
      rcases List.mem_cons.mp hj with rfl | hjs
      · exact absurd hk hn
      · exact ih seen hjs hn
    · have := insertAll_length_ge (seen ++ [k]) js
      simp at this
      omega

theorem insertAll_all_mem (seen js : List Nat) (h : ∀ j ∈ js, j ∈ seen) : insertAll seen js = seen := by
  induction js with
  | nil => rfl
  | cons k js ih =>
    have hk : seen.contains k = true := List.contains_iff_mem.mpr (h k (by simp))
    unfold insertAll
    rw [hk, if_bool_true]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem iter_mono (es : List Dep) (S : List Nat) (k : Nat) (j : Nat) (hj : j ∈ S) :
    j ∈ iter es S k := by
  induction k with
  | zero => exact hj
  | succ k ih => exact (insertAll_mem _ _ j).mpr (Or.inl ih)

theorem iter_sound (es : List Dep) (S : List Nat) (k : Nat) (j : Nat) (hj : j ∈ iter es S k) :
    ∃ s ∈ S, Reaches es j s := by
  induction k generalizing j with
  | zero => exact ⟨j, hj, Reaches.refl j⟩
  | succ k ih =>
    rcases (insertAll_mem _ _ j).mp hj with h | h
    · exact ih j h
    · obtain ⟨e, he, hd, rfl⟩ := (mem_up es _ j).mp h
      obtain ⟨s, hs, hr⟩ := ih e.dependent hd
      exact ⟨s, hs, Reaches.step e he hr⟩

theorem iter_within (es : List Dep) (start k j : Nat) (hj : j ∈ iter es [start] k) :
    j ∈ start :: es.map (·.prerequisite) := by
  induction k generalizing j with
  | zero =>
    have hjs : j = start := by simpa [iter] using hj
    exact hjs ▸ List.mem_cons_self
  | succ k ih =>
    rcases (insertAll_mem _ _ j).mp hj with h | h
    · exact ih j h
    · obtain ⟨e, he, _, rfl⟩ := (mem_up es _ j).mp h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem iter_nodup (es : List Dep) (start k : Nat) : (iter es [start] k).Nodup := by
  induction k with
  | zero => simp [iter]
  | succ k ih => exact insertAll_nodup _ _ ih

theorem nodup_length_le (l u : List Nat) (hl : l.Nodup) (hs : ∀ x ∈ l, x ∈ u) :
    l.length ≤ u.length := by
  induction l generalizing u with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ u := hs a (by simp)
    have hat : a ∉ t := (List.nodup_cons.mp hl).1
    have ht : ∀ x ∈ t, x ∈ u.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hat (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hs x (List.mem_cons_of_mem _ hx))
    have := ih (u.erase a) (List.nodup_cons.mp hl).2 ht
    rw [List.length_erase_of_mem ha] at this
    have hpos : 0 < u.length := List.length_pos_of_mem ha
    simp
    omega

/-- No step leaves `S`. -/
def Closed (es : List Dep) (S : List Nat) : Prop :=
  ∀ j ∈ up es S, j ∈ S

theorem iter_closed_or_long (es : List Dep) (start k : Nat) :
    Closed es (iter es [start] k) ∨ k + 1 ≤ (iter es [start] k).length := by
  induction k with
  | zero => exact Or.inr (by simp [iter])
  | succ k ih =>
    by_cases hc : Closed es (iter es [start] k)
    · left
      have hsame : iter es [start] (k + 1) = iter es [start] k :=
        insertAll_all_mem _ _ hc
      rw [hsame]
      exact hc
    · right
      have hlong : k + 1 ≤ (iter es [start] k).length := by
        rcases ih with h | h
        · exact absurd h hc
        · exact h
      have hex : ∃ j ∈ up es (iter es [start] k), j ∉ iter es [start] k := by
        cases Classical.em (∃ j ∈ up es (iter es [start] k), j ∉ iter es [start] k) with
        | inl h => exact h
        | inr h =>
          exact absurd (fun j hj => Classical.byContradiction fun hn => h ⟨j, hj, hn⟩) hc
      obtain ⟨j, hj, hn⟩ := hex
      have := insertAll_grows _ _ j hj hn
      show k + 1 + 1 ≤ (insertAll (iter es [start] k) (up es (iter es [start] k))).length
      omega

theorem iter_closed (es : List Dep) (start : Nat) : Closed es (iter es [start] (es.length + 1)) := by
  rcases iter_closed_or_long es start (es.length + 1) with h | h
  · exact h
  · have hle := nodup_length_le _ _ (iter_nodup es start (es.length + 1))
      (iter_within es start (es.length + 1))
    simp at hle
    omega

theorem closed_complete (es : List Dep) (S : List Nat) (start node : Nat) (hc : Closed es S)
    (hs : start ∈ S) (h : Reaches es node start) : node ∈ S := by
  induction h with
  | refl => exact hs
  | step e he _ ih => exact hc _ ((mem_up es S _).mpr ⟨e, he, ih hs, rfl⟩)

/-- The computed test is exactly reachability. -/
theorem reachB_iff (es : List Dep) (start node : Nat) :
    reachB es start node = true ↔ Reaches es node start := by
  unfold reachB
  rw [List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨s, hs, hr⟩ := iter_sound es [start] _ node h
    rw [List.mem_singleton] at hs
    exact hs ▸ hr
  · intro h
    exact closed_complete es _ start node (iter_closed es start)
      (iter_mono es [start] _ start (by simp)) h

/-! ## Edge rows -/

/-- One `DEPENDS_ON` row. Closing writes the event into it; the row remains. -/
structure EdgeRow where
  dep : Dep
  opened : Nat
  closedBy : Option Nat
  deriving DecidableEq, Repr

/-- The unclosed edges, waiting ones included. `Dep.live` says whether each is in effect. -/
def unclosed (rows : List EdgeRow) : List Dep :=
  (rows.filter (·.closedBy.isNone)).map (·.dep)

def closeRow (n d q : Nat) (rows : List EdgeRow) : List EdgeRow :=
  rows.map fun r =>
    if r.closedBy.isNone && r.dep.dependent == d && r.dep.prerequisite == q then
      { r with closedBy := some n }
    else r

def hasEdge (es : List Dep) (d q : Nat) : Bool :=
  es.any fun e => e.dependent == d && e.prerequisite == q

theorem Reaches.sub {es es' : List Dep} {node start : Nat} (h : Reaches es node start)
    (hs : ∀ x ∈ es, x ∈ es') : Reaches es' node start := by
  induction h with
  | refl => exact Reaches.refl _
  | step e he _ ih => exact Reaches.step e (hs e he) ih

theorem acyclic_sub (es es' : List Dep) (hA : Acyclic es) (hs : ∀ x ∈ es', x ∈ es) :
    Acyclic es' :=
  fun e he hc => hA e (hs e he) (Reaches.sub hc hs)

theorem unclosed_append (rows : List EdgeRow) (d : Dep) (n : Nat) :
    unclosed (rows ++ [⟨d, n, none⟩]) = unclosed rows ++ [d] := by
  simp [unclosed, List.filter_append]

theorem unclosed_closeRow (n d q : Nat) (rows : List EdgeRow) :
    ∀ x ∈ unclosed (closeRow n d q rows), x ∈ unclosed rows := by
  intro x hx
  simp only [unclosed, closeRow, List.mem_map, List.mem_filter] at hx ⊢
  obtain ⟨r', ⟨⟨r, hr, rfl⟩, hopen⟩, rfl⟩ := hx
  cases hcond : (r.closedBy.isNone && r.dep.dependent == d && r.dep.prerequisite == q)
  · rw [hcond, if_bool_false] at hopen
    rw [if_bool_false]
    exact ⟨r, ⟨hr, hopen⟩, rfl⟩
  · rw [hcond, if_bool_true] at hopen
    simp at hopen

/-- A closed row never changes again. -/
theorem closeRow_keeps_closed (n d q : Nat) (rows : List EdgeRow) (i : Nat) (r : EdgeRow)
    (h : rows[i]? = some r) (hc : r.closedBy.isSome = true) :
    (closeRow n d q rows)[i]? = some r := by
  simp [closeRow, h]
  intro h0
  simp [h0] at hc

/-! ## Operations that can change the graph -/

inductive Action where
  | fact (s : Step)
  | link (dependent prerequisite : Nat) (live : Bool)
  | unlink (dependent prerequisite : Nat)

/-- The facts named by fact operations. -/
def namedFacts : List Action → List Nat
  | [] => []
  | Action.fact s :: as => s.op.fact :: namedFacts as
  | _ :: as => namedFacts as

/-- The change set while the operations run. `marks` is the recompute set. -/
structure Pending where
  work : Work
  links : List EdgeRow
  edits : List Write
  marks : List Nat
  restated : List Nat

/-- A revise (`text` present) asks for a recompute when the fact has a rule or the step writes
one. A set, retract or verify asks only when the step itself writes the rule. -/
def asksRecompute (before : Memory) (s : Step) : Bool :=
  if s.op.text.isSome then
    s.writesRule || s.record.hasRule || (before s.op.fact).hasRule
  else
    s.writesRule

def act (n : Nat) (M0 : Memory) (p : Pending) : Action → Option Pending
  | Action.fact s =>
    if passes (p.work.touched.contains s.op.fact) (p.work.rows s.op.fact) s.op then
      some { p with
        work := applyOp n p.work s.op
        edits := p.edits ++ [⟨s.op.fact, s.record, s.hard⟩]
        marks := if asksRecompute (foldWrites M0 p.edits) s then p.marks ++ [s.op.fact] else p.marks
        restated := if s.restates then p.restated ++ [s.op.fact] else p.restated }
    else none
  | Action.link d q live =>
    if d = q ∨ (foldWrites M0 p.edits d).mark ≠ Mark.clear ∨
        (foldWrites M0 p.edits q).mark ≠ Mark.clear ∨ reachB (unclosed p.links) q d = true then
      none
    else if hasEdge (unclosed p.links) d q then some p
    else some { p with links := p.links ++ [⟨⟨d, q, live⟩, n, none⟩], marks := p.marks ++ [d] }
  | Action.unlink d q =>
    if hasEdge (unclosed p.links) d q then
      some { p with links := closeRow n d q p.links, marks := p.marks ++ [d] }
    else none


theorem act_fact_some (n : Nat) (M0 : Memory) (p p' : Pending) (s : Step)
    (h : act n M0 p (Action.fact s) = some p') :
    passes (p.work.touched.contains s.op.fact) (p.work.rows s.op.fact) s.op = true ∧
      p' = { p with
        work := applyOp n p.work s.op
        edits := p.edits ++ [⟨s.op.fact, s.record, s.hard⟩]
        marks := if asksRecompute (foldWrites M0 p.edits) s then p.marks ++ [s.op.fact] else p.marks
        restated := if s.restates then p.restated ++ [s.op.fact] else p.restated } := by
  simp only [act] at h
  by_cases hp : passes (p.work.touched.contains s.op.fact) (p.work.rows s.op.fact) s.op = true
  · rw [ite_eq_left hp] at h
    exact ⟨hp, (Option.some.inj h).symm⟩
  · rw [ite_eq_right hp] at h
    cases h

theorem act_link_some (n : Nat) (M0 : Memory) (p p' : Pending) (d q : Nat) (live : Bool)
    (h : act n M0 p (Action.link d q live) = some p') :
    ¬ (d = q ∨ (foldWrites M0 p.edits d).mark ≠ Mark.clear ∨
        (foldWrites M0 p.edits q).mark ≠ Mark.clear ∨ reachB (unclosed p.links) q d = true) ∧
      (p' = p ∨ p' = { p with links := p.links ++ [⟨⟨d, q, live⟩, n, none⟩], marks := p.marks ++ [d] }) := by
  simp only [act] at h
  by_cases hc : d = q ∨ (foldWrites M0 p.edits d).mark ≠ Mark.clear ∨
      (foldWrites M0 p.edits q).mark ≠ Mark.clear ∨ reachB (unclosed p.links) q d = true
  · rw [ite_eq_left hc] at h
    cases h
  · rw [ite_eq_right hc] at h
    refine ⟨hc, ?_⟩
    by_cases he : hasEdge (unclosed p.links) d q = true
    · rw [ite_eq_left he] at h
      exact Or.inl (Option.some.inj h).symm
    · rw [ite_eq_right he] at h
      exact Or.inr (Option.some.inj h).symm

theorem act_unlink_some (n : Nat) (M0 : Memory) (p p' : Pending) (d q : Nat)
    (h : act n M0 p (Action.unlink d q) = some p') :
    p' = { p with links := closeRow n d q p.links, marks := p.marks ++ [d] } := by
  simp only [act] at h
  by_cases he : hasEdge (unclosed p.links) d q = true
  · rw [ite_eq_left he] at h
    exact (Option.some.inj h).symm
  · rw [ite_eq_right he] at h
    cases h

def actAll (n : Nat) (M0 : Memory) : Pending → List Action → Option Pending
  | p, [] => some p
  | p, a :: as =>
    match act n M0 p a with
    | none => none
    | some p' => actAll n M0 p' as

/-- `conclude` for a rule. A handwritten fact is flagged when it was recorded, this task did not
revise or verify it, and either a dependency of it was rebased by the clock or an input is
unsound. `rebased` is empty for an ordinary task. -/
def recomputeOne (deps : List Dep) (restated rebased : List Nat) (M : Memory) (s : Nat) :
    List Write :=
  if (M s).hasRule then
    match react true (M s) (marked restated s) (ruleAnswer (M s) (inputList deps M s)) with
    | none => []
    | some (r', h) => [⟨s, r', h⟩]
  else if (M s).mark == Mark.clear && (M s).truth == Truth.recorded && !marked restated s &&
      (marked rebased s || (inputList deps M s).any Input.unsound) then
    [⟨s, { M s with truth := Truth.needsVerification }, true⟩]
  else []

/-- Each recompute sees the writes of the ones before it. -/
def recomputeAll (deps : List Dep) (restated rebased : List Nat) : Memory → List Nat → List Write
  | _, [] => []
  | M, s :: ss =>
    recomputeOne deps restated rebased M s ++
      recomputeAll deps restated rebased (foldWrites M (recomputeOne deps restated rebased M s)) ss

structure Graph where
  mem : Memory
  rows : Nat → Row
  revs : List Rev
  log : List Entry
  links : List EdgeRow

def startPending (G : Graph) : Pending := ⟨⟨G.revs, G.rows, [], []⟩, G.links, [], [], []⟩

/-- The operations' writes, then the recomputes, on the edges the operations left.
`Pending.marks` holds the link, unlink and rule-edit requests. -/
def allWrites (G : Graph) (p : Pending) : List Write :=
  p.edits ++ recomputeAll (unclosed p.links) p.restated [] (foldWrites G.mem p.edits) p.marks

def commitFull (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool) : Graph :=
  match actAll (G.log.length + 1) G.mem (startPending G) acts with
  | none => G
  | some p =>
    if limited && overSize (unclosed p.links) ((allWrites G p).map (·.id)) then G
    else
      { mem := (commit fuel (unclosed p.links) p.restated G.mem (allWrites G p)).1
        rows := bump p.work.rows (G.log.length + 1)
          (commit fuel (unclosed p.links) p.restated G.mem (allWrites G p)).2
        revs := p.work.revs
        log := G.log ++ [⟨G.log.length + 1, G.log.length, p.work.deltas,
          (commit fuel (unclosed p.links) p.restated G.mem (allWrites G p)).2⟩]
        links := p.links }

def graphHistory (fuel : Nat) (G : Graph) : List (List Action × Bool) → Graph
  | [] => G
  | (acts, limited) :: ts => graphHistory fuel (commitFull fuel G acts limited) ts

/-! ## The outcomes -/

theorem commitFull_cases (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool) :
    commitFull fuel G acts limited = G ∨
      ∃ p : Pending, actAll (G.log.length + 1) G.mem (startPending G) acts = some p ∧
        (limited && overSize (unclosed p.links) ((allWrites G p).map (·.id))) = false ∧
        commitFull fuel G acts limited =
          { mem := (commit fuel (unclosed p.links) p.restated G.mem (allWrites G p)).1
            rows := bump p.work.rows (G.log.length + 1)
              (commit fuel (unclosed p.links) p.restated G.mem (allWrites G p)).2
            revs := p.work.revs
            log := G.log ++ [⟨G.log.length + 1, G.log.length, p.work.deltas,
              (commit fuel (unclosed p.links) p.restated G.mem (allWrites G p)).2⟩]
            links := p.links } := by
  cases hrun : actAll (G.log.length + 1) G.mem (startPending G) acts with
  | none =>
    left
    unfold commitFull
    rw [hrun]
  | some p =>
    cases hgate : (limited && overSize (unclosed p.links) ((allWrites G p).map (·.id)))
    · refine Or.inr ⟨p, rfl, hgate, ?_⟩
      unfold commitFull
      rw [hrun]
      dsimp only
      rw [hgate, if_bool_false]
    · left
      unfold commitFull
      rw [hrun]
      dsimp only
      rw [hgate, if_bool_true]

theorem commitFull_refused (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool)
    (h : actAll (G.log.length + 1) G.mem (startPending G) acts = none) :
    commitFull fuel G acts limited = G := by
  unfold commitFull
  rw [h]

/-- The size gate measures the live cone on the edges the operations left. -/
theorem commitFull_oversized (fuel : Nat) (G : Graph) (acts : List Action) (p : Pending)
    (hrun : actAll (G.log.length + 1) G.mem (startPending G) acts = some p)
    (hs : overSize (unclosed p.links) ((allWrites G p).map (·.id)) = true) :
    commitFull fuel G acts true = G := by
  unfold commitFull
  rw [hrun]
  dsimp only
  rw [hs, Bool.and_self, if_bool_true]

theorem actAll_split (n : Nat) (M0 : Memory) (p p' : Pending) (pre post : List Action) (a : Action)
    (h : actAll n M0 p (pre ++ a :: post) = some p') :
    ∃ pm pa, actAll n M0 p pre = some pm ∧ act n M0 pm a = some pa := by
  induction pre generalizing p with
  | nil =>
    rw [List.nil_append, actAll] at h
    cases ha : act n M0 p a with
    | none => rw [ha] at h; cases h
    | some pa => exact ⟨p, pa, rfl, ha⟩
  | cons b bs ih =>
    rw [List.cons_append, actAll] at h
    cases hb : act n M0 p b with
    | none => rw [hb] at h; cases h
    | some pb =>
      rw [hb] at h
      obtain ⟨pm, pa, h1, h2⟩ := ih pb h
      refine ⟨pm, pa, ?_, h2⟩
      rw [actAll, hb]
      exact h1

/-- A `link` that would close a cycle refuses the whole task. -/
theorem act_link_cycle (n : Nat) (M0 : Memory) (p : Pending) (d q : Nat) (live : Bool)
    (hc : Reaches (unclosed p.links) d q) : act n M0 p (Action.link d q live) = none := by
  have hr : reachB (unclosed p.links) q d = true := (reachB_iff _ _ _).mpr hc
  simp [act, hr]

theorem commitFull_cycle_refused (fuel : Nat) (G : Graph) (pre post : List Action) (d q : Nat)
    (live limited : Bool) (pm : Pending)
    (hpre : actAll (G.log.length + 1) G.mem (startPending G) pre = some pm)
    (hc : Reaches (unclosed pm.links) d q) :
    commitFull fuel G (pre ++ Action.link d q live :: post) limited = G := by
  apply commitFull_refused
  cases hrun : actAll (G.log.length + 1) G.mem (startPending G) (pre ++ Action.link d q live :: post) with
  | none => rfl
  | some p' =>
    obtain ⟨pm', pa, h1, h2⟩ := actAll_split _ _ _ _ _ _ _ hrun
    rw [hpre] at h1
    cases h1
    rw [act_link_cycle _ _ _ d q live hc] at h2
    cases h2

/-! ## The graph stays acyclic -/

theorem act_acyclic (n : Nat) (M0 : Memory) (p p' : Pending) (a : Action)
    (hA : Acyclic (unclosed p.links)) (h : act n M0 p a = some p') : Acyclic (unclosed p'.links) := by
  cases a with
  | fact s =>
    obtain ⟨_, rfl⟩ := act_fact_some n M0 p p' s h
    exact hA
  | link d q live =>
    obtain ⟨hno, hp'⟩ := act_link_some n M0 p p' d q live h
    rcases hp' with rfl | rfl
    · exact hA
    · have hnr : reachB (unclosed p.links) q d = false := by
        cases hb : reachB (unclosed p.links) q d
        · rfl
        · exact absurd (Or.inr (Or.inr (Or.inr hb))) hno
      have hncyc : ¬ cycles (unclosed p.links) ⟨d, q, live⟩ := fun hc => by
        have := (reachB_iff _ _ _).mpr hc
        rw [hnr] at this
        cases this
      show Acyclic (unclosed (p.links ++ [⟨⟨d, q, live⟩, n, none⟩]))
      rw [unclosed_append]
      apply acyclic_sub _ _ (add_keeps_acyclic _ _ hA hncyc)
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_cons_of_mem _ hx
      · rw [List.mem_singleton] at hx
        exact hx ▸ List.mem_cons_self
  | unlink d q =>
    obtain rfl := act_unlink_some n M0 p p' d q h
    exact acyclic_sub _ _ hA (unclosed_closeRow n d q p.links)

theorem actAll_acyclic (n : Nat) (M0 : Memory) (p p' : Pending) (acts : List Action)
    (hA : Acyclic (unclosed p.links)) (h : actAll n M0 p acts = some p') :
    Acyclic (unclosed p'.links) := by
  induction acts generalizing p with
  | nil =>
    cases h
    exact hA
  | cons a as ih =>
    rw [actAll] at h
    cases ha : act n M0 p a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h
      exact ih pa (act_acyclic n M0 p pa a hA ha) h

/-- Every graph a commit leaves is acyclic, when the one before was. -/
theorem commitFull_acyclic (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool)
    (hA : Acyclic (unclosed G.links)) : Acyclic (unclosed (commitFull fuel G acts limited).links) := by
  rcases commitFull_cases fuel G acts limited with heq | ⟨p, hrun, _, heq⟩
  · rw [heq]
    exact hA
  · rw [heq]
    exact actAll_acyclic _ _ _ _ _ hA hrun

theorem graphHistory_acyclic (fuel : Nat) (G : Graph) (ts : List (List Action × Bool))
    (hA : Acyclic (unclosed G.links)) : Acyclic (unclosed (graphHistory fuel G ts).links) := by
  induction ts generalizing G with
  | nil => exact hA
  | cons t ts ih => exact ih _ (commitFull_acyclic fuel G t.1 t.2 hA)

/-! ## Edge rows only grow, and a closed row stays as it is -/

theorem act_links_keep (n : Nat) (M0 : Memory) (p p' : Pending) (a : Action)
    (h : act n M0 p a = some p') (i : Nat) (r : EdgeRow) (hr : p.links[i]? = some r)
    (hc : r.closedBy.isSome = true) : p'.links[i]? = some r := by
  cases a with
  | fact s =>
    obtain ⟨_, rfl⟩ := act_fact_some n M0 p p' s h
    exact hr
  | link d q live =>
    obtain ⟨_, hp'⟩ := act_link_some n M0 p p' d q live h
    rcases hp' with rfl | rfl
    · exact hr
    · exact prefix_get (List.prefix_append _ _) hr
  | unlink d q =>
    obtain rfl := act_unlink_some n M0 p p' d q h
    exact closeRow_keeps_closed n d q p.links i r hr hc

theorem actAll_links_keep (n : Nat) (M0 : Memory) (p p' : Pending) (acts : List Action)
    (h : actAll n M0 p acts = some p') (i : Nat) (r : EdgeRow) (hr : p.links[i]? = some r)
    (hc : r.closedBy.isSome = true) : p'.links[i]? = some r := by
  induction acts generalizing p with
  | nil =>
    cases h
    exact hr
  | cons a as ih =>
    rw [actAll] at h
    cases ha : act n M0 p a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h
      exact ih pa h (act_links_keep n M0 p pa a ha i r hr hc)

theorem commitFull_links_keep (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool)
    (i : Nat) (r : EdgeRow) (hr : G.links[i]? = some r) (hc : r.closedBy.isSome = true) :
    (commitFull fuel G acts limited).links[i]? = some r := by
  rcases commitFull_cases fuel G acts limited with heq | ⟨p, hrun, _, heq⟩
  · rw [heq]
    exact hr
  · rw [heq]
    exact actAll_links_keep _ _ _ _ _ hrun i r hr hc

/-! ## Replay, append-only history, revision chains -/

theorem commitFull_replay (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool)
    (M0 : Memory) (h : G.mem = replay M0 G.log) :
    (commitFull fuel G acts limited).mem = replay M0 (commitFull fuel G acts limited).log := by
  rcases commitFull_cases fuel G acts limited with heq | ⟨p, _, _, heq⟩
  · rw [heq]
    exact h
  · rw [heq]
    show _ = replay M0 (G.log ++ _)
    rw [replay_append, ← h]
    exact commit_replay _ _ _ _ _

/-- Proposition Replay, with links inside the commit. -/
theorem graphHistory_replay (fuel : Nat) (G : Graph) (ts : List (List Action × Bool))
    (h : G.log = []) :
    (graphHistory fuel G ts).mem = replay G.mem (graphHistory fuel G ts).log := by
  have hinv : ∀ (V : Graph) (us : List (List Action × Bool)), V.mem = replay G.mem V.log →
      (graphHistory fuel V us).mem = replay G.mem (graphHistory fuel V us).log := by
    intro V us hV
    induction us generalizing V with
    | nil => exact hV
    | cons u us ih => exact ih _ (commitFull_replay fuel V u.1 u.2 G.mem hV)
  exact hinv G ts (by rw [h]; rfl)

theorem act_work (n : Nat) (M0 : Memory) (p p' : Pending) (a : Action) (h : act n M0 p a = some p') :
    p'.work = p.work ∨ ∃ s : Step, a = Action.fact s ∧
      passes (p.work.touched.contains s.op.fact) (p.work.rows s.op.fact) s.op = true ∧
      p'.work = applyOp n p.work s.op := by
  cases a with
  | fact s =>
    obtain ⟨hp, rfl⟩ := act_fact_some n M0 p p' s h
    exact Or.inr ⟨s, rfl, hp, rfl⟩
  | link d q live =>
    obtain ⟨_, hp'⟩ := act_link_some n M0 p p' d q live h
    rcases hp' with rfl | rfl <;> exact Or.inl rfl
  | unlink d q =>
    obtain rfl := act_unlink_some n M0 p p' d q h
    exact Or.inl rfl

theorem actAll_revs (n : Nat) (M0 : Memory) (p p' : Pending) (acts : List Action)
    (h : actAll n M0 p acts = some p') : p.work.revs <+: p'.work.revs := by
  induction acts generalizing p with
  | nil =>
    cases h
    exact List.prefix_refl _
  | cons a as ih =>
    rw [actAll] at h
    cases ha : act n M0 p a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h
      refine List.IsPrefix.trans ?_ (ih pa h)
      rcases act_work n M0 p pa a ha with hw | ⟨s, _, _, hw⟩
      · rw [hw]
        exact List.prefix_refl _
      · rw [hw]
        exact applyOp_revs n p.work s.op

theorem actAll_chains (n : Nat) (M0 : Memory) (p p' : Pending) (acts : List Action)
    (hc : Chains p.work.revs p.work.rows) (h : actAll n M0 p acts = some p') :
    Chains p'.work.revs p'.work.rows := by
  induction acts generalizing p with
  | nil =>
    cases h
    exact hc
  | cons a as ih =>
    rw [actAll] at h
    cases ha : act n M0 p a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h
      apply ih pa _ h
      rcases act_work n M0 p pa a ha with hw | ⟨s, _, _, hw⟩
      · rw [hw]
        exact hc
      · rw [hw]
        exact chains_applyOp n p.work s.op hc

theorem commitFull_grows (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool) :
    G.revs <+: (commitFull fuel G acts limited).revs ∧ G.log <+: (commitFull fuel G acts limited).log := by
  rcases commitFull_cases fuel G acts limited with heq | ⟨p, hrun, _, heq⟩
  · rw [heq]
    exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · rw [heq]
    exact ⟨actAll_revs _ _ _ _ _ hrun, List.prefix_append _ _⟩

theorem graphHistory_keeps_events (fuel : Nat) (G : Graph) (ts : List (List Action × Bool))
    (i : Nat) (e : Entry) (h : G.log[i]? = some e) : (graphHistory fuel G ts).log[i]? = some e := by
  induction ts generalizing G with
  | nil => exact h
  | cons t ts ih => exact ih _ (prefix_get (commitFull_grows fuel G t.1 t.2).2 h)

theorem commitFull_chains (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool)
    (hc : Chains G.revs G.rows) :
    Chains (commitFull fuel G acts limited).revs (commitFull fuel G acts limited).rows := by
  rcases commitFull_cases fuel G acts limited with heq | ⟨p, hrun, _, heq⟩
  · rw [heq]
    exact hc
  · rw [heq]
    exact chains_same_rev _ _ _ (actAll_chains _ _ _ _ _ hc hrun) (bump_rev _ _ _)

/-! ## No lost update -/

theorem actAll_untouched (n : Nat) (M0 : Memory) (p p' : Pending) (acts : List Action)
    (h : actAll n M0 p acts = some p') (j : Nat) (hj : j ∉ namedFacts acts) :
    p'.work.rows j = p.work.rows j ∧
      p'.work.touched.contains j = p.work.touched.contains j := by
  induction acts generalizing p with
  | nil =>
    cases h
    exact ⟨rfl, rfl⟩
  | cons a as ih =>
    rw [actAll] at h
    cases ha : act n M0 p a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h
      have hrest : j ∉ namedFacts as := by
        cases a <;> simp [namedFacts] at hj ⊢ <;> first | exact hj | exact hj.2
      obtain ⟨hr, ht⟩ := ih pa h hrest
      rcases act_work n M0 p pa a ha with hw | ⟨s, rfl, _, hw⟩
      · rw [hw] at hr ht
        exact ⟨hr, ht⟩
      · have hjs : j ≠ s.op.fact := by
          intro heq
          simp [namedFacts, heq] at hj
        rw [hw, applyOp_rows_other n p.work s.op j hjs] at hr
        rw [hw, applyOp_touched] at ht
        refine ⟨hr, ?_⟩
        rw [ht]
        simp [hjs]

/-- Proposition No lost update, with links inside the commit. -/
theorem commitFull_no_lost_update (fuel : Nat) (G : Graph) (pre post : List Action) (s : Step)
    (limited : Bool) (v : Nat) (hfresh : s.op.fact ∉ namedFacts pre)
    (hv : s.op.expectedVersion = some v)
    (hgrew : (commitFull fuel G (pre ++ Action.fact s :: post) limited).log.length = G.log.length + 1) :
    (G.rows s.op.fact).version = v := by
  rcases commitFull_cases fuel G (pre ++ Action.fact s :: post) limited with heq | ⟨p, hrun, _, _⟩
  · rw [heq] at hgrew
    omega
  · obtain ⟨pm, pa, hpre, hact⟩ := actAll_split _ _ _ _ _ _ _ hrun
    obtain ⟨hrow, htouch⟩ := actAll_untouched _ _ _ _ _ hpre s.op.fact hfresh
    obtain ⟨hpass, _⟩ := act_fact_some _ _ _ _ _ hact
    rw [htouch, hrow] at hpass
    simp [startPending, passes, hv] at hpass
    exact hpass.symm

/-! ## Locality -/

/-- A fact outside the live cone, on the edges the operations left, of every fact the operations
and recomputes wrote keeps its record. -/
theorem commitFull_local (fuel : Nat) (G : Graph) (acts : List Action) (limited : Bool) (p : Pending)
    (hrun : actAll (G.log.length + 1) G.mem (startPending G) acts = some p) (j : Nat)
    (h : ∀ w ∈ allWrites G p, ¬ Downstream (unclosed p.links) j w.id) :
    (commitFull fuel G acts limited).mem j = G.mem j := by
  rcases commitFull_cases fuel G acts limited with heq | ⟨p', hrun', _, heq⟩
  · rw [heq]
  · rw [hrun] at hrun'
    cases hrun'
    rw [heq]
    exact commit_local _ _ _ _ _ j h

/-! ## Examples -/

/-- Facts as in `exampleMemory`: 0 open, 1 a rule (all closed) over 0, 2 written by hand over 1.
Only the edge from 2 to 1 is open. -/
def exampleGraph : Graph :=
  ⟨exampleMemory, fun f => if f = 0 then ⟨3, some 0⟩ else ⟨1, none⟩, [⟨0, 0, 10, none⟩],
    [⟨1, 0, [], []⟩], [⟨⟨2, 1, true⟩, 1, none⟩]⟩

def closeZero : Action :=
  Action.fact ⟨⟨0, none, some 3, none⟩, { exampleMemory 0 with phase := Phase.done }, true, false, false⟩

-- Close fact 0 and link 1 to it in one task. The recompute sees the new edge and the closed
-- input: the rule turns true, and that hard result flags fact 2.
#guard (commitFull 8 exampleGraph [closeZero, Action.link 1 0 true] true).log.length == 2
#guard ((commitFull 8 exampleGraph [closeZero, Action.link 1 0 true] true).mem 1).cached ==
  Answer.true
#guard ((commitFull 8 exampleGraph [closeZero, Action.link 1 0 true] true).mem 2).truth ==
  Truth.needsVerification
-- Fact 1 depending on fact 2 would close a cycle: the task is refused, the log untouched.
#guard (commitFull 8 exampleGraph [closeZero, Action.link 1 2 true] true).log.length == 1
#guard ((commitFull 8 exampleGraph [closeZero, Action.link 1 2 true] true).mem 0).phase == Phase.open
-- Unlinking an edge that is not there refuses the task. Unlinking 2 from 1 closes the row.
#guard (commitFull 8 exampleGraph [Action.unlink 1 0] true).log.length == 1
#guard (commitFull 8 exampleGraph [Action.unlink 2 1] true).links == [⟨⟨2, 1, true⟩, 1, some 2⟩]
-- Fact 2 depends on 1 through a waiting edge, and 1 on 0: from 2 the walk reaches 0, not back.
#guard reachB [⟨2, 1, false⟩, ⟨1, 0, true⟩] 2 0 && !reachB [⟨2, 1, false⟩, ⟨1, 0, true⟩] 0 2

end Cairn
