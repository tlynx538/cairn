import CairnFormal.Bounds

/-! # Append-only history and the version check

`Definition Revisions`, `Definition Version check`, `Proposition Append-only history` and
`Proposition No lost update` of `docs/memory-model.tex`, as `commit` and `Tx.check_version` in
`server/cairn/graph.py` run them.

A store holds the revisions, the log of events, and for each fact its row: the event that last
changed it (`ν`, the version) and its current revision (`r`, the head). A task is a list of
operations on facts. An operation with a text appends a revision whose predecessor is the head;
an operation without one changes only the row.

Each operation first checks the version it names. A fact that an earlier operation of the same
event already changed skips the check. If any check fails, the task is refused and the store is
left exactly as it was. Otherwise the revisions grow, and one event, holding the deltas, is
appended to the log. Nothing earlier is rewritten. -/

namespace Cairn

/-- One immutable text. `pred` is the revision it follows, `none` for the first one. -/
structure Rev where
  id : Nat
  fact : Nat
  text : Nat
  pred : Option Nat
  deriving DecidableEq, Repr

/-- The part of a fact's record the version check reads. -/
structure Row where
  version : Nat
  rev : Option Nat
  deriving DecidableEq, Repr

/-- The old and new values of the fields one operation changed. -/
structure Delta where
  fact : Nat
  old : Row
  new : Row
  deriving DecidableEq, Repr

structure Event where
  id : Nat
  prev : Nat
  deltas : List Delta
  deriving DecidableEq, Repr

/-- A fact operation. `text = some t` is a new text, as `revise` writes. `none` changes the row
only, as `set`, `retract` and `verify` do. -/
structure Op where
  fact : Nat
  text : Option Nat
  expectedVersion : Option Nat
  expectedHead : Option Nat
  deriving DecidableEq, Repr

structure Store where
  revs : List Rev
  events : List Event
  rows : Nat → Row

/-- The change set while the event is being built. `touched` holds the facts an operation of
this event has already changed. -/
structure Work where
  revs : List Rev
  rows : Nat → Row
  deltas : List Delta
  touched : List Nat

def setRow (rows : Nat → Row) (f : Nat) (r : Row) : Nat → Row :=
  fun g => if g = f then r else rows g

/-- `check_version`. `record` callers send only `expected_head`, and that compares the revision.
Anything else compares the event. Naming no version at all fails for an untouched fact. -/
def passes (touched : Bool) (r : Row) (o : Op) : Bool :=
  touched ||
    match o.expectedVersion, o.expectedHead with
    | none, some h => r.rev == some h
    | v, _ => v == some r.version

def applyOp (n : Nat) (w : Work) (o : Op) : Work :=
  match o.text with
  | none =>
    let new : Row := { w.rows o.fact with version := n }
    ⟨w.revs, setRow w.rows o.fact new, w.deltas ++ [⟨o.fact, w.rows o.fact, new⟩], o.fact :: w.touched⟩
  | some t =>
    let new : Row := ⟨n, some w.revs.length⟩
    ⟨w.revs ++ [⟨w.revs.length, o.fact, t, (w.rows o.fact).rev⟩], setRow w.rows o.fact new,
      w.deltas ++ [⟨o.fact, w.rows o.fact, new⟩], o.fact :: w.touched⟩

/-- `none` refuses the whole task. -/
def runOps (n : Nat) (w : Work) : List Op → Option Work
  | [] => some w
  | o :: os =>
    if passes (w.touched.contains o.fact) (w.rows o.fact) o then runOps n (applyOp n w o) os
    else none

def start (S : Store) : Work := ⟨S.revs, S.rows, [], []⟩

/-- The head of the log is `S.events.length`. An accepted task appends event `head + 1`. -/
def commitTask (S : Store) (ops : List Op) : Store :=
  match runOps (S.events.length + 1) (start S) ops with
  | none => S
  | some w => ⟨w.revs, S.events ++ [⟨S.events.length + 1, S.events.length, w.deltas⟩], w.rows⟩

/-- Several tasks, one after another. -/
def history (S : Store) (tasks : List (List Op)) : Store :=
  tasks.foldl commitTask S

def accepted (S : Store) (ops : List Op) : Prop :=
  (runOps (S.events.length + 1) (start S) ops).isSome = true

/-! ## Append-only history -/

theorem applyOp_revs (n : Nat) (w : Work) (o : Op) : w.revs <+: (applyOp n w o).revs := by
  unfold applyOp
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem runOps_revs (n : Nat) (w w' : Work) (ops : List Op) (h : runOps n w ops = some w') :
    w.revs <+: w'.revs := by
  induction ops generalizing w with
  | nil =>
    cases h
    exact List.prefix_refl _
  | cons o os ih =>
    rw [runOps] at h
    by_cases hp : passes (w.touched.contains o.fact) (w.rows o.fact) o = true
    · rw [ite_eq_left hp] at h
      exact (applyOp_revs n w o).trans (ih _ h)
    · rw [ite_eq_right hp] at h
      cases h

theorem commit_grows (S : Store) (ops : List Op) :
    S.revs <+: (commitTask S ops).revs ∧ S.events <+: (commitTask S ops).events := by
  unfold commitTask
  split
  · exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · rename_i w hw
    exact ⟨runOps_revs _ (start S) w ops hw, List.prefix_append _ _⟩

theorem history_grows (S : Store) (tasks : List (List Op)) :
    S.revs <+: (history S tasks).revs ∧ S.events <+: (history S tasks).events := by
  induction tasks generalizing S with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | cons ops rest ih =>
    obtain ⟨h1, h2⟩ := commit_grows S ops
    obtain ⟨h3, h4⟩ := ih (commitTask S ops)
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem prefix_get {α : Type} {l1 l2 : List α} (h : l1 <+: l2) {i : Nat} {x : α}
    (hx : l1[i]? = some x) : l2[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  have hi : i < l1.length := by
    cases Nat.lt_or_ge i l1.length with
    | inl hlt => exact hlt
    | inr hge =>
      rw [List.getElem?_eq_none hge] at hx
      cases hx
  rw [List.getElem?_append_left hi, hx]

/-- Proposition Append-only history: a revision present now is present later, at the same place
and unchanged. -/
theorem history_keeps_revs (S : Store) (tasks : List (List Op)) (i : Nat) (r : Rev)
    (h : S.revs[i]? = some r) : (history S tasks).revs[i]? = some r :=
  prefix_get (history_grows S tasks).1 h

/-- The same for events. -/
theorem history_keeps_events (S : Store) (tasks : List (List Op)) (i : Nat) (e : Event)
    (h : S.events[i]? = some e) : (history S tasks).events[i]? = some e :=
  prefix_get (history_grows S tasks).2 h

/-- The same for deltas: an earlier event still holds exactly its deltas. -/
theorem history_keeps_deltas (S : Store) (tasks : List (List Op)) (i : Nat) (e : Event)
    (h : S.events[i]? = some e) :
    ((history S tasks).events[i]?).map Event.deltas = some e.deltas := by
  rw [history_keeps_events S tasks i e h]
  rfl

/-- A new text is a successor of the previous head: one new revision at the end, pointing at the
old head, and the head moves to it. -/
theorem revise_appends (n : Nat) (w : Work) (o : Op) (t : Nat) (ht : o.text = some t) :
    (applyOp n w o).revs = w.revs ++ [⟨w.revs.length, o.fact, t, (w.rows o.fact).rev⟩] ∧
      ((applyOp n w o).rows o.fact).rev = some w.revs.length := by
  simp [applyOp, ht, setRow]

/-! ## Every revision has at most one successor -/

/-- What makes the revisions of each fact one chain whose last element is the head. -/
structure Chains (revs : List Rev) (rows : Nat → Row) : Prop where
  ids : ∀ r ∈ revs, r.id < revs.length
  preds : ∀ r ∈ revs, ∀ p, r.pred = some p → p < revs.length
  heads : ∀ f h, (rows f).rev = some h → h < revs.length ∧ ∀ r ∈ revs, r.pred ≠ some h
  distinct : ∀ f g h, (rows f).rev = some h → (rows g).rev = some h → f = g
  one : ∀ r1 ∈ revs, ∀ r2 ∈ revs, ∀ p, r1.pred = some p → r2.pred = some p → r1 = r2

/-- The new revision is not an edit of an old one: no old revision has its id. -/
theorem revise_fresh (revs : List Rev) (rows : Nat → Row) (hc : Chains revs rows) :
    ∀ r ∈ revs, r.id ≠ revs.length :=
  fun r hr heq => Nat.lt_irrefl _ (heq ▸ hc.ids r hr)

theorem chains_add (revs : List Rev) (rows : Nat → Row) (f t n : Nat) (hc : Chains revs rows) :
    Chains (revs ++ [⟨revs.length, f, t, (rows f).rev⟩])
      (setRow rows f ⟨n, some revs.length⟩) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · have := hc.ids r hr
      simp
      omega
    · rw [List.mem_singleton] at hr
      subst hr
      simp
  · intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · have := hc.preds r hr p hp
      simp
      omega
    · rw [List.mem_singleton] at hr
      subst hr
      have := (hc.heads f p hp).1
      simp
      omega
  · intro g h hg
    by_cases hgf : g = f
    · subst hgf
      simp only [setRow, ite_true, Option.some.injEq] at hg
      subst hg
      refine ⟨by simp, ?_⟩
      intro r hr hp
      rcases List.mem_append.mp hr with hr | hr
      · have := hc.preds r hr _ hp
        omega
      · rw [List.mem_singleton] at hr
        subst hr
        have := (hc.heads g _ hp).1
        omega
    · have hg' : (rows g).rev = some h := by simpa [setRow, hgf] using hg
      obtain ⟨hlt, hno⟩ := hc.heads g h hg'
      refine ⟨by simp; omega, ?_⟩
      intro r hr hp
      rcases List.mem_append.mp hr with hr | hr
      · exact hno r hr hp
      · rw [List.mem_singleton] at hr
        subst hr
        exact hgf (hc.distinct f g h hp hg').symm
  · intro f1 g1 h h1 h2
    by_cases hf1 : f1 = f <;> by_cases hg1 : g1 = f
    · exact hf1.trans hg1.symm
    · subst hf1
      simp only [setRow, ite_true, Option.some.injEq] at h1
      have h2' : (rows g1).rev = some h := by simpa [setRow, hg1] using h2
      have := (hc.heads g1 h h2').1
      omega
    · subst hg1
      simp only [setRow, ite_true, Option.some.injEq] at h2
      have h1' : (rows f1).rev = some h := by simpa [setRow, hf1] using h1
      have := (hc.heads f1 h h1').1
      omega
    · have h1' : (rows f1).rev = some h := by simpa [setRow, hf1] using h1
      have h2' : (rows g1).rev = some h := by simpa [setRow, hg1] using h2
      exact hc.distinct f1 g1 h h1' h2'
  · intro r1 hr1 r2 hr2 p hp1 hp2
    rcases List.mem_append.mp hr1 with hr1 | hr1 <;> rcases List.mem_append.mp hr2 with hr2 | hr2
    · exact hc.one r1 hr1 r2 hr2 p hp1 hp2
    · rw [List.mem_singleton] at hr2
      subst hr2
      exact absurd hp1 ((hc.heads f p hp2).2 r1 hr1)
    · rw [List.mem_singleton] at hr1
      subst hr1
      exact absurd hp2 ((hc.heads f p hp1).2 r2 hr2)
    · rw [List.mem_singleton] at hr1 hr2
      rw [hr1, hr2]

theorem chains_set (revs : List Rev) (rows : Nat → Row) (f n : Nat) (hc : Chains revs rows) :
    Chains revs (setRow rows f { rows f with version := n }) := by
  have hsame : ∀ g, (setRow rows f { rows f with version := n } g).rev = (rows g).rev := by
    intro g
    by_cases hg : g = f
    · subst hg
      simp [setRow]
    · simp [setRow, hg]
  exact ⟨hc.ids, hc.preds, fun g h hg => hc.heads g h ((hsame g).symm.trans hg),
    fun g1 g2 h h1 h2 => hc.distinct g1 g2 h ((hsame g1).symm.trans h1) ((hsame g2).symm.trans h2),
    hc.one⟩

theorem chains_applyOp (n : Nat) (w : Work) (o : Op) (hc : Chains w.revs w.rows) :
    Chains (applyOp n w o).revs (applyOp n w o).rows := by
  unfold applyOp
  split
  · exact chains_set w.revs w.rows o.fact n hc
  · exact chains_add w.revs w.rows o.fact _ n hc

theorem chains_runOps (n : Nat) (w w' : Work) (ops : List Op) (hc : Chains w.revs w.rows)
    (h : runOps n w ops = some w') : Chains w'.revs w'.rows := by
  induction ops generalizing w with
  | nil =>
    cases h
    exact hc
  | cons o os ih =>
    rw [runOps] at h
    by_cases hp : passes (w.touched.contains o.fact) (w.rows o.fact) o = true
    · rw [ite_eq_left hp] at h
      exact ih _ (chains_applyOp n w o hc) h
    · rw [ite_eq_right hp] at h
      cases h

/-- Definition Revisions, kept by every task: each revision has at most one successor, and the
head of each fact has none. -/
theorem history_chains (S : Store) (tasks : List (List Op)) (hc : Chains S.revs S.rows) :
    Chains (history S tasks).revs (history S tasks).rows := by
  induction tasks generalizing S with
  | nil => exact hc
  | cons ops rest ih =>
    apply ih
    unfold commitTask
    split
    · exact hc
    · rename_i w hw
      exact chains_runOps _ (start S) w ops hc hw

theorem chains_empty : Chains [] fun _ => ⟨0, none⟩ :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

/-! ## No lost update -/

theorem applyOp_rows_other (n : Nat) (w : Work) (o : Op) (j : Nat) (hj : j ≠ o.fact) :
    (applyOp n w o).rows j = w.rows j := by
  unfold applyOp
  split <;> simp [setRow, hj]

theorem applyOp_touched (n : Nat) (w : Work) (o : Op) :
    (applyOp n w o).touched = o.fact :: w.touched := by
  unfold applyOp
  split <;> rfl

theorem runOps_split (n : Nat) (w w' : Work) (pre post : List Op) (o : Op)
    (h : runOps n w (pre ++ o :: post) = some w') :
    ∃ wm, runOps n w pre = some wm ∧
      passes (wm.touched.contains o.fact) (wm.rows o.fact) o = true := by
  induction pre generalizing w with
  | nil =>
    rw [List.nil_append, runOps] at h
    refine ⟨w, rfl, ?_⟩
    by_cases hp : passes (w.touched.contains o.fact) (w.rows o.fact) o = true
    · exact hp
    · rw [ite_eq_right hp] at h
      cases h
  | cons q qs ih =>
    rw [List.cons_append, runOps] at h
    by_cases hp : passes (w.touched.contains q.fact) (w.rows q.fact) q = true
    · rw [ite_eq_left hp] at h
      obtain ⟨wm, hrun, hpass⟩ := ih _ h
      refine ⟨wm, ?_, hpass⟩
      rw [runOps, ite_eq_left hp]
      exact hrun
    · rw [ite_eq_right hp] at h
      cases h

/-- A fact no operation names keeps its row and stays untouched. -/
theorem runOps_untouched (n : Nat) (w w' : Work) (ops : List Op) (h : runOps n w ops = some w')
    (j : Nat) (hj : j ∉ ops.map Op.fact) :
    w'.rows j = w.rows j ∧ w'.touched.contains j = w.touched.contains j := by
  induction ops generalizing w with
  | nil =>
    cases h
    exact ⟨rfl, rfl⟩
  | cons q qs ih =>
    have hq : j ≠ q.fact := fun heq => hj (by simp [heq])
    have hqs : j ∉ qs.map Op.fact := fun hin => hj (by simp at hin ⊢; exact Or.inr hin)
    rw [runOps] at h
    by_cases hp : passes (w.touched.contains q.fact) (w.rows q.fact) q = true
    · rw [ite_eq_left hp] at h
      obtain ⟨hr, ht⟩ := ih _ h hqs
      refine ⟨hr.trans (applyOp_rows_other n w q j hq), ?_⟩
      rw [ht, applyOp_touched]
      simp [hq]
    · rw [ite_eq_right hp] at h
      cases h

theorem runOps_touched_mono (n : Nat) (w w' : Work) (ops : List Op) (h : runOps n w ops = some w')
    (j : Nat) (hj : w.touched.contains j = true) : w'.touched.contains j = true := by
  induction ops generalizing w with
  | nil =>
    cases h
    exact hj
  | cons q qs ih =>
    rw [runOps] at h
    by_cases hp : passes (w.touched.contains q.fact) (w.rows q.fact) q = true
    · rw [ite_eq_left hp] at h
      apply ih _ h
      rw [applyOp_touched]
      simp at hj ⊢
      exact Or.inr hj
    · rw [ite_eq_right hp] at h
      cases h

theorem runOps_touches (n : Nat) (w w' : Work) (ops : List Op) (h : runOps n w ops = some w') :
    ∀ o ∈ ops, w'.touched.contains o.fact = true := by
  induction ops generalizing w with
  | nil => simp
  | cons q qs ih =>
    rw [runOps] at h
    by_cases hp : passes (w.touched.contains q.fact) (w.rows q.fact) q = true
    · rw [ite_eq_left hp] at h
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · apply runOps_touched_mono n _ w' qs h
        rw [applyOp_touched]
        simp
      · exact ih _ h o ho
    · rw [ite_eq_right hp] at h
      cases h

/-- A refused task has no effect: the store, its log included, is unchanged. -/
theorem refused_no_effect (S : Store) (ops : List Op) (h : ¬ accepted S ops) :
    commitTask S ops = S := by
  unfold accepted at h
  unfold commitTask
  split
  · rfl
  · rename_i w hw
    rw [hw] at h
    exact absurd rfl h

/-- An accepted task is committed: the log grows by one event. -/
theorem accepted_appends (S : Store) (ops : List Op) (h : accepted S ops) :
    (commitTask S ops).events.length = S.events.length + 1 := by
  unfold accepted at h
  unfold commitTask
  split
  · rename_i hw
    rw [hw] at h
    cases h
  · simp

/-- Proposition No lost update. An operation names version `v` for a fact that no earlier
operation of the task changed. The task is committed only if that fact was at version `v`. -/
theorem no_lost_update (S : Store) (pre post : List Op) (o : Op) (v : Nat)
    (hfresh : o.fact ∉ pre.map Op.fact) (hv : o.expectedVersion = some v)
    (hok : accepted S (pre ++ o :: post)) : (S.rows o.fact).version = v := by
  unfold accepted at hok
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hok
  obtain ⟨wm, hpre, hpass⟩ := runOps_split _ _ _ _ _ _ hw'
  obtain ⟨hrow, htouch⟩ := runOps_untouched _ _ _ _ hpre o.fact hfresh
  rw [htouch, hrow] at hpass
  simp [passes, start, hv] at hpass
  exact hpass.symm

/-- `record` sends only the revision it read, and that is what is compared. -/
theorem no_lost_record (S : Store) (pre post : List Op) (o : Op) (h : Nat)
    (hfresh : o.fact ∉ pre.map Op.fact) (hv : o.expectedVersion = none)
    (hh : o.expectedHead = some h) (hok : accepted S (pre ++ o :: post)) :
    (S.rows o.fact).rev = some h := by
  unfold accepted at hok
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hok
  obtain ⟨wm, hpre, hpass⟩ := runOps_split _ _ _ _ _ _ hw'
  obtain ⟨hrow, htouch⟩ := runOps_untouched _ _ _ _ hpre o.fact hfresh
  rw [htouch, hrow] at hpass
  simp [passes, start, hv, hh] at hpass
  exact hpass

/-- The other half: a stale version refuses the whole task, and nothing changes. -/
theorem stale_refused (S : Store) (pre post : List Op) (o : Op) (v : Nat)
    (hfresh : o.fact ∉ pre.map Op.fact) (hv : o.expectedVersion = some v)
    (hstale : (S.rows o.fact).version ≠ v) : commitTask S (pre ++ o :: post) = S :=
  refused_no_effect S _ fun hok => hstale (no_lost_update S pre post o v hfresh hv hok)

theorem stale_head_refused (S : Store) (pre post : List Op) (o : Op) (h : Nat)
    (hfresh : o.fact ∉ pre.map Op.fact) (hv : o.expectedVersion = none)
    (hh : o.expectedHead = some h) (hstale : (S.rows o.fact).rev ≠ some h) :
    commitTask S (pre ++ o :: post) = S :=
  refused_no_effect S _ fun hok => hstale (no_lost_record S pre post o h hfresh hv hh hok)

/-- An operation that names neither a version nor a revision, on a fact no earlier operation of
the task changed, refuses the whole task. -/
theorem unnamed_refused (S : Store) (pre post : List Op) (o : Op)
    (hfresh : o.fact ∉ pre.map Op.fact) (hv : o.expectedVersion = none)
    (hh : o.expectedHead = none) : commitTask S (pre ++ o :: post) = S := by
  apply refused_no_effect
  intro hok
  unfold accepted at hok
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hok
  obtain ⟨wm, hpre, hpass⟩ := runOps_split _ _ _ _ _ _ hw'
  obtain ⟨hrow, htouch⟩ := runOps_untouched _ _ _ _ hpre o.fact hfresh
  rw [htouch, hrow] at hpass
  simp [passes, start, hv, hh] at hpass

/-- A fact that an earlier operation of this event changed skips the check. -/
theorem touched_skips (n : Nat) (w wm : Work) (pre : List Op) (o : Op)
    (hpre : runOps n w pre = some wm) (hin : o.fact ∈ pre.map Op.fact) :
    passes (wm.touched.contains o.fact) (wm.rows o.fact) o = true := by
  obtain ⟨q, hq, hfact⟩ := List.mem_map.mp hin
  have ht := runOps_touches n w wm pre hpre q hq
  rw [hfact] at ht
  rw [passes, ht, Bool.true_or]

/-- Fact 0 at version 3, with one revision. Three events in the log. -/
def exampleStore : Store :=
  ⟨[⟨0, 0, 10, none⟩], [⟨1, 0, []⟩, ⟨2, 1, []⟩, ⟨3, 2, []⟩],
    fun f => if f = 0 then ⟨3, some 0⟩ else ⟨0, none⟩⟩

-- The right version commits event 4, and the new revision follows revision 0.
#guard (commitTask exampleStore [⟨0, some 11, some 3, none⟩]).events.length == 4
#guard (commitTask exampleStore [⟨0, some 11, some 3, none⟩]).revs ==
  [⟨0, 0, 10, none⟩, ⟨1, 0, 11, some 0⟩]
-- A stale version, or none at all, refuses the task.
#guard (commitTask exampleStore [⟨0, some 11, some 2, none⟩]).events.length == 3
#guard (commitTask exampleStore [⟨0, some 11, none, none⟩]).events.length == 3
-- `record` compares the revision.
#guard (commitTask exampleStore [⟨0, some 11, none, some 0⟩]).events.length == 4
#guard (commitTask exampleStore [⟨0, some 11, none, some 1⟩]).events.length == 3
-- The second operation names the version the first one replaced, and still passes.
#guard (commitTask exampleStore [⟨0, none, some 3, none⟩, ⟨0, some 11, some 3, none⟩]).events.length == 4

end Cairn
