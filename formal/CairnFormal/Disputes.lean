import CairnFormal.Settle

/-! # Contradiction rows inside the commit

`Settle.lean` closed `CONTRADICTS` rows beside the graph. Here they are stored with it, and one
commit changes them in the same event as everything else, as `op_contradict`, `op_unlink`,
`invalidate` and `close_edge` in `server/cairn/graph.py` do.

A `Ledger` is a `Graph` and its `Contra` rows. One accepted task runs, in this order:
1. the fact, `link` and `unlink` operations of `commitFull`, with their version checks;
2. retract and expiry: every unclosed row of a fact these operations left retracted or expired is
   closed, and each partner left with no open row, and current, is set to `needs_verification`;
3. `contradict` and `resolve`: opening refuses the task when either fact is retracted or expired
   or the two are one fact, and sets both to `contradicted`; resolving refuses the task when the
   pair has no open row, closes it, and releases each side left with no open row;
4. the recompute, the size gate, the spread, and one event on the log.

The server runs the operations in the order the task lists them. Running retract before
`contradict` and `resolve` gives the same result unless one task both resolves and retracts the
same pair, or revises a fact after its last contradiction closed.

Proved: a contradiction opened by an accepted task leaves both facts `contradicted` when the event
is appended, and the row open; resolving the last contradiction of a current handwritten fact
leaves it `needs_verification`; a fact the task leaves retracted or expired has no open row; a
closed row never changes; replay, append-only history, the revision chains, acyclicity and no lost
update hold for the extended commit. -/

namespace Cairn

/-! ## The pieces -/

inductive Dispute where
  | contra (a b : Nat)
  | resolve (a b : Nat)

def disputeStep (n : Nat) (M : Memory) (cs : List Contra) : Dispute → Option (List Contra × List Write)
  | Dispute.contra a b =>
    if (M a).mark != Mark.clear || (M b).mark != Mark.clear then none
    else
      match openContra n cs a b none none with
      | none => none
      | some cs' =>
        if cs.any (·.is (min a b) (max a b)) then some (cs', []) else some (cs', contradictEdits M a b)
  | Dispute.resolve a b =>
    if cs.any (·.is (min a b) (max a b)) then
      some (closeContra n cs (min a b) (max a b),
        closeEdits M (closeContra n cs (min a b) (max a b)) (min a b) (max a b))
    else none

/-- Each step sees the rows and the writes of the steps before it. -/
def disputeAll (n : Nat) : Memory → List Contra → List Dispute → Option (List Contra × List Write)
  | _, cs, [] => some (cs, [])
  | M, cs, d :: ds =>
    match disputeStep n M cs d with
    | none => none
    | some (cs', ws) =>
      match disputeAll n (foldWrites M ws) cs' ds with
      | none => none
      | some (cs'', ws') => some (cs'', ws ++ ws')

/-- The facts the operations leave retracted or expired. -/
def retractedIn (M : Memory) (edits : List Write) : List Nat :=
  (edits.filter fun w => (M w.id).mark != Mark.clear).map (·.id)

/-- Both sides of every unclosed row that touches one of `rs`. -/
def partnersOf (cs : List Contra) (rs : List Nat) : List Nat :=
  (cs.filter fun e => e.closedBy.isNone && (rs.contains e.lo || rs.contains e.hi)).flatMap
    fun e => [e.lo, e.hi]

def releaseAll (cs : List Contra) : Memory → List Nat → List Write
  | _, [] => []
  | M, j :: js => releaseSide M j cs ++ releaseAll cs (foldWrites M (releaseSide M j cs)) js

structure Ledger where
  graph : Graph
  contras : List Contra

/-- What the operations and the contradiction steps settle before the recompute. `extra` is the
writes of retract's releases and of `contradict` and `resolve`. -/
structure Prepared where
  p : Pending
  contras : List Contra
  extra : List Write

def prepare (G : Graph) (cs : List Contra) (acts : List Action) (ds : List Dispute) :
    Option Prepared :=
  match actAll (G.log.length + 1) G.mem (startPending G) acts with
  | none => none
  | some p =>
    match disputeAll (G.log.length + 1)
        (foldWrites (foldWrites G.mem p.edits)
          (releaseAll (closeTouched (G.log.length + 1)
            (retractedIn (foldWrites G.mem p.edits) p.edits) cs)
            (foldWrites G.mem p.edits)
            (partnersOf cs (retractedIn (foldWrites G.mem p.edits) p.edits))))
        (closeTouched (G.log.length + 1) (retractedIn (foldWrites G.mem p.edits) p.edits) cs) ds with
    | none => none
    | some (cs2, dws) =>
      some ⟨p, cs2,
        releaseAll (closeTouched (G.log.length + 1)
            (retractedIn (foldWrites G.mem p.edits) p.edits) cs)
          (foldWrites G.mem p.edits)
          (partnersOf cs (retractedIn (foldWrites G.mem p.edits) p.edits)) ++ dws⟩

def Prepared.edits (q : Prepared) : List Write := q.p.edits ++ q.extra

/-- Rules whose truth label a contradiction step moved are recomputed, as `close_edge` asks. -/
def ledgerWrites (G : Graph) (q : Prepared) : List Write :=
  q.edits ++ recomputeAll (unclosed q.p.links) q.p.restated [] (foldWrites G.mem q.edits)
    (q.p.marks ++ (q.extra.filter (·.record.hasRule)).map (·.id))

def commitLedger (fuel : Nat) (L : Ledger) (acts : List Action) (ds : List Dispute)
    (limited : Bool) : Ledger :=
  match prepare L.graph L.contras acts ds with
  | none => L
  | some q =>
    if limited && overSize (unclosed q.p.links) ((ledgerWrites L.graph q).map (·.id)) then L
    else
      ⟨{ mem := (commit fuel (unclosed q.p.links) q.p.restated L.graph.mem (ledgerWrites L.graph q)).1
         rows := bump q.p.work.rows (L.graph.log.length + 1)
           (commit fuel (unclosed q.p.links) q.p.restated L.graph.mem (ledgerWrites L.graph q)).2
         revs := q.p.work.revs
         log := L.graph.log ++ [⟨L.graph.log.length + 1, L.graph.log.length, q.p.work.deltas,
           (commit fuel (unclosed q.p.links) q.p.restated L.graph.mem (ledgerWrites L.graph q)).2⟩]
         links := q.p.links }, q.contras⟩

def ledgerHistory (fuel : Nat) (L : Ledger) : List (List Action × List Dispute × Bool) → Ledger
  | [] => L
  | (acts, ds, limited) :: ts => ledgerHistory fuel (commitLedger fuel L acts ds limited) ts

/-! ## The outcomes -/

theorem disputeAll_single (n : Nat) (M : Memory) (cs : List Contra) (d : Dispute) :
    disputeAll n M cs [d] = disputeStep n M cs d := by
  simp only [disputeAll]
  cases disputeStep n M cs d with
  | none => rfl
  | some x =>
    obtain ⟨c, w⟩ := x
    simp


theorem commitLedger_cases (fuel : Nat) (L : Ledger) (acts : List Action) (ds : List Dispute)
    (limited : Bool) :
    commitLedger fuel L acts ds limited = L ∨
      ∃ q : Prepared, prepare L.graph L.contras acts ds = some q ∧
        commitLedger fuel L acts ds limited =
          ⟨{ mem := (commit fuel (unclosed q.p.links) q.p.restated L.graph.mem
                (ledgerWrites L.graph q)).1
             rows := bump q.p.work.rows (L.graph.log.length + 1)
               (commit fuel (unclosed q.p.links) q.p.restated L.graph.mem (ledgerWrites L.graph q)).2
             revs := q.p.work.revs
             log := L.graph.log ++ [⟨L.graph.log.length + 1, L.graph.log.length, q.p.work.deltas,
               (commit fuel (unclosed q.p.links) q.p.restated L.graph.mem (ledgerWrites L.graph q)).2⟩]
             links := q.p.links }, q.contras⟩ := by
  cases hq : prepare L.graph L.contras acts ds with
  | none =>
    left
    unfold commitLedger
    rw [hq]
  | some q =>
    cases hgate : (limited && overSize (unclosed q.p.links) ((ledgerWrites L.graph q).map (·.id)))
    · refine Or.inr ⟨q, rfl, ?_⟩
      unfold commitLedger
      rw [hq]
      dsimp only
      rw [hgate, if_bool_false]
    · left
      unfold commitLedger
      rw [hq]
      dsimp only
      rw [hgate, if_bool_true]

/-- When the log grew, the task was prepared and its writes are the ones committed. -/
theorem commitLedger_grew (fuel : Nat) (L : Ledger) (acts : List Action) (ds : List Dispute)
    (limited : Bool)
    (hgrew : (commitLedger fuel L acts ds limited).graph.log.length = L.graph.log.length + 1) :
    ∃ q : Prepared, prepare L.graph L.contras acts ds = some q ∧
      (commitLedger fuel L acts ds limited).contras = q.contras ∧
      (commitLedger fuel L acts ds limited).graph.mem =
        (commit fuel (unclosed q.p.links) q.p.restated L.graph.mem (ledgerWrites L.graph q)).1 := by
  rcases commitLedger_cases fuel L acts ds limited with heq | ⟨q, hq, heq⟩
  · rw [heq] at hgrew
    omega
  · exact ⟨q, hq, by rw [heq], by rw [heq]⟩

theorem prepare_some (G : Graph) (cs : List Contra) (acts : List Action) (ds : List Dispute)
    (q : Prepared) (h : prepare G cs acts ds = some q) :
    ∃ cs2 dws,
      actAll (G.log.length + 1) G.mem (startPending G) acts = some q.p ∧
      disputeAll (G.log.length + 1)
        (foldWrites (foldWrites G.mem q.p.edits)
          (releaseAll (closeTouched (G.log.length + 1)
            (retractedIn (foldWrites G.mem q.p.edits) q.p.edits) cs)
            (foldWrites G.mem q.p.edits)
            (partnersOf cs (retractedIn (foldWrites G.mem q.p.edits) q.p.edits))))
        (closeTouched (G.log.length + 1) (retractedIn (foldWrites G.mem q.p.edits) q.p.edits) cs)
        ds = some (cs2, dws) ∧
      q.contras = cs2 ∧
      q.extra = releaseAll (closeTouched (G.log.length + 1)
            (retractedIn (foldWrites G.mem q.p.edits) q.p.edits) cs)
          (foldWrites G.mem q.p.edits)
          (partnersOf cs (retractedIn (foldWrites G.mem q.p.edits) q.p.edits)) ++ dws := by
  unfold prepare at h
  split at h
  · cases h
  · rename_i p hp
    split at h
    · cases h
    · rename_i cs2 dws hd
      cases h
      exact ⟨cs2, dws, hp, hd, rfl, rfl⟩

/-! ## What the writes keep -/

/-- A property that the spread keeps and that a flag from `recorded` keeps. -/
theorem recomputeOne_keeps (P : Record → Prop) (hK : Kept P)
    (hF : ∀ r : Record, P r → r.truth = Truth.recorded → P { r with truth := Truth.needsVerification })
    (deps : List Dep) (restated rebased : List Nat) (M : Memory) (s : Nat) :
    ∀ w ∈ recomputeOne deps restated rebased M s, w.id = s ∧ (P (M s) → P w.record) := by
  intro w hw
  unfold recomputeOne at hw
  split at hw
  · split at hw
    · cases hw
    · rename_i r' h' hreact
      rw [List.mem_singleton] at hw
      subst hw
      exact ⟨rfl, fun hp => hK _ _ _ _ _ _ hreact hp⟩
  · split at hw
    · rename_i hcond
      rw [List.mem_singleton] at hw
      subst hw
      refine ⟨rfl, fun hp => hF _ hp ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1.1.2
    · cases hw

theorem recomputeAll_keeps (P : Record → Prop) (hK : Kept P)
    (hF : ∀ r : Record, P r → r.truth = Truth.recorded → P { r with truth := Truth.needsVerification })
    (deps : List Dep) (restated rebased : List Nat) (ss : List Nat) :
    ∀ (M : Memory) (j : Nat), P (M j) →
      P (foldWrites M (recomputeAll deps restated rebased M ss) j) := by
  induction ss with
  | nil => intro M j h; exact h
  | cons s ss ih =>
    intro M j h
    rw [recomputeAll, foldWrites_append]
    apply ih
    apply foldWrites_keeps P M _ j h
    intro w hw hid
    obtain ⟨hs, hP⟩ := recomputeOne_keeps P hK hF deps restated rebased M s w hw
    exact hP (hs ▸ hid ▸ h)

theorem flag_keeps_contradicted :
    ∀ r : Record, r.truth = Truth.contradicted → r.truth = Truth.recorded →
      ({ r with truth := Truth.needsVerification } : Record).truth = Truth.contradicted := by
  intro r h1 h2
  rw [h1] at h2
  cases h2

theorem flag_keeps_waiting :
    ∀ r : Record, (r.hasRule = false ∧ r.truth = Truth.needsVerification) → r.truth = Truth.recorded →
      (({ r with truth := Truth.needsVerification } : Record).hasRule = false ∧
        ({ r with truth := Truth.needsVerification } : Record).truth = Truth.needsVerification) := by
  intro r h1 _
  exact ⟨h1.1, rfl⟩

/-- What the named edits leave at `j`, the recompute and the spread keep. -/
theorem ledger_keeps (P : Record → Prop) (hK : Kept P)
    (hF : ∀ r : Record, P r → r.truth = Truth.recorded → P { r with truth := Truth.needsVerification })
    (fuel : Nat) (G : Graph) (q : Prepared) (j : Nat) (h : P (foldWrites G.mem q.edits j)) :
    P ((commit fuel (unclosed q.p.links) q.p.restated G.mem (ledgerWrites G q)).1 j) := by
  apply commit_keeps P hK
  rw [ledgerWrites, foldWrites_append]
  exact recomputeAll_keeps P hK hF _ _ _ _ _ j h

/-- Writes that change only the truth label. -/
def TruthOnly (M : Memory) (ws : List Write) : Prop :=
  ∀ w ∈ ws, ∃ t, w.record = { M w.id with truth := t }

theorem truthOnly_mark (M : Memory) (ws : List Write) (h : TruthOnly M ws) (j : Nat) :
    (foldWrites M ws j).mark = (M j).mark ∧ (foldWrites M ws j).hasRule = (M j).hasRule := by
  apply foldWrites_keeps (fun r => r.mark = (M j).mark ∧ r.hasRule = (M j).hasRule) M ws j ⟨rfl, rfl⟩
  intro w hw hid
  obtain ⟨t, ht⟩ := h w hw
  rw [ht, hid]
  exact ⟨rfl, rfl⟩

theorem releaseSide_truthOnly (M : Memory) (j : Nat) (cs : List Contra) :
    TruthOnly M (releaseSide M j cs) := by
  intro w hw
  unfold releaseSide at hw
  split at hw
  · cases hw
  · rw [List.mem_singleton] at hw
    subst hw
    exact ⟨_, rfl⟩

theorem releaseAll_fields (cs : List Contra) (js : List Nat) :
    ∀ (M : Memory) (k : Nat), (foldWrites M (releaseAll cs M js) k).mark = (M k).mark ∧
      (foldWrites M (releaseAll cs M js) k).hasRule = (M k).hasRule := by
  induction js with
  | nil => intro M k; exact ⟨rfl, rfl⟩
  | cons j js ih =>
    intro M k
    rw [releaseAll, foldWrites_append]
    obtain ⟨h1, h2⟩ := ih (foldWrites M (releaseSide M j cs)) k
    obtain ⟨h3, h4⟩ := truthOnly_mark M _ (releaseSide_truthOnly M j cs) k
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem contradictEdits_truthOnly (M : Memory) (a b : Nat) : TruthOnly M (contradictEdits M a b) := by
  intro w hw
  simp only [contradictEdits, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩

theorem closeEdits_truthOnly (M : Memory) (cs : List Contra) (lo hi : Nat) :
    TruthOnly M (closeEdits M cs lo hi) := by
  intro w hw
  rw [closeEdits, List.mem_append] at hw
  rcases hw with hw | hw
  · exact ⟨_, release_records M cs lo w hw⟩
  · exact ⟨_, release_records M cs hi w hw⟩

/-! ## Rows: what retract, `contradict` and `resolve` do to them -/

theorem not_is_retract (n i : Nat) (cs : List Contra) (lo hi : Nat) (h : cs.any (·.is lo hi) = false) :
    (retractCloses n i cs).any (·.is lo hi) = false := by
  rw [List.any_eq_false] at h ⊢
  intro e he
  simp only [retractCloses, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  cases h0 : e0.on i
  · rw [if_bool_false]
    exact h e0 he0
  · rw [if_bool_true]
    simp [Contra.is]

theorem not_is_closeTouched (n : Nat) (rs : List Nat) (cs : List Contra) (lo hi : Nat)
    (h : cs.any (·.is lo hi) = false) : (closeTouched n rs cs).any (·.is lo hi) = false := by
  induction rs generalizing cs with
  | nil => simpa [closeTouched] using h
  | cons r rs ih =>
    rw [closeTouched]
    exact ih _ (not_is_retract n r cs lo hi h)

theorem on_min_max (a b n : Nat) : (⟨min a b, max a b, n, none⟩ : Contra).on a = true ∧
    (⟨min a b, max a b, n, none⟩ : Contra).on b = true := by
  rcases Nat.le_total a b with h | h
  · simp [Contra.on, Nat.min_eq_left h, Nat.max_eq_right h]
  · simp [Contra.on, Nat.min_eq_right h, Nat.max_eq_left h]

/-- A contradiction opened by an accepted task: both facts are `contradicted` when the event is
appended, and the row is open. -/
theorem ledger_contradict (fuel : Nat) (L : Ledger) (acts : List Action) (a b : Nat) (limited : Bool)
    (hnew : L.contras.any (·.is (min a b) (max a b)) = false)
    (hgrew : (commitLedger fuel L acts [Dispute.contra a b] limited).graph.log.length =
      L.graph.log.length + 1) :
    ((commitLedger fuel L acts [Dispute.contra a b] limited).graph.mem a).truth = Truth.contradicted ∧
      ((commitLedger fuel L acts [Dispute.contra a b] limited).graph.mem b).truth = Truth.contradicted ∧
      stillContradicted (commitLedger fuel L acts [Dispute.contra a b] limited).contras a = true ∧
      stillContradicted (commitLedger fuel L acts [Dispute.contra a b] limited).contras b = true := by
  obtain ⟨q, hq, hcs, hmem⟩ := commitLedger_grew fuel L acts _ limited hgrew
  obtain ⟨cs2, dws, _, hd, hc2, hx⟩ := prepare_some _ _ _ _ q hq
  rw [hcs, hmem, hc2]
  -- name the pieces
  generalize hM2 : foldWrites (foldWrites L.graph.mem q.p.edits)
    (releaseAll (closeTouched (L.graph.log.length + 1)
      (retractedIn (foldWrites L.graph.mem q.p.edits) q.p.edits) L.contras)
      (foldWrites L.graph.mem q.p.edits)
      (partnersOf L.contras (retractedIn (foldWrites L.graph.mem q.p.edits) q.p.edits))) = M2 at hd
  generalize hcs1 : closeTouched (L.graph.log.length + 1)
    (retractedIn (foldWrites L.graph.mem q.p.edits) q.p.edits) L.contras = cs1 at hd
  have hnew1 : cs1.any (·.is (min a b) (max a b)) = false := hcs1 ▸ not_is_closeTouched _ _ _ _ _ hnew
  rw [disputeAll_single] at hd
  simp only [disputeStep] at hd
  split at hd
  · cases hd
  · split at hd
    · cases hd
    · rename_i cs' hopen
      rw [hnew1, if_bool_false] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      have hab : a ≠ b := by
        intro heq
        subst heq
        rw [open_self_refused] at hopen
        cases hopen
      have hcs' : cs' = cs1 ++ [⟨min a b, max a b, L.graph.log.length + 1, none⟩] := by
        unfold openContra at hopen
        simp [hab, hnew1] at hopen
        exact hopen.symm
      have hedits : foldWrites L.graph.mem q.edits = foldWrites M2 (contradictEdits M2 a b) := by
        rw [Prepared.edits, hx, ← List.append_assoc, foldWrites_append, foldWrites_append, hM2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ledger_keeps _ kept_contradicted flag_keeps_contradicted fuel L.graph q a
          (by rw [hedits]; exact contradictEdits_at M2 a b a hab (Or.inl rfl))
      · exact ledger_keeps _ kept_contradicted flag_keeps_contradicted fuel L.graph q b
          (by rw [hedits]; exact contradictEdits_at M2 a b b hab (Or.inr rfl))
      · rw [hcs', stillContradicted, List.any_append]
        simp [(on_min_max a b _).1]
      · rw [hcs', stillContradicted, List.any_append]
        simp [(on_min_max a b _).2]

theorem actAll_edit_ids (n : Nat) (M0 : Memory) (p p' : Pending) (acts : List Action)
    (h : actAll n M0 p acts = some p') :
    ∀ w ∈ p'.edits, w ∈ p.edits ∨ w.id ∈ namedFacts acts := by
  induction acts generalizing p with
  | nil =>
    cases h
    intro w hw
    exact Or.inl hw
  | cons a as ih =>
    rw [actAll] at h
    cases ha : act n M0 p a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h
      intro w hw
      rcases ih pa h w hw with hw' | hw'
      · cases a with
        | fact s =>
          obtain ⟨_, rfl⟩ := act_fact_some n M0 p pa s ha
          rw [List.mem_append] at hw'
          rcases hw' with hw' | hw'
          · exact Or.inl hw'
          · rw [List.mem_singleton] at hw'
            subst hw'
            exact Or.inr (by simp [namedFacts])
        | link d q live =>
          obtain ⟨_, hp'⟩ := act_link_some n M0 p pa d q live ha
          rcases hp' with rfl | rfl <;> exact Or.inl hw'
        | unlink d q =>
          obtain rfl := act_unlink_some n M0 p pa d q ha
          exact Or.inl hw'
      · right
        cases a <;> simp [namedFacts] <;> first | exact hw' | exact Or.inr hw'

/-- Resolving the last contradiction of a current handwritten fact the operations do not name:
it is `needs_verification` when the event is appended. -/
theorem ledger_resolve_last (fuel : Nat) (L : Ledger) (acts : List Action) (a b i : Nat)
    (limited : Bool) (hab : a ≠ b) (hi : i = a ∨ i = b) (hfree : i ∉ namedFacts acts)
    (hm : (L.graph.mem i).mark = Mark.clear) (hR : (L.graph.mem i).hasRule = false)
    (hgrew : (commitLedger fuel L acts [Dispute.resolve a b] limited).graph.log.length =
      L.graph.log.length + 1)
    (hlast : stillContradicted (commitLedger fuel L acts [Dispute.resolve a b] limited).contras i = false) :
    ((commitLedger fuel L acts [Dispute.resolve a b] limited).graph.mem i).truth =
      Truth.needsVerification := by
  obtain ⟨q, hq, hcs, hmem⟩ := commitLedger_grew fuel L acts _ limited hgrew
  obtain ⟨cs2, dws, hact, hd, hc2, hx⟩ := prepare_some _ _ _ _ q hq
  rw [hcs, hc2] at hlast
  rw [hmem]
  have hM1 : foldWrites L.graph.mem q.p.edits i = L.graph.mem i := by
    apply foldWrites_skip
    intro w hw heq
    rcases actAll_edit_ids _ _ _ _ _ hact w hw with h0 | h0
    · simp [startPending] at h0
    · exact hfree (heq ▸ h0)
  generalize hM2 : foldWrites (foldWrites L.graph.mem q.p.edits)
    (releaseAll (closeTouched (L.graph.log.length + 1)
      (retractedIn (foldWrites L.graph.mem q.p.edits) q.p.edits) L.contras)
      (foldWrites L.graph.mem q.p.edits)
      (partnersOf L.contras (retractedIn (foldWrites L.graph.mem q.p.edits) q.p.edits))) = M2 at hd
  have hM2i : (M2 i).mark = Mark.clear ∧ (M2 i).hasRule = false := by
    rw [← hM2]
    obtain ⟨h1, h2⟩ := releaseAll_fields _ _ (foldWrites L.graph.mem q.p.edits) i
    rw [h1, h2, hM1]
    exact ⟨hm, hR⟩
  generalize closeTouched (L.graph.log.length + 1)
    (retractedIn (foldWrites L.graph.mem q.p.edits) q.p.edits) L.contras = cs1 at hd
  rw [disputeAll_single] at hd
  simp only [disputeStep] at hd
  split at hd
  · simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    have hne : min a b ≠ max a b := by
      intro h
      rcases Nat.le_total a b with hle | hle
      · rw [Nat.min_eq_left hle, Nat.max_eq_right hle] at h; exact hab h
      · rw [Nat.min_eq_right hle, Nat.max_eq_left hle] at h; exact hab h.symm
    have hside : i = min a b ∨ i = max a b := by
      rcases Nat.le_total a b with hle | hle
      · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hi
      · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; exact hi.symm
    have hedits : foldWrites L.graph.mem q.edits =
        foldWrites M2 (closeEdits M2 (closeContra (L.graph.log.length + 1) cs1 (min a b) (max a b))
          (min a b) (max a b)) := by
      rw [Prepared.edits, hx, ← List.append_assoc, foldWrites_append, foldWrites_append, hM2]
    have hw : (foldWrites L.graph.mem q.edits i).hasRule = false ∧
        (foldWrites L.graph.mem q.edits i).truth = Truth.needsVerification := by
      rw [hedits]
      exact ⟨(closeEdits_rule M2 _ _ _ i).trans hM2i.2,
        closeEdits_at M2 _ _ _ i hne hside hM2i.1 hlast⟩
    exact (ledger_keeps _ kept_waiting flag_keeps_waiting fuel L.graph q i hw).2
  · cases hd

/-! ## Retract leaves no open row -/

theorem disputeStep_keeps_closed (n : Nat) (M : Memory) (cs cs' : List Contra) (ws : List Write)
    (d : Dispute) (i : Nat) (hmi : (M i).mark ≠ Mark.clear) (hs : stillContradicted cs i = false)
    (h : disputeStep n M cs d = some (cs', ws)) :
    stillContradicted cs' i = false ∧ TruthOnly M ws := by
  cases d with
  | contra a b =>
    simp only [disputeStep] at h
    split at h
    · cases h
    · rename_i hcur
      split at h
      · cases h
      · rename_i cso hopen
        have hai : a ≠ i := by
          intro hia
          subst hia
          apply hcur
          simp [hmi]
        have hbi : b ≠ i := by
          intro hib
          subst hib
          apply hcur
          simp [hmi]
        have hab : a ≠ b := by
          intro heq
          subst heq
          rw [open_self_refused] at hopen
          cases hopen
        have hnew_off : (⟨min a b, max a b, n, none⟩ : Contra).on i = false := by
          rcases Nat.le_total a b with hle | hle
          · simp [Contra.on, Nat.min_eq_left hle, Nat.max_eq_right hle, hai, hbi]
          · simp [Contra.on, Nat.min_eq_right hle, Nat.max_eq_left hle, hai, hbi]
        unfold openContra at hopen
        split at h
        · rename_i hany
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [hab, hany] at hopen
          subst hopen
          exact ⟨hs, fun w hw => by cases hw⟩
        · rename_i hany
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [hab, hany] at hopen
          subst hopen
          refine ⟨?_, contradictEdits_truthOnly M a b⟩
          rw [stillContradicted] at hs
          rw [stillContradicted, List.any_append, Bool.or_eq_false_iff]
          exact ⟨hs, by simp [hnew_off]⟩
  | resolve a b =>
    simp only [disputeStep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, closeEdits_truthOnly M _ _ _⟩
      rw [stillContradicted, List.any_eq_false] at hs ⊢
      intro e he
      simp only [closeContra, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      cases h0 : e0.is (min a b) (max a b)
      · rw [if_bool_false]
        exact hs e0 he0
      · rw [if_bool_true]
        simp [Contra.on]
    · cases h

theorem disputeAll_keeps_closed (n : Nat) (i : Nat) (ds : List Dispute) :
    ∀ (M : Memory) (cs cs' : List Contra) (ws : List Write), (M i).mark ≠ Mark.clear →
      stillContradicted cs i = false → disputeAll n M cs ds = some (cs', ws) →
      stillContradicted cs' i = false := by
  induction ds with
  | nil =>
    intro M cs cs' ws _ hs h
    simp only [disputeAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hs
  | cons d ds ih =>
    intro M cs cs' ws hmi hs h
    simp only [disputeAll] at h
    split at h
    · cases h
    · rename_i c1 w1 hstep
      split at h
      · cases h
      · rename_i c2 w2 hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs1, hto⟩ := disputeStep_keeps_closed n M cs c1 w1 d i hmi hs hstep
        have hmi' : (foldWrites M w1 i).mark ≠ Mark.clear := by
          rw [(truthOnly_mark M w1 hto i).1]
          exact hmi
        exact ih _ _ _ _ hmi' hs1 hrest

theorem mem_retractedIn (M : Memory) (edits : List Write) (i : Nat) (h : i ∈ retractedIn M edits) :
    (M i).mark ≠ Mark.clear := by
  simp only [retractedIn, List.mem_map, List.mem_filter] at h
  obtain ⟨w, ⟨_, hw⟩, rfl⟩ := h
  simpa using hw

/-- A fact the operations leave retracted or expired has no open row once the task is prepared:
retract closes them all, and no later step of the task opens one. -/
theorem ledger_retract_closes (G : Graph) (cs : List Contra) (acts : List Action) (ds : List Dispute)
    (q : Prepared) (hq : prepare G cs acts ds = some q) (i : Nat)
    (hi : i ∈ retractedIn (foldWrites G.mem q.p.edits) q.p.edits) :
    stillContradicted q.contras i = false := by
  obtain ⟨cs2, dws, _, hd, hc2, _⟩ := prepare_some _ _ _ _ q hq
  rw [hc2]
  have hmi := mem_retractedIn _ _ i hi
  refine disputeAll_keeps_closed _ i ds _ _ cs2 dws ?_ (expire_closes _ _ cs i hi) hd
  rw [(releaseAll_fields _ _ (foldWrites G.mem q.p.edits) i).1]
  exact hmi

/-! ## Closed rows stay as they are -/

theorem retract_keeps_closed_rows (n i : Nat) (cs : List Contra) (k : Nat) (e : Contra)
    (h : cs[k]? = some e) (hc : e.closedBy.isSome = true) : (retractCloses n i cs)[k]? = some e := by
  have hon : e.on i = false := by
    cases hb : e.closedBy with
    | none => rw [hb] at hc; cases hc
    | some _ => simp [Contra.on, hb]
  simp [retractCloses, h, hon]

theorem closeTouched_keeps_closed_rows (n : Nat) (rs : List Nat) (cs : List Contra) (k : Nat)
    (e : Contra) (h : cs[k]? = some e) (hc : e.closedBy.isSome = true) :
    (closeTouched n rs cs)[k]? = some e := by
  induction rs generalizing cs with
  | nil => simpa [closeTouched] using h
  | cons r rs ih =>
    rw [closeTouched]
    exact ih _ (retract_keeps_closed_rows n r cs k e h hc)

theorem disputeStep_keeps_closed_rows (n : Nat) (M : Memory) (cs cs' : List Contra) (ws : List Write)
    (d : Dispute) (h : disputeStep n M cs d = some (cs', ws)) (k : Nat) (e : Contra)
    (he : cs[k]? = some e) (hc : e.closedBy.isSome = true) : cs'[k]? = some e := by
  cases d with
  | contra a b =>
    simp only [disputeStep] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i cso hopen
        unfold openContra at hopen
        split at hopen
        · cases hopen
        · split at h <;>
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            split at hopen <;>
            · cases hopen
              first
                | exact he
                | exact prefix_get (List.prefix_append _ _) he
  | resolve a b =>
    simp only [disputeStep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have his : e.is (min a b) (max a b) = false := by
        cases hb : e.closedBy with
        | none => rw [hb] at hc; cases hc
        | some _ => simp [Contra.is, hb]
      simp [closeContra, he, his]
    · cases h

theorem disputeAll_keeps_closed_rows (n : Nat) (ds : List Dispute) :
    ∀ (M : Memory) (cs cs' : List Contra) (ws : List Write), disputeAll n M cs ds = some (cs', ws) →
      ∀ (k : Nat) (e : Contra), cs[k]? = some e → e.closedBy.isSome = true → cs'[k]? = some e := by
  induction ds with
  | nil =>
    intro M cs cs' ws h k e he _
    simp only [disputeAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact he
  | cons d ds ih =>
    intro M cs cs' ws h k e he hc
    simp only [disputeAll] at h
    split at h
    · cases h
    · rename_i c1 w1 hstep
      split at h
      · cases h
      · rename_i c2 w2 hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ih _ _ _ _ hrest k e (disputeStep_keeps_closed_rows n M cs c1 w1 d hstep k e he hc) hc

/-- A closed contradiction row never changes again. -/
theorem commitLedger_keeps_closed_rows (fuel : Nat) (L : Ledger) (acts : List Action)
    (ds : List Dispute) (limited : Bool) (k : Nat) (e : Contra) (he : L.contras[k]? = some e)
    (hc : e.closedBy.isSome = true) : (commitLedger fuel L acts ds limited).contras[k]? = some e := by
  rcases commitLedger_cases fuel L acts ds limited with heq | ⟨q, hq, heq⟩
  · rw [heq]
    exact he
  · rw [heq]
    obtain ⟨cs2, dws, _, hd, hc2, _⟩ := prepare_some _ _ _ _ q hq
    show q.contras[k]? = some e
    rw [hc2]
    exact disputeAll_keeps_closed_rows _ ds _ _ _ _ hd k e
      (closeTouched_keeps_closed_rows _ _ _ k e he hc) hc

/-! ## The history theorems for the extended commit -/

theorem commitLedger_replay (fuel : Nat) (L : Ledger) (acts : List Action) (ds : List Dispute)
    (limited : Bool) (M0 : Memory) (h : L.graph.mem = replay M0 L.graph.log) :
    (commitLedger fuel L acts ds limited).graph.mem =
      replay M0 (commitLedger fuel L acts ds limited).graph.log := by
  rcases commitLedger_cases fuel L acts ds limited with heq | ⟨q, _, heq⟩
  · rw [heq]
    exact h
  · rw [heq]
    show _ = replay M0 (L.graph.log ++ _)
    rw [replay_append, ← h]
    exact commit_replay _ _ _ _ _

/-- Proposition Replay, with contradiction rows inside the commit. -/
theorem ledgerHistory_replay (fuel : Nat) (L : Ledger) (ts : List (List Action × List Dispute × Bool))
    (h : L.graph.log = []) :
    (ledgerHistory fuel L ts).graph.mem = replay L.graph.mem (ledgerHistory fuel L ts).graph.log := by
  have hinv : ∀ (V : Ledger) (us : List (List Action × List Dispute × Bool)),
      V.graph.mem = replay L.graph.mem V.graph.log →
      (ledgerHistory fuel V us).graph.mem = replay L.graph.mem (ledgerHistory fuel V us).graph.log := by
    intro V us hV
    induction us generalizing V with
    | nil => exact hV
    | cons u us ih => exact ih _ (commitLedger_replay fuel V u.1 u.2.1 u.2.2 L.graph.mem hV)
  exact hinv L ts (by rw [h]; rfl)

theorem commitLedger_grows (fuel : Nat) (L : Ledger) (acts : List Action) (ds : List Dispute)
    (limited : Bool) :
    L.graph.revs <+: (commitLedger fuel L acts ds limited).graph.revs ∧
      L.graph.log <+: (commitLedger fuel L acts ds limited).graph.log := by
  rcases commitLedger_cases fuel L acts ds limited with heq | ⟨q, hq, heq⟩
  · rw [heq]
    exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · rw [heq]
    obtain ⟨_, _, hact, _⟩ := prepare_some _ _ _ _ q hq
    exact ⟨actAll_revs _ _ _ _ _ hact, List.prefix_append _ _⟩

theorem ledgerHistory_keeps_events (fuel : Nat) (L : Ledger)
    (ts : List (List Action × List Dispute × Bool)) (i : Nat) (e : Entry)
    (h : L.graph.log[i]? = some e) : (ledgerHistory fuel L ts).graph.log[i]? = some e := by
  induction ts generalizing L with
  | nil => exact h
  | cons t ts ih => exact ih _ (prefix_get (commitLedger_grows fuel L t.1 t.2.1 t.2.2).2 h)

theorem commitLedger_chains (fuel : Nat) (L : Ledger) (acts : List Action) (ds : List Dispute)
    (limited : Bool) (hc : Chains L.graph.revs L.graph.rows) :
    Chains (commitLedger fuel L acts ds limited).graph.revs
      (commitLedger fuel L acts ds limited).graph.rows := by
  rcases commitLedger_cases fuel L acts ds limited with heq | ⟨q, hq, heq⟩
  · rw [heq]
    exact hc
  · rw [heq]
    obtain ⟨_, _, hact, _⟩ := prepare_some _ _ _ _ q hq
    exact chains_same_rev _ _ _ (actAll_chains _ _ _ _ _ hc hact) (bump_rev _ _ _)

theorem commitLedger_acyclic (fuel : Nat) (L : Ledger) (acts : List Action) (ds : List Dispute)
    (limited : Bool) (hA : Acyclic (unclosed L.graph.links)) :
    Acyclic (unclosed (commitLedger fuel L acts ds limited).graph.links) := by
  rcases commitLedger_cases fuel L acts ds limited with heq | ⟨q, hq, heq⟩
  · rw [heq]
    exact hA
  · rw [heq]
    obtain ⟨_, _, hact, _⟩ := prepare_some _ _ _ _ q hq
    exact actAll_acyclic _ _ _ _ _ hA hact

theorem ledgerHistory_acyclic (fuel : Nat) (L : Ledger) (ts : List (List Action × List Dispute × Bool))
    (hA : Acyclic (unclosed L.graph.links)) : Acyclic (unclosed (ledgerHistory fuel L ts).graph.links) := by
  induction ts generalizing L with
  | nil => exact hA
  | cons t ts ih => exact ih _ (commitLedger_acyclic fuel L t.1 t.2.1 t.2.2 hA)

/-- Proposition No lost update, with contradiction rows inside the commit. -/
theorem commitLedger_no_lost_update (fuel : Nat) (L : Ledger) (pre post : List Action) (s : Step)
    (ds : List Dispute) (limited : Bool) (v : Nat) (hfresh : s.op.fact ∉ namedFacts pre)
    (hv : s.op.expectedVersion = some v)
    (hgrew : (commitLedger fuel L (pre ++ Action.fact s :: post) ds limited).graph.log.length =
      L.graph.log.length + 1) :
    (L.graph.rows s.op.fact).version = v := by
  obtain ⟨q, hq, _, _⟩ := commitLedger_grew fuel L _ ds limited hgrew
  obtain ⟨_, _, hact, _⟩ := prepare_some _ _ _ _ q hq
  obtain ⟨pm, pa, hpre, hstep⟩ := actAll_split _ _ _ _ _ _ _ hact
  obtain ⟨hrow, htouch⟩ := actAll_untouched _ _ _ _ _ hpre s.op.fact hfresh
  obtain ⟨hpass, _⟩ := act_fact_some _ _ _ _ _ hstep
  rw [htouch, hrow] at hpass
  simp [startPending, passes, hv] at hpass
  exact hpass.symm

/-! ## Examples -/

def exampleLedger : Ledger := ⟨exampleGraph, []⟩

-- Contradicting facts 0 and 2: both contradicted, one row, one event.
#guard (commitLedger 8 exampleLedger [] [Dispute.contra 2 0] true).graph.log.length == 2
#guard ((commitLedger 8 exampleLedger [] [Dispute.contra 2 0] true).graph.mem 0).truth ==
  Truth.contradicted
#guard ((commitLedger 8 exampleLedger [] [Dispute.contra 2 0] true).graph.mem 2).truth ==
  Truth.contradicted
#guard (commitLedger 8 exampleLedger [] [Dispute.contra 2 0] true).contras == [⟨0, 2, 2, none⟩]

def contested : Ledger := commitLedger 8 exampleLedger [] [Dispute.contra 2 0] true

def retractZero : Action :=
  Action.fact ⟨⟨0, none, some 2, none⟩, { contested.graph.mem 0 with mark := Mark.retracted }, true,
    false, false⟩

-- Resolving it releases both sides; retracting fact 0 instead closes the row and releases fact 2.
#guard ((commitLedger 8 contested [] [Dispute.resolve 0 2] true).graph.mem 2).truth ==
  Truth.needsVerification
#guard (commitLedger 8 contested [retractZero] [] true).contras == [⟨0, 2, 2, some 3⟩]
#guard ((commitLedger 8 contested [retractZero] [] true).graph.mem 2).truth == Truth.needsVerification
-- Contradicting a fact the same task retracts is refused, and nothing changes.
#guard (commitLedger 8 contested [retractZero] [Dispute.contra 0 1] true).graph.log.length == 2
-- Resolving a pair with no open row is refused.
#guard (commitLedger 8 exampleLedger [] [Dispute.resolve 0 1] true).graph.log.length == 1

/-! ## The clock on the ledger

`expire_due` calls `invalidate`, so a fact whose date has fallen due also closes its
contradictions, in the clock's own event. Partners left with no open row, and current, are set to
`needs_verification`; a rule among them is recomputed. The clock is never refused for size. -/

def clockWrites (L : Ledger) (m : Moment) : List Write :=
  (clockEdits L.graph m ++
      releaseAll (closeTouched (L.graph.log.length + 1) m.endedFacts L.contras)
        (foldWrites L.graph.mem (clockEdits L.graph m)) (partnersOf L.contras m.endedFacts)) ++
    recomputeAll
      (unclosed (openEdges m.startedEdges (closeEdges (L.graph.log.length + 1) m.endedEdges L.graph.links)))
      [] (rebasedOf m)
      (foldWrites L.graph.mem (clockEdits L.graph m ++
        releaseAll (closeTouched (L.graph.log.length + 1) m.endedFacts L.contras)
          (foldWrites L.graph.mem (clockEdits L.graph m)) (partnersOf L.contras m.endedFacts)))
      (rebasedOf m ++
        ((releaseAll (closeTouched (L.graph.log.length + 1) m.endedFacts L.contras)
          (foldWrites L.graph.mem (clockEdits L.graph m)) (partnersOf L.contras m.endedFacts)).filter
            (·.record.hasRule)).map (·.id))

def clockLinks (L : Ledger) (m : Moment) : List EdgeRow :=
  openEdges m.startedEdges (closeEdges (L.graph.log.length + 1) m.endedEdges L.graph.links)

def clockLedger (fuel : Nat) (L : Ledger) (m : Moment) : Ledger :=
  if m.quiet then L
  else
    ⟨{ mem := (commit fuel (unclosed (clockLinks L m)) [] L.graph.mem (clockWrites L m)).1
       rows := bump L.graph.rows (L.graph.log.length + 1)
         (commit fuel (unclosed (clockLinks L m)) [] L.graph.mem (clockWrites L m)).2
       revs := L.graph.revs
       log := L.graph.log ++ [⟨L.graph.log.length + 1, L.graph.log.length, [],
         (commit fuel (unclosed (clockLinks L m)) [] L.graph.mem (clockWrites L m)).2⟩]
       links := clockLinks L m },
      closeTouched (L.graph.log.length + 1) m.endedFacts L.contras⟩

theorem clockLedger_quiet (fuel : Nat) (L : Ledger) (m : Moment) (h : m.quiet = true) :
    clockLedger fuel L m = L := by
  simp [clockLedger, h]

/-- The clock is never refused: a moment with something due appends one event. -/
theorem clockLedger_appends (fuel : Nat) (L : Ledger) (m : Moment) (h : m.quiet = false) :
    (clockLedger fuel L m).graph.log.length = L.graph.log.length + 1 := by
  simp [clockLedger, h]

/-- A fact whose date has fallen due is left with no open contradiction. -/
theorem clockLedger_expire_closes (fuel : Nat) (L : Ledger) (m : Moment) (h : m.quiet = false)
    (i : Nat) (hi : i ∈ m.endedFacts) : stillContradicted (clockLedger fuel L m).contras i = false := by
  simp only [clockLedger, h, if_bool_false]
  exact expire_closes _ _ _ i hi

theorem clockLedger_keeps_closed_rows (fuel : Nat) (L : Ledger) (m : Moment) (k : Nat) (e : Contra)
    (he : L.contras[k]? = some e) (hc : e.closedBy.isSome = true) :
    (clockLedger fuel L m).contras[k]? = some e := by
  by_cases hq : m.quiet = true
  · rw [clockLedger_quiet fuel L m hq]
    exact he
  · simp only [clockLedger, clock_not_quiet hq, if_bool_false]
    exact closeTouched_keeps_closed_rows _ _ _ k e he hc

theorem clockLedger_replay (fuel : Nat) (L : Ledger) (m : Moment) (M0 : Memory)
    (h : L.graph.mem = replay M0 L.graph.log) :
    (clockLedger fuel L m).graph.mem = replay M0 (clockLedger fuel L m).graph.log := by
  by_cases hq : m.quiet = true
  · rw [clockLedger_quiet fuel L m hq]
    exact h
  · simp only [clockLedger, clock_not_quiet hq, if_bool_false]
    rw [replay_append, ← h]
    exact commit_replay _ _ _ _ _

theorem clockLedger_links (fuel : Nat) (L : Ledger) (m : Moment) (h : m.quiet = false) :
    (clockLedger fuel L m).graph.links = (clockEvent fuel L.graph m).links := by
  simp [clockLedger, clockEvent, h, clockLinks]

theorem clockLedger_acyclic (fuel : Nat) (L : Ledger) (m : Moment) (hA : Acyclic (unclosed L.graph.links)) :
    Acyclic (unclosed (clockLedger fuel L m).graph.links) := by
  by_cases hq : m.quiet = true
  · rw [clockLedger_quiet fuel L m hq]
    exact hA
  · rw [clockLedger_links fuel L m (clock_not_quiet hq)]
    exact clock_acyclic fuel L.graph m hA

theorem clockLedger_grows (fuel : Nat) (L : Ledger) (m : Moment) :
    L.graph.revs <+: (clockLedger fuel L m).graph.revs ∧
      L.graph.log <+: (clockLedger fuel L m).graph.log := by
  by_cases hq : m.quiet = true
  · rw [clockLedger_quiet fuel L m hq]
    exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · simp only [clockLedger, clock_not_quiet hq, if_bool_false]
    exact ⟨List.prefix_refl _, List.prefix_append _ _⟩

theorem clockLedger_chains (fuel : Nat) (L : Ledger) (m : Moment) (hc : Chains L.graph.revs L.graph.rows) :
    Chains (clockLedger fuel L m).graph.revs (clockLedger fuel L m).graph.rows := by
  by_cases hq : m.quiet = true
  · rw [clockLedger_quiet fuel L m hq]
    exact hc
  · simp only [clockLedger, clock_not_quiet hq, if_bool_false]
    exact chains_same_rev _ _ _ hc (bump_rev _ _ _)

/-! ## Histories of tasks and clock events, with contradiction rows -/

inductive Occurrence where
  | task (acts : List Action) (ds : List Dispute) (limited : Bool)
  | clock (m : Moment)

def ledgerRun (fuel : Nat) (L : Ledger) : List Occurrence → Ledger
  | [] => L
  | Occurrence.task acts ds limited :: os => ledgerRun fuel (commitLedger fuel L acts ds limited) os
  | Occurrence.clock m :: os => ledgerRun fuel (clockLedger fuel L m) os

/-- Proposition Replay over any history of tasks and clock events, contradiction rows included. -/
theorem ledgerRun_replay (fuel : Nat) (L : Ledger) (os : List Occurrence) (h : L.graph.log = []) :
    (ledgerRun fuel L os).graph.mem = replay L.graph.mem (ledgerRun fuel L os).graph.log := by
  have hinv : ∀ (V : Ledger) (us : List Occurrence), V.graph.mem = replay L.graph.mem V.graph.log →
      (ledgerRun fuel V us).graph.mem = replay L.graph.mem (ledgerRun fuel V us).graph.log := by
    intro V us hV
    induction us generalizing V with
    | nil => exact hV
    | cons u us ih =>
      cases u with
      | task acts ds limited => exact ih _ (commitLedger_replay fuel V acts ds limited L.graph.mem hV)
      | clock m => exact ih _ (clockLedger_replay fuel V m L.graph.mem hV)
  exact hinv L os (by rw [h]; rfl)

theorem ledgerRun_acyclic (fuel : Nat) (L : Ledger) (os : List Occurrence)
    (hA : Acyclic (unclosed L.graph.links)) : Acyclic (unclosed (ledgerRun fuel L os).graph.links) := by
  induction os generalizing L with
  | nil => exact hA
  | cons u us ih =>
    cases u with
    | task acts ds limited => exact ih _ (commitLedger_acyclic fuel L acts ds limited hA)
    | clock m => exact ih _ (clockLedger_acyclic fuel L m hA)

theorem ledgerRun_keeps_events (fuel : Nat) (L : Ledger) (os : List Occurrence) (i : Nat) (e : Entry)
    (h : L.graph.log[i]? = some e) : (ledgerRun fuel L os).graph.log[i]? = some e := by
  induction os generalizing L with
  | nil => exact h
  | cons u us ih =>
    cases u with
    | task acts ds limited => exact ih _ (prefix_get (commitLedger_grows fuel L acts ds limited).2 h)
    | clock m => exact ih _ (prefix_get (clockLedger_grows fuel L m).2 h)

theorem ledgerRun_keeps_revs (fuel : Nat) (L : Ledger) (os : List Occurrence) (i : Nat) (r : Rev)
    (h : L.graph.revs[i]? = some r) : (ledgerRun fuel L os).graph.revs[i]? = some r := by
  induction os generalizing L with
  | nil => exact h
  | cons u us ih =>
    cases u with
    | task acts ds limited => exact ih _ (prefix_get (commitLedger_grows fuel L acts ds limited).1 h)
    | clock m => exact ih _ (prefix_get (clockLedger_grows fuel L m).1 h)

theorem ledgerRun_chains (fuel : Nat) (L : Ledger) (os : List Occurrence)
    (hc : Chains L.graph.revs L.graph.rows) :
    Chains (ledgerRun fuel L os).graph.revs (ledgerRun fuel L os).graph.rows := by
  induction os generalizing L with
  | nil => exact hc
  | cons u us ih =>
    cases u with
    | task acts ds limited => exact ih _ (commitLedger_chains fuel L acts ds limited hc)
    | clock m => exact ih _ (clockLedger_chains fuel L m hc)

/-- A closed contradiction row never changes, over any history of tasks and clock events. -/
theorem ledgerRun_keeps_closed_rows (fuel : Nat) (L : Ledger) (os : List Occurrence) (k : Nat)
    (e : Contra) (he : L.contras[k]? = some e) (hc : e.closedBy.isSome = true) :
    (ledgerRun fuel L os).contras[k]? = some e := by
  induction os generalizing L with
  | nil => exact he
  | cons u us ih =>
    cases u with
    | task acts ds limited => exact ih _ (commitLedger_keeps_closed_rows fuel L acts ds limited k e he hc)
    | clock m => exact ih _ (clockLedger_keeps_closed_rows fuel L m k e he hc)

-- The clock expires fact 0 while it contradicts fact 2: the row closes in the clock's event and
-- fact 2 waits for a person.
#guard (clockLedger 8 contested endZero).contras == [⟨0, 2, 2, some 3⟩]
#guard ((clockLedger 8 contested endZero).graph.mem 2).truth == Truth.needsVerification
#guard ((clockLedger 8 contested endZero).graph.mem 0).mark == Mark.expired
#guard (clockLedger 8 contested quietMoment).graph.log.length == 2

end Cairn
