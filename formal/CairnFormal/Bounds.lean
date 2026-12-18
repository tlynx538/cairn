import CairnFormal.Maintain

/-! # What a commit may not do

Three gates from `docs/memory-model.tex`.

A new unclosed `DEPENDS_ON` edge is refused when it would close a cycle. Edges that are not
yet in effect still count.

An assistant task is refused, and the memory is left as it was, when the live dependency walk
would visit more than 2000 facts or a chain of 50 edges. A clock event is not refused.

Late news stores the older text as its own fact. The current fact's revision, state and truth
label stay as they are. -/

namespace Cairn

/-- Walking from a fact toward what it depends on. `live` is ignored: an edge that has not
started still counts. `Reaches es node start` means `start` reaches `node`. -/
inductive Reaches (es : List Dep) : Nat → Nat → Prop where
  | refl (i : Nat) : Reaches es i i
  | step (e : Dep) (he : e ∈ es) (h : Reaches es e.dependent s) :
      Reaches es e.prerequisite s

theorem Reaches.trans {es : List Dep} {start mid node : Nat}
    (h1 : Reaches es mid start) (h2 : Reaches es node mid) : Reaches es node start := by
  induction h2 with
  | refl => exact h1
  | step e he _ ih => exact Reaches.step e he (ih h1)

theorem Reaches.mono {es : List Dep} {e : Dep} {node start : Nat}
    (h : Reaches es node start) : Reaches (e :: es) node start := by
  induction h with
  | refl => exact Reaches.refl _
  | step edge he _ ih => exact Reaches.step edge (List.mem_cons_of_mem _ he) ih

/-- From the new prerequisite, the new dependent is already reachable. -/
def cycles (es : List Dep) (e : Dep) : Prop :=
  Reaches es e.dependent e.prerequisite

def Acyclic (es : List Dep) : Prop :=
  ∀ e ∈ es, ¬ cycles es e

theorem Reaches.of_added {es : List Dep} {e : Dep} {node start : Nat}
    (h : Reaches (e :: es) node start) :
    Reaches es node start ∨
      (Reaches es e.dependent start ∧ Reaches es node e.prerequisite) := by
  induction h with
  | refl i => exact Or.inl (Reaches.refl i)
  | step edge he _ ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases ih with h0 | h0
      · exact Or.inr ⟨h0, Reaches.refl _⟩
      · exact Or.inr ⟨h0.1, Reaches.refl _⟩
    · rcases ih with h0 | h0
      · exact Or.inl (Reaches.step edge hmem h0)
      · exact Or.inr ⟨h0.1, Reaches.step edge hmem h0.2⟩

/-- An edge that does not close a cycle can be added, and the graph stays acyclic. -/
theorem add_keeps_acyclic (es : List Dep) (e : Dep) (hA : Acyclic es) (hR : ¬ cycles es e) :
    Acyclic (e :: es) := by
  intro e' he' hc
  rcases List.mem_cons.mp he' with rfl | hmem
  · rcases Reaches.of_added hc with h0 | h0
    · exact hR h0
    · exact hR h0.2
  · rcases Reaches.of_added hc with h0 | h0
    · exact hA e' hmem h0
    · have hop : Reaches es e'.prerequisite e'.dependent :=
        Reaches.step e' hmem (Reaches.refl e'.dependent)
      exact hR ((h0.2.trans hop).trans h0.1)

/-- An edge that does close a cycle is refused: adding it leaves a cycle. -/
theorem blocked_is_cyclic (es : List Dep) (e : Dep) (h : cycles es e) : ¬ Acyclic (e :: es) := by
  intro hA
  exact hA e (by simp) (Reaches.mono h)

theorem self_edge_refused (i : Nat) (live : Bool) : ¬ Acyclic [⟨i, i, live⟩] :=
  blocked_is_cyclic [] ⟨i, i, live⟩ (Reaches.refl i)

/-- Not-yet-in-effect edges count. Fact 0 depends on fact 1 through a waiting edge, so the
opposite edge is a cycle. -/
theorem waiting_edge_blocks : cycles [⟨0, 1, false⟩] ⟨1, 0, true⟩ :=
  Reaches.step ⟨0, 1, false⟩ (by simp) (Reaches.refl 0)

/-- A live walk from `start` to `node` of `n` edges, following dependents. This is the walk
the size check measures. An edge counts only while `live`. -/
inductive Walk (es : List Dep) : Nat → Nat → Nat → Prop where
  | zero (i : Nat) : Walk es i i 0
  | step (e : Dep) (he : e ∈ es) (hl : e.live = true) (h : Walk es e.dependent j n) :
      Walk es e.prerequisite j (n + 1)

def stepOnce : List Dep → List Nat → List Nat
  | [], _ => []
  | e :: es, front =>
    if e.live && front.elem e.prerequisite then
      e.dependent :: stepOnce es front
    else
      stepOnce es front

def hops : Nat → List Dep → List Nat → List Nat
  | 0, _, front => front
  | n + 1, es, front => hops n es (stepOnce es front)

def insertAll (seen : List Nat) : List Nat → List Nat
  | [] => seen
  | j :: js => if seen.contains j then insertAll seen js else insertAll (seen ++ [j]) js

/-- Facts at distance at most `steps`, without duplicates. -/
def accumulate (steps : Nat) (es : List Dep) (front seen : List Nat) : List Nat :=
  match steps with
  | 0 => insertAll seen front
  | steps + 1 => accumulate steps es (stepOnce es front) (insertAll seen front)

def overSize (es : List Dep) (seeds : List Nat) : Bool :=
  decide ((accumulate 50 es seeds []).length > 2000) || !(hops 50 es seeds).isEmpty

/-- `true` refuses the task and writes nothing. A clock event passes `limited = false`. -/
def commitGated (limited : Bool) (es : List Dep) (seeds : List Nat) (fuel : Nat)
    (restated : List Nat) (M : Memory) (edits : List Write) : Memory × List Write :=
  if limited && overSize es seeds then (M, []) else commit fuel es restated M edits

theorem cond_and (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases b <;> simp at h
  · cases b
    · simp at h
    · exact ⟨rfl, rfl⟩

/-- A `Bool` condition elaborates to `c = true`. Once `c` is `false`, the else branch remains. -/
theorem if_bool_false {α : Type} (a b : α) : (if false = true then a else b) = b :=
  ite_eq_right Bool.false_ne_true

/-- Once the condition is `true`, the then branch remains. -/
theorem if_bool_true {α : Type} (a b : α) : (if true = true then a else b) = a :=
  ite_eq_left rfl

theorem mem_stepOnce (es : List Dep) (front : List Nat) (j : Nat) :
    j ∈ stepOnce es front ↔ ∃ e ∈ es, e.live = true ∧ e.prerequisite ∈ front ∧ e.dependent = j := by
  induction es with
  | nil => simp [stepOnce]
  | cons e es ih =>
    rw [stepOnce]
    cases hcond : e.live && front.elem e.prerequisite
    · rw [if_bool_false, ih]
      constructor
      · rintro ⟨e', he', hl, hp, hd⟩
        exact ⟨e', List.mem_cons_of_mem _ he', hl, hp, hd⟩
      · rintro ⟨e', he', hl, hp, hd⟩
        cases List.mem_cons.mp he' with
        | inl heq =>
          have : (e.live && front.elem e.prerequisite) = true := by
            subst heq
            rw [hl, List.elem_iff.mpr hp]
            rfl
          exact absurd this (Bool.eq_false_iff.mp hcond)
        | inr hmem => exact ⟨e', hmem, hl, hp, hd⟩
    · rw [if_bool_true]
      obtain ⟨hl, hc⟩ := cond_and _ _ hcond
      have hp : e.prerequisite ∈ front := List.elem_iff.mp hc
      constructor
      · intro hj
        rw [List.mem_cons] at hj
        cases hj with
        | inl hd => exact ⟨e, by simp, hl, hp, hd.symm⟩
        | inr hj =>
          rcases ih.mp hj with ⟨e', he', hl', hp', hd⟩
          exact ⟨e', List.mem_cons_of_mem _ he', hl', hp', hd⟩
      · rintro ⟨e', he', hl', hp', hd⟩
        cases List.mem_cons.mp he' with
        | inl heq =>
          subst heq
          rw [List.mem_cons]
          exact Or.inl hd.symm
        | inr hmem =>
          rw [List.mem_cons]
          exact Or.inr (ih.mpr ⟨e', hmem, hl', hp', hd⟩)

theorem mem_hops (n : Nat) (es : List Dep) (front : List Nat) (j : Nat) :
    j ∈ hops n es front ↔ ∃ i ∈ front, Walk es i j n := by
  induction n generalizing front with
  | zero =>
    simp [hops]
    constructor
    · intro hj
      exact ⟨j, hj, Walk.zero j⟩
    · rintro ⟨i, hi, hw⟩
      cases hw
      exact hi
  | succ n ih =>
    rw [hops]
    simp only [ih, mem_stepOnce]
    constructor
    · rintro ⟨_, ⟨e, he, hl, hp, rfl⟩, hw⟩
      exact ⟨e.prerequisite, hp, Walk.step e he hl hw⟩
    · rintro ⟨_, hi, hw⟩
      cases hw with
      | step e he hl hw =>
        exact ⟨e.dependent, ⟨e, he, hl, hi, rfl⟩, hw⟩

theorem insertAll_mem (seen js : List Nat) (j : Nat) :
    j ∈ insertAll seen js ↔ j ∈ seen ∨ j ∈ js := by
  induction js generalizing seen with
  | nil => simp [insertAll]
  | cons k js ih =>
    unfold insertAll
    split
    · rename_i hc
      have hk : k ∈ seen := List.contains_iff_mem.mp hc
      rw [ih]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | hjs
          · exact Or.inl hk
          · exact Or.inr hjs
    · rw [ih]
      constructor
      · intro h
        rw [List.mem_append, List.mem_singleton] at h
        rcases h with (h | rfl) | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro h
        rcases h with h | h
        · rw [List.mem_append]
          exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp h with rfl | hjs
          · rw [List.mem_append, List.mem_singleton]
            exact Or.inl (Or.inr rfl)
          · exact Or.inr hjs

theorem nodup_concat (l : List Nat) (a : Nat) (hl : l.Nodup) (ha : a ∉ l) : (l ++ [a]).Nodup := by
  refine List.nodup_append.mpr ⟨hl, ?_, ?_⟩
  · simp
  · intro x hx b hb
    simp at hb
    subst hb
    intro hxeq
    exact ha (hxeq ▸ hx)

theorem insertAll_nodup (seen js : List Nat) (h : seen.Nodup) : (insertAll seen js).Nodup := by
  induction js generalizing seen with
  | nil => simpa [insertAll] using h
  | cons k js ih =>
    unfold insertAll
    split
    · exact ih _ h
    · rename_i hc
      have hk : k ∉ seen := fun hin => hc (List.contains_iff_mem.mpr hin)
      exact ih _ (nodup_concat seen k h hk)

theorem accumulate_mem (steps : Nat) (es : List Dep) (front seen : List Nat) (j : Nat) :
    j ∈ accumulate steps es front seen ↔
      j ∈ seen ∨ ∃ k, k ≤ steps ∧ j ∈ hops k es front := by
  induction steps generalizing front seen with
  | zero =>
    rw [accumulate, insertAll_mem]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨0, Nat.le_refl _, by simpa [hops] using h⟩
    · rintro (h | ⟨k, hk, hj⟩)
      · exact Or.inl h
      · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        exact Or.inr (by simpa [hops] using hj)
  | succ steps ih =>
    rw [accumulate, ih, insertAll_mem]
    constructor
    · rintro ((h | h) | ⟨k, hk, hj⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, Nat.zero_le _, by simpa [hops] using h⟩
      · exact Or.inr ⟨k + 1, Nat.succ_le_succ hk, by simpa [hops] using hj⟩
    · rintro (h | ⟨k, hk, hj⟩)
      · exact Or.inl (Or.inl h)
      · cases k with
        | zero =>
          exact Or.inl (Or.inr (by simpa [hops] using hj))
        | succ k =>
          exact Or.inr ⟨k, Nat.le_of_succ_le_succ hk, by simpa [hops] using hj⟩

/-- Some seed reaches a fact by 50 live edges. That is `max(d) ≥ 50` in the server's count. -/
def tooDeep (es : List Dep) (seeds : List Nat) : Prop :=
  ∃ s ∈ seeds, ∃ j, Walk es s j 50

/-- A fact the size check would count: a seed, or a fact within 50 live edges of one. -/
def reached (es : List Dep) (seeds : List Nat) (j : Nat) : Prop :=
  ∃ s ∈ seeds, ∃ n, n ≤ 50 ∧ Walk es s j n

theorem tooDeep_iff (es : List Dep) (seeds : List Nat) :
    tooDeep es seeds ↔ (hops 50 es seeds).isEmpty = false := by
  constructor
  · rintro ⟨s, hs, j, hw⟩
    have hj : j ∈ hops 50 es seeds := (mem_hops 50 es seeds j).mpr ⟨s, hs, hw⟩
    have hne : hops 50 es seeds ≠ [] := by
      intro hempty
      simp [hempty] at hj
    have hnot : ¬ (hops 50 es seeds).isEmpty = true := by
      intro h
      exact hne (List.isEmpty_iff.mp h)
    exact Bool.eq_false_iff.mpr hnot
  · intro hem
    have hne : hops 50 es seeds ≠ [] := by
      intro hnil
      have : (hops 50 es seeds).isEmpty = true := List.isEmpty_iff.mpr hnil
      simp [hem] at this
    rcases List.exists_mem_of_ne_nil _ hne with ⟨j, hj⟩
    rcases (mem_hops 50 es seeds j).mp hj with ⟨s, hs, hw⟩
    exact ⟨s, hs, j, hw⟩

theorem measure_iff (es : List Dep) (seeds : List Nat) (j : Nat) :
    j ∈ accumulate 50 es seeds [] ↔ reached es seeds j := by
  rw [accumulate_mem]
  simp
  constructor
  · rintro ⟨k, hk, hj⟩
    rcases (mem_hops k es seeds j).mp hj with ⟨s, hs, hw⟩
    exact ⟨s, hs, k, hk, hw⟩
  · rintro ⟨s, hs, n, hn, hw⟩
    exact ⟨n, hn, (mem_hops n es seeds j).mpr ⟨s, hs, hw⟩⟩

theorem accumulate_nodup (steps : Nat) (es : List Dep) (front seen : List Nat) (h : seen.Nodup) :
    (accumulate steps es front seen).Nodup := by
  induction steps generalizing front seen with
  | zero => simpa [accumulate] using insertAll_nodup seen front h
  | succ steps ih =>
    simpa [accumulate] using ih (stepOnce es front) (insertAll seen front) (insertAll_nodup seen front h)

theorem walk_downstream {es : List Dep} {start node n : Nat} (h : Walk es start node n) :
    Downstream es node start := by
  induction h with
  | zero => exact Downstream.refl _
  | step e he hl _ ih =>
    exact Downstream.trans ih (Downstream.step e he hl (Downstream.refl _))

/-- Every fact the size check counts is in the live cone of the seeds. -/
theorem measured_downstream (es : List Dep) (seeds : List Nat) (j : Nat)
    (h : j ∈ accumulate 50 es seeds []) : ∃ s ∈ seeds, Downstream es j s := by
  rcases (measure_iff es seeds j).mp h with ⟨s, hs, _, _, hw⟩
  exact ⟨s, hs, walk_downstream hw⟩

theorem wide_means_many (es : List Dep) (seeds : List Nat)
    (h : (accumulate 50 es seeds []).length > 2000) :
    ∃ span : List Nat, span.Nodup ∧ span.length > 2000 ∧ ∀ i ∈ span, reached es seeds i := by
  refine ⟨accumulate 50 es seeds [], ?_, h, ?_⟩
  · exact accumulate_nodup 50 es seeds [] (by simp)
  · intro i hi
    exact (measure_iff es seeds i).mp hi

theorem overSize_of_deep (es : List Dep) (seeds : List Nat) (h : tooDeep es seeds) :
    overSize es seeds = true := by
  have hem : (hops 50 es seeds).isEmpty = false := (tooDeep_iff es seeds).mp h
  rw [overSize, hem, Bool.not_false]
  exact Bool.or_true _

theorem overSize_of_wide (es : List Dep) (seeds : List Nat)
    (h : (accumulate 50 es seeds []).length > 2000) : overSize es seeds = true := by
  have hd : decide ((accumulate 50 es seeds []).length > 2000) = true :=
    decide_eq_true_eq.mpr h
  rw [overSize, hd, Bool.true_or]

theorem deep_refuses (es : List Dep) (seeds : List Nat) (fuel : Nat) (restated : List Nat)
    (M : Memory) (edits : List Write) (h : tooDeep es seeds) :
    commitGated true es seeds fuel restated M edits = (M, []) := by
  rw [commitGated, overSize_of_deep es seeds h, Bool.and_true, if_bool_true]

theorem wide_refuses (es : List Dep) (seeds : List Nat) (fuel : Nat) (restated : List Nat)
    (M : Memory) (edits : List Write) (h : (accumulate 50 es seeds []).length > 2000) :
    commitGated true es seeds fuel restated M edits = (M, []) := by
  rw [commitGated, overSize_of_wide es seeds h, Bool.and_true, if_bool_true]

/-- The clock is not asked to retry. The bound does not refuse the event. -/
theorem clock_runs (es : List Dep) (seeds : List Nat) (fuel : Nat) (restated : List Nat)
    (M : Memory) (edits : List Write) :
    commitGated false es seeds fuel restated M edits = commit fuel es restated M edits := by
  rw [commitGated, Bool.false_and, if_bool_false]

/-- `n` live edges in a line: fact `k + 1` depends on fact `k`. -/
def chain (n : Nat) : List Dep :=
  (List.range n).map fun k => ⟨k + 1, k, true⟩

theorem chain_succ (n : Nat) : chain (n + 1) = chain n ++ [⟨n + 1, n, true⟩] := by
  simp [chain, List.range_succ]

theorem stepOnce_append (a b : List Dep) (front : List Nat) :
    stepOnce (a ++ b) front = stepOnce a front ++ stepOnce b front := by
  induction a with
  | nil => simp [stepOnce]
  | cons e es ih =>
    rw [List.cons_append, stepOnce, stepOnce, ih]
    cases e.live && front.elem e.prerequisite <;> simp

theorem stepOnce_nil_front (es : List Dep) : stepOnce es [] = [] := by
  induction es with
  | nil => simp [stepOnce]
  | cons _ es ih =>
    rw [stepOnce, List.elem_nil, Bool.and_false, if_bool_false]
    exact ih

theorem hops_nil (k : Nat) (es : List Dep) : hops k es [] = [] := by
  induction k with
  | zero => simp [hops]
  | succ k ih => rw [hops, stepOnce_nil_front, ih]

theorem elem_singleton_false {a b : Nat} (h : a ≠ b) : List.elem a [b] = false := by
  rw [List.elem]
  cases hab : a == b
  · rfl
  · exact absurd (beq_iff_eq.mp hab) h

theorem elem_singleton_true (a : Nat) : List.elem a [a] = true := by
  rw [List.elem]
  simp

theorem step_beyond (n i : Nat) (h : n ≤ i) : stepOnce (chain n) [i] = [] := by
  induction n generalizing i with
  | zero => simp [chain, stepOnce]
  | succ n ih =>
    rw [chain_succ, stepOnce_append, ih _ (Nat.le_of_succ_le h), stepOnce,
      elem_singleton_false (Nat.ne_of_lt (Nat.lt_of_succ_le h)), Bool.and_false, if_bool_false,
      stepOnce]
    simp

theorem step_at (n i : Nat) (hi : i < n) : stepOnce (chain n) [i] = [i + 1] := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [chain_succ, stepOnce_append]
    by_cases hlt : i < n
    · rw [ih i hlt, stepOnce, elem_singleton_false (Nat.ne_of_lt hlt).symm, Bool.and_false,
        if_bool_false, stepOnce]
      simp
    · have hi' : i = n := by omega
      subst hi'
      rw [step_beyond i i (Nat.le_refl i), stepOnce, elem_singleton_true i, Bool.and_true,
        if_bool_true, stepOnce]
      simp

/-- `m` steps from fact `i` along a line land on fact `i + m`, when the line is long enough. -/
theorem hops_from (n i m : Nat) (h : i + m ≤ n) : hops m (chain n) [i] = [i + m] := by
  induction m generalizing i with
  | zero => simp [hops]
  | succ m ih =>
    rw [hops, step_at n i (by omega)]
    simpa [Nat.add_right_comm, Nat.add_assoc] using ih (i + 1) (by omega)

theorem hops_succ_front (k : Nat) (es : List Dep) (front : List Nat) :
    hops (k + 1) es front = stepOnce es (hops k es front) := by
  induction k generalizing front with
  | zero => simp [hops]
  | succ k ih =>
    rw [hops, ih (stepOnce es front)]
    simp [hops]

theorem hops_over (n : Nat) : hops (n + 1) (chain n) [0] = [] := by
  rw [hops_succ_front, hops_from n 0 n (by simp)]
  simpa using step_beyond n n (Nat.le_refl n)

theorem accumulate_nil (k : Nat) (es : List Dep) (seen : List Nat) :
    accumulate k es [] seen = seen := by
  induction k generalizing seen with
  | zero => simp [accumulate, insertAll]
  | succ k ih =>
    rw [accumulate, stepOnce_nil_front, insertAll]
    exact ih seen

theorem range_insert (i : Nat) : insertAll (List.range i) [i] = List.range (i + 1) := by
  have hc : (List.range i).contains i = false := by
    rw [Bool.eq_false_iff]
    intro hin
    exact Nat.lt_irrefl i (List.mem_range.mp (List.contains_iff_mem.mp hin))
  rw [insertAll, hc, if_bool_false, insertAll]
  exact (List.range_succ).symm

theorem accumulate_from (k i n : Nat) (hi : i ≤ n) (hk : n ≤ i + k) :
    accumulate k (chain n) [i] (List.range i) = List.range (n + 1) := by
  induction k generalizing i with
  | zero =>
    have : i = n := by omega
    subst this
    simp [accumulate, range_insert]
  | succ k ih =>
    by_cases hlt : i < n
    · rw [accumulate, range_insert, step_at n i hlt]
      exact ih (i + 1) (by omega) (by omega)
    · have : i = n := by omega
      subst this
      rw [accumulate, range_insert, step_beyond i i (Nat.le_refl i), accumulate_nil]

theorem chain_fifty_blocked : overSize (chain 50) [0] = true := by
  have hem : (hops 50 (chain 50) [0]).isEmpty = false := by
    rw [hops_from 50 0 50 (by simp)]
    simp [List.isEmpty]
  rw [overSize, hem]
  exact Bool.or_true _

theorem chain_forty_nine_allowed : overSize (chain 49) [0] = false := by
  have hlist : accumulate 50 (chain 49) [0] [] = List.range 50 := by
    simpa using accumulate_from 50 0 49 (Nat.zero_le _) (by omega)
  have hlen : (accumulate 50 (chain 49) [0] []).length = 50 := by
    rw [hlist, List.length_range]
  have hem : (hops 50 (chain 49) [0]).isEmpty = true := by
    rw [List.isEmpty_iff, hops_over]
  rw [overSize, hlen, hem, Bool.not_true, Bool.or_false]
  decide

/-- A waiting edge is invisible to the size walk. The same edge still blocks a cycle. -/
theorem waiting_not_oversized : overSize [⟨1, 0, false⟩] [0] = false := by
  have hstep : stepOnce [⟨1, 0, false⟩] [0] = [] := by
    rw [stepOnce, Bool.false_and, if_bool_false, stepOnce]
  have hacc : accumulate 50 [⟨1, 0, false⟩] [0] [] = [0] := by
    rw [accumulate, hstep, insertAll]
    simp
    exact accumulate_nil 49 [⟨1, 0, false⟩] [0]
  have hhops : (hops 50 [⟨1, 0, false⟩] [0]).isEmpty = true := by
    rw [hops, hstep, hops_nil, List.isEmpty_iff]
  rw [overSize, hacc, hhops, Bool.not_true, Bool.or_false]
  decide

/-- The current fact, the part late news has to leave alone. -/
structure Current where
  occurred : Option Nat
  revision : Nat
  truth : Truth
  phase : Phase
  deriving DecidableEq

def earlier (current submitted : Option Nat) : Bool :=
  match current, submitted with
  | some c, some s => decide (s < c)
  | _, _ => false

def reviseCurrent (c : Current) (submitted : Option Nat) (revision : Nat) (truth : Truth)
    (phase : Phase) : Current :=
  if earlier c.occurred submitted then c else { c with revision := revision, truth := truth, phase := phase }

/-- The older text, stored beside the current fact. -/
structure Archived where
  mark : Mark
  validTo : Nat
  relatedTo : Nat
  deriving DecidableEq

def archiveLate (current occurred : Nat) : Archived where
  mark := Mark.late
  validTo := occurred
  relatedTo := current

theorem late_keeps_current (rev : Nat) (truth : Truth) (phase : Phase) (t s revision : Nat)
    (truth' : Truth) (phase' : Phase) (hs : s < t) :
    reviseCurrent ⟨some t, rev, truth, phase⟩ (some s) revision truth' phase' =
      ⟨some t, rev, truth, phase⟩ := by
  simp [reviseCurrent, earlier, hs]

theorem same_time_rewrites (rev revision : Nat) (truth truth' : Truth) (phase phase' : Phase) (t : Nat) :
    reviseCurrent ⟨some t, rev, truth, phase⟩ (some t) revision truth' phase' =
      ⟨some t, revision, truth', phase'⟩ := by
  simp [reviseCurrent, earlier]

theorem unknown_current_rewrites (rev revision : Nat) (truth truth' : Truth) (phase phase' : Phase)
    (s : Nat) :
    reviseCurrent ⟨none, rev, truth, phase⟩ (some s) revision truth' phase' =
      ⟨none, revision, truth', phase'⟩ := by
  simp [reviseCurrent, earlier]

theorem unknown_submission_rewrites (rev revision : Nat) (truth truth' : Truth) (phase phase' : Phase)
    (t : Nat) :
    reviseCurrent ⟨some t, rev, truth, phase⟩ none revision truth' phase' =
      ⟨some t, revision, truth', phase'⟩ := by
  simp [reviseCurrent, earlier]

theorem archive_is_late (i t : Nat) : (archiveLate i t).mark = Mark.late := rfl

theorem archive_ends_when_current_occurred (i t : Nat) : (archiveLate i t).validTo = t := rfl

theorem archive_points_at_current (i t : Nat) : (archiveLate i t).relatedTo = i := rfl

end Cairn
