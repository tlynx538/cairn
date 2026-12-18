import CairnFormal.Bounds

/-! # A filter has a complete answer

`Proposition Complete filter` of `docs/memory-model.tex`, as `find_facts` in
`server/cairn/retrieval.py` runs it.

A query is a conjunction of conditions on the stored fields of a fact. Without `valid_at` it reads
the current facts: not retracted, expired or late, and inside their validity interval now. With
`valid_at = t` it asks about another day: it reads facts that are current or expired, and keeps
those whose interval contains `t`. The rows come in `(entity, key)` order, which the database index
gives; the model takes the table in that order.

The rows, the total and the event number are read in one snapshot. A page carries that event
number. A cursor carries the query and the event number of the first page. When the event number
has changed, the page says so, offers no next cursor and is not a last page, so pages from two
event numbers never finish one answer.

Proved here: the answer is exactly the matching facts; the total is their number, without
duplicates; reading every page of an unchanged memory returns the whole answer once, in order; a
page read at another event number cannot finish the answer. -/

namespace Cairn

/-- The stored fields a filter can see. `entity` and `key` also give the order. -/
structure FactRow where
  id : Nat
  entity : Nat
  key : Nat
  type : Nat
  state : Option Phase
  waitingOn : Option Nat
  owner : Option Nat
  topic : Option Nat
  truth : Truth
  dueOn : Option Nat
  verifiedAt : Option Nat
  validFrom : Option Nat
  validTo : Option Nat
  mark : Mark
  sources : List Nat
  deriving DecidableEq, Repr

def FactRow.ekey (f : FactRow) : Nat × Nat := (f.entity, f.key)

/-- `[a, b)`, a missing end read as infinite. -/
def inInterval (f : FactRow) (t : Nat) : Bool :=
  (match f.validFrom with
    | none => true
    | some a => decide (a ≤ t)) &&
  (match f.validTo with
    | none => true
    | some b => decide (t < b))

/-- `holds_n(f, t)` of the model. -/
def holdsAt (f : FactRow) (t : Nat) : Bool :=
  f.mark == Mark.clear && inInterval f t

/-- The conditions of `FILTERS`. A missing field never meets `due_before`, as in SQL.
`other` stands for `entity_prefix` and `related_by`: any condition on the row. -/
inductive Cond where
  | entity (e : Nat)
  | key (k : Nat)
  | type (k : Nat)
  | state (s : Phase)
  | waitingOn (w : Nat)
  | owner (o : Nat)
  | topic (t : Nat)
  | truth (a : Truth)
  | dueBefore (t : Nat)
  | unverifiedSince (t : Nat)
  | source (refs : List Nat)
  | other (p : FactRow → Bool)

def Cond.eval : Cond → FactRow → Bool
  | Cond.entity e, f => f.entity == e
  | Cond.key k, f => f.key == k
  | Cond.type k, f => f.type == k
  | Cond.state s, f => f.state == some s
  | Cond.waitingOn w, f => f.waitingOn == some w
  | Cond.owner o, f => f.owner == some o
  | Cond.topic t, f => f.topic == some t
  | Cond.truth a, f => f.truth == a
  | Cond.dueBefore t, f =>
    match f.dueOn with
    | some d => decide (d < t)
    | none => false
  | Cond.unverifiedSince t, f =>
    match f.verifiedAt with
    | some v => decide (v < t)
    | none => true
  | Cond.source refs, f => f.sources.any refs.contains
  | Cond.other p, f => p f

/-- All conditions must hold. `validAt` is kept apart because it also changes which rows are read. -/
structure Query where
  conds : List Cond
  validAt : Option Nat

def Query.pred (q : Query) (f : FactRow) : Bool :=
  q.conds.all (fun c => c.eval f) &&
    match q.validAt with
    | none => true
    | some t => inInterval f t

/-- The rows the query reads from: `kg.current`, or with `valid_at` the current and expired rows. -/
def visible (now : Nat) (validAt : Option Nat) (f : FactRow) : Bool :=
  match validAt with
  | none => holdsAt f now
  | some _ => f.mark == Mark.clear || f.mark == Mark.expired

/-- The memory as one read sees it: the fact rows in `(entity, key)` order, the head and the time. -/
structure Snapshot where
  table : List FactRow
  head : Nat
  now : Nat

def results (D : Snapshot) (q : Query) : List FactRow :=
  D.table.filter fun f => visible D.now q.validAt f && q.pred f

/-! ## The answer is exactly the matching facts -/

theorem mem_results (D : Snapshot) (q : Query) (f : FactRow) :
    f ∈ results D q ↔ f ∈ D.table ∧ visible D.now q.validAt f = true ∧ q.pred f = true := by
  simp [results, List.mem_filter, Bool.and_eq_true]

/-- Proposition Complete filter, for a read about now: the answer is
`{ f ∈ C_n(now) | P(f) }`. -/
theorem find_now (D : Snapshot) (q : Query) (hq : q.validAt = none) (f : FactRow) :
    f ∈ results D q ↔ f ∈ D.table ∧ holdsAt f D.now = true ∧ q.conds.all (fun c => c.eval f) = true := by
  rw [mem_results]
  simp [visible, Query.pred, hq]

/-- A read about another day `t`: a fact that is current or expired now and whose interval
contains `t`. An expired fact that held at `t` is in the answer; a retracted or late one is not. -/
theorem find_at (D : Snapshot) (q : Query) (t : Nat) (hq : q.validAt = some t) (f : FactRow) :
    f ∈ results D q ↔ f ∈ D.table ∧ (f.mark = Mark.clear ∨ f.mark = Mark.expired) ∧
      inInterval f t = true ∧ q.conds.all (fun c => c.eval f) = true := by
  rw [mem_results]
  simp [visible, Query.pred, hq]
  intro _ _
  exact And.comm

theorem results_nodup (D : Snapshot) (q : Query) (h : D.table.Nodup) : (results D q).Nodup :=
  h.sublist List.filter_sublist

/-! ## Pages -/

/-- `(entity, key)` order, as `COLLATE "C"` on the pair. -/
def lexLt (a b : Nat × Nat) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))

theorem lexLt_irrefl (a : Nat × Nat) : lexLt a a = false := by
  simp [lexLt]

theorem lexLt_asymm (a b : Nat × Nat) (h : lexLt a b = true) : lexLt b a = false := by
  simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [lexLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

/-- The table in strictly increasing `(entity, key)` order: the order of the index, and each
`(entity, key)` names one fact. -/
def Ordered (rows : List FactRow) : Prop :=
  rows.Pairwise fun a b => lexLt a.ekey b.ekey = true

structure Cursor where
  query : Nat
  last : Nat × Nat
  seen : Nat
  deriving DecidableEq, Repr

structure Page where
  rows : List FactRow
  total : Nat
  complete : Bool
  next : Option Cursor
  asOf : Nat
  lastPage : Option Bool
  restart : Bool

def afterKey (k : Nat × Nat) (f : FactRow) : Bool :=
  lexLt k f.ekey

/-- One call of `find_facts`. `qid` is the query as the cursor records it. `none`: the cursor
belongs to a different query. -/
def readPage (D : Snapshot) (q : Query) (qid limit : Nat) : Option Cursor → Option Page
  | none =>
    some ⟨(results D q).take limit, (results D q).length, !decide (limit < (results D q).length),
      if limit < (results D q).length then
        ((results D q).take limit).getLast?.map fun r => ⟨qid, r.ekey, D.head⟩
      else none,
      D.head, none, false⟩
  | some c =>
    if c.query ≠ qid then none
    else if c.seen = D.head then
      some ⟨((results D q).filter (afterKey c.last)).take limit, (results D q).length, false,
        if limit < ((results D q).filter (afterKey c.last)).length then
          (((results D q).filter (afterKey c.last)).take limit).getLast?.map
            fun r => ⟨qid, r.ekey, c.seen⟩
        else none,
        D.head, some !decide (limit < ((results D q).filter (afterKey c.last)).length), false⟩
    else
      some ⟨((results D q).filter (afterKey c.last)).take limit, (results D q).length, false,
        none, D.head, some false, true⟩

/-- Follow the next cursors until there is none. -/
def readFrom (D : Snapshot) (q : Query) (qid limit : Nat) : Nat → Option Cursor → List FactRow
  | 0, _ => []
  | fuel + 1, c =>
    match readPage D q qid limit c with
    | none => []
    | some p =>
      p.rows ++
        match p.next with
        | none => []
        | some c' => readFrom D q qid limit fuel (some c')

theorem ordered_results (D : Snapshot) (q : Query) (h : Ordered D.table) : Ordered (results D q) :=
  h.sublist List.filter_sublist

/-- After the cursor at `a`, only the rows past `a` remain. -/
theorem filter_after_split (A B : List FactRow) (a : FactRow) (h : Ordered (A ++ a :: B)) :
    (A ++ a :: B).filter (afterKey a.ekey) = B := by
  unfold Ordered at h
  rw [List.pairwise_append] at h
  obtain ⟨_, hB, hAB⟩ := h
  rw [List.pairwise_cons] at hB
  obtain ⟨haB, hB'⟩ := hB
  rw [List.filter_append, List.filter_cons]
  have hA : A.filter (afterKey a.ekey) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := hAB x hx a List.mem_cons_self
    simp [afterKey, lexLt_asymm _ _ this]
  have hBall : B.filter (afterKey a.ekey) = B := by
    rw [List.filter_eq_self]
    intro y hy
    exact haB y hy
  rw [hA, hBall]
  simp [afterKey, lexLt_irrefl]

theorem split_last (rows : List FactRow) (h : rows ≠ []) :
    ∃ R0 b, rows = R0 ++ [b] ∧ rows.getLast? = some b :=
  ⟨rows.dropLast, rows.getLast h, (List.dropLast_concat_getLast h).symm, List.getLast?_eq_some_getLast h⟩

theorem take_ne_nil (B : List FactRow) (limit : Nat) (hl : 0 < limit) (hm : limit < B.length) :
    B.take limit ≠ [] := by
  intro hnil
  rcases List.take_eq_nil_iff.mp hnil with h | h
  · omega
  · rw [h] at hm
    simp at hm

/-- From a cursor at `a`, with the rest of the answer `B`, the remaining pages return `B`. -/
theorem readFrom_rest (D : Snapshot) (q : Query) (qid limit : Nat) (hl : 0 < limit)
    (hord : Ordered (results D q)) :
    ∀ (fuel : Nat) (A B : List FactRow) (a : FactRow), results D q = A ++ a :: B →
      B.length < fuel → readFrom D q qid limit fuel (some ⟨qid, a.ekey, D.head⟩) = B := by
  intro fuel
  induction fuel with
  | zero => intro A B a _ hf; omega
  | succ fuel ih =>
    intro A B a hsplit hf
    have hrest : (results D q).filter (afterKey a.ekey) = B := by
      rw [hsplit]
      exact filter_after_split A B a (hsplit ▸ hord)
    simp only [readFrom, readPage, ne_eq, not_true_eq_false, ite_false, ite_true, hrest]
    by_cases hm : limit < B.length
    · obtain ⟨R0, b, hrows, hlast⟩ := split_last (B.take limit) (take_ne_nil B limit hl hm)
      simp only [hm, ite_true, hlast, Option.map_some]
      have hB : B = R0 ++ b :: B.drop limit := by
        have := List.take_append_drop limit B
        rw [hrows] at this
        simp at this
        exact this.symm
      have hsplit' : results D q = (A ++ a :: R0) ++ b :: B.drop limit := by
        rw [hsplit]
        conv => lhs; rw [hB]
        simp
      have hlen : (B.drop limit).length < fuel := by
        simp
        omega
      rw [ih (A ++ a :: R0) (B.drop limit) b hsplit' hlen]
      exact List.take_append_drop limit B
    · simp only [hm, ite_false]
      rw [List.take_of_length_le (by omega), List.append_nil]

/-- Reading every page of an unchanged memory returns the whole answer, once each, in order. -/
theorem pages_complete (D : Snapshot) (q : Query) (qid limit fuel : Nat) (hl : 0 < limit)
    (hord : Ordered D.table) (hf : (results D q).length < fuel) :
    readFrom D q qid limit fuel none = results D q := by
  have hres := ordered_results D q hord
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [readFrom, readPage]
    by_cases hm : limit < (results D q).length
    · obtain ⟨R0, b, hrows, hlast⟩ :=
        split_last ((results D q).take limit) (take_ne_nil _ limit hl hm)
      simp only [hm, ite_true, hlast, Option.map_some]
      have hsplit : results D q = R0 ++ b :: (results D q).drop limit := by
        have := List.take_append_drop limit (results D q)
        rw [hrows] at this
        simp at this
        exact this.symm
      have hlen : ((results D q).drop limit).length < fuel := by
        simp
        omega
      rw [readFrom_rest D q qid limit hl hres fuel R0 _ b hsplit hlen]
      exact List.take_append_drop limit (results D q)
    · simp only [hm, ite_false]
      rw [List.take_of_length_le (by omega), List.append_nil]

/-- The reported total is the number of matching facts, with no fact counted twice, on every
page. -/
theorem page_total (D : Snapshot) (q : Query) (qid limit : Nat) (c : Option Cursor) (p : Page)
    (h : readPage D q qid limit c = some p) (hnd : D.table.Nodup) :
    p.total = (results D q).length ∧ (results D q).Nodup := by
  refine ⟨?_, results_nodup D q hnd⟩
  cases c with
  | none =>
    simp only [readPage] at h
    cases h
    rfl
  | some c =>
    simp only [readPage] at h
    split at h
    · cases h
    · split at h <;> (cases h; rfl)

/-- Every page carries the event number it was read at. -/
theorem page_asOf (D : Snapshot) (q : Query) (qid limit : Nat) (c : Option Cursor) (p : Page)
    (h : readPage D q qid limit c = some p) : p.asOf = D.head := by
  cases c with
  | none =>
    simp only [readPage] at h
    cases h
    rfl
  | some c =>
    simp only [readPage] at h
    split at h
    · cases h
    · split at h <;> (cases h; rfl)

/-- A first page that says it is complete holds the whole answer. -/
theorem complete_is_all (D : Snapshot) (q : Query) (qid limit : Nat) (p : Page)
    (h : readPage D q qid limit none = some p) (hc : p.complete = true) : p.rows = results D q := by
  simp only [readPage] at h
  cases h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc
  exact List.take_of_length_le hc

/-- Pages from two event numbers are not parts of one answer: a page read at another event
number than the first page has no next cursor, is not a last page, and says to start again. -/
theorem changed_restarts (D : Snapshot) (q : Query) (qid limit : Nat) (c : Cursor) (p : Page)
    (h : readPage D q qid limit (some c) = some p) (hseen : c.seen ≠ D.head) :
    p.next = none ∧ p.lastPage = some false ∧ p.restart = true ∧ p.complete = false := by
  simp only [readPage] at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A cursor from another query is refused. -/
theorem other_query_refused (D : Snapshot) (q : Query) (qid limit : Nat) (c : Cursor)
    (h : c.query ≠ qid) : readPage D q qid limit (some c) = none := by
  simp [readPage, h]

/-- The next cursor keeps the event number of the first page. -/
theorem next_keeps_seen (D : Snapshot) (q : Query) (qid limit : Nat) (c c' : Cursor) (p : Page)
    (h : readPage D q qid limit (some c) = some p) (hn : p.next = some c') : c'.seen = c.seen := by
  simp only [readPage] at h
  split at h
  · cases h
  · split at h
    · cases h
      split at hn
      · simp only [Option.map_eq_some_iff] at hn
        obtain ⟨_, _, rfl⟩ := hn
        rfl
      · cases hn
    · cases h
      cases hn

/-! ## Examples -/

def row (id entity key : Nat) (mark : Mark) (validTo : Option Nat) : FactRow :=
  ⟨id, entity, key, 0, some Phase.open, none, none, none, Truth.recorded, none, none, none, validTo,
    mark, []⟩

/-- Five facts in `(entity, key)` order: one retracted, one expired at time 5. -/
def exampleSnapshot : Snapshot :=
  ⟨[row 0 1 1 Mark.clear none, row 1 1 2 Mark.retracted none, row 2 1 3 Mark.expired (some 5),
    row 3 2 1 Mark.clear none, row 4 2 2 Mark.clear none], 7, 9⟩

def openNow : Query := ⟨[Cond.state Phase.open], none⟩
def openAt4 : Query := ⟨[Cond.state Phase.open], some 4⟩

-- Now: three current facts. On day 4 the expired fact held, so it is counted; the retracted
-- one never is.
#guard (results exampleSnapshot openNow).map (·.id) == [0, 3, 4]
#guard (results exampleSnapshot openAt4).map (·.id) == [0, 2, 3, 4]
-- Two rows a page: the pages add up to the answer, once each.
#guard (readFrom exampleSnapshot openNow 1 2 5 none).map (·.id) == [0, 3, 4]
#guard (readFrom exampleSnapshot openAt4 1 2 5 none).map (·.id) == [0, 2, 3, 4]
-- A cursor from event 6 read at event 7: restart, no next cursor.
#guard ((readPage exampleSnapshot openNow 1 2 (some ⟨1, (1, 1), 6⟩)).map (·.restart)) == some true

end Cairn
