import CairnFormal.Select

/-! # Which facts must be shown (the rule behind C9)

C9 (`Select.lean`) proves that every item with `must = true` is in `reply S B C`, for any scores and budget, but takes `must` as given.
This file states the server's rule for `must` on the stored fields it reads (`server/cairn/scope.py`, `must_show`) and connects it to C9.
It changes no other definition or theorem and adds no assumption.
Not covered here (tested instead, tests/test_scope.py): that the SQL assembles the right candidate rows (scope, current facts, edges in
effect) and reads them in one snapshot. -/

namespace Cairn

/-- The stored fields of one candidate fact that the rule reads. `blocks`: the fact is the source of an in-effect `BLOCKS` edge to an
entity of the scope, or to a candidate fact that is not done or cancelled (the blocked target is in scope). -/
structure ScopeRow where
  id : ℕ
  tokens : ℕ
  type : String
  state : Option String
  truth : String
  blocks : Bool
deriving DecidableEq, Repr

/-- (a) an open hold or blocker; (b) a contradicted fact; (c) an open action that blocks something in progress. -/
def mustRow (r : ScopeRow) : Bool :=
  ((r.type == "hold" || r.type == "blocker") && r.state == some "open") || r.truth == "contradicted" ||
    (r.type == "action" && r.state == some "open" && r.blocks)

def itemOf (r : ScopeRow) : Item := ⟨r.id, r.tokens, mustRow r⟩

/-- Every candidate the rule marks is returned by the verified selection, for any scores and any budget (C9 applied to the rule). -/
theorem mandatory_returned (S : Item → ℚ) (B : ℤ) (rows : List ScopeRow) (r : ScopeRow) (hr : r ∈ rows) (hm : mustRow r = true) :
    itemOf r ∈ reply S B (rows.map itemOf) :=
  c9 S B (rows.map itemOf) (itemOf r) (List.mem_map_of_mem hr) hm

/-- The must-show part of the reply is fixed by the rows alone: any two score functions and budgets give the same `mustShow`. -/
theorem mustShow_ignores_scores (rows : List ScopeRow) :
    mustShow (rows.map itemOf) = ((rows.filter mustRow).map itemOf).insertionSort (fun f g => f.id ≤ g.id) := by
  unfold mustShow
  congr 1
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : mustRow r = true
    · simp [itemOf, h, ih]
    · simp [itemOf, h, ih]

/-- The reply starts with exactly those must-show items, whatever the scores and budget. -/
theorem reply_starts_with_mandatory (S : Item → ℚ) (B : ℤ) (rows : List ScopeRow) :
    ∃ rest, reply S B (rows.map itemOf) =
      ((rows.filter mustRow).map itemOf).insertionSort (fun f g => f.id ≤ g.id) ++ rest :=
  ⟨taken S B (rows.map itemOf), by rw [reply, mustShow_ignores_scores]⟩

-- The three clauses, and what is not must-show by category alone.
#guard mustRow ⟨1, 5, "hold", some "open", "recorded", false⟩
#guard mustRow ⟨2, 5, "note", none, "contradicted", false⟩
#guard mustRow ⟨3, 5, "action", some "open", "recorded", true⟩
#guard !mustRow ⟨4, 5, "action", some "open", "recorded", false⟩
#guard !mustRow ⟨5, 5, "hold", some "done", "recorded", false⟩
#guard !mustRow ⟨6, 5, "note", none, "needs_verification", false⟩

end Cairn
