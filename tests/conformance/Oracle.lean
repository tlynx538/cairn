/-
Conformance oracle: runs Cairn's executable Lean definitions (formal/, built) on test inputs and prints
their outputs as JSON. It proves nothing and defines no model of its own: every expected result comes from a Cairn definition
(`commitLedger`, `clockLedger`, `replay`, `serveFull`, `readPage`, `results`, `anyOpen`, `allClosed`, `recompute`,
`reviseCurrent`, `archiveLate`, `overSize`, `reachB`, `meaning`, `relevance`, `support`, `Terms.score`, `reply`, `leftOut`). The code here only decodes inputs and encodes outputs, plus one
documented translation: an operation's new `Record`, its hardness and its flags (see `stepOf`).
Run from Cairn's `formal/` directory:  lake env lean --run Oracle.lean < request.json
-/
import CairnFormal
open Lean Cairn

/-! ## Decoding -/

def need {α} (r : Except String α) : IO α := match r with | .ok a => pure a | .error e => throw (IO.userError e)
def field (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def nat (j : Json) (k : String) : IO Nat := need ((field j k).getNat?)
def optNat (j : Json) (k : String) : IO (Option Nat) :=
  match field j k with | Json.null => pure none | v => some <$> need v.getNat?
def flag (j : Json) (k : String) : Bool := ((field j k).getBool?).toOption.getD false
def arr (j : Json) (k : String) : Array Json := ((field j k).getArr?).toOption.getD #[]
def str (j : Json) (k : String) : String := ((field j k).getStr?).toOption.getD ""
def natList (j : Json) (k : String) : IO (List Nat) := (arr j k).toList.mapM fun x => need x.getNat?
def pairList (j : Json) (k : String) : IO (List (Nat × Nat)) :=
  (arr j k).toList.mapM fun x => do
    let a ← need x.getArr?
    pure (← need a[0]!.getNat?, ← need a[1]!.getNat?)

def truthOf : String → IO Truth
  | "recorded" => pure .recorded | "needs_verification" => pure .needsVerification | "contradicted" => pure .contradicted
  | s => throw (IO.userError s!"truth {s}")
def phaseOf : String → IO Phase
  | "open" => pure .open | "done" => pure .done | "cancelled" => pure .cancelled | "absent" => pure .absent
  | s => throw (IO.userError s!"phase {s}")
def markOf : String → IO Mark
  | "clear" => pure .clear | "retracted" => pure .retracted | "expired" => pure .expired | "late" => pure .late
  | s => throw (IO.userError s!"mark {s}")

/-! ## Encoding -/

def Cairn.Truth.s : Truth → String | .recorded => "recorded" | .needsVerification => "needs_verification" | .contradicted => "contradicted"
def Cairn.Phase.s : Phase → String | .open => "open" | .done => "done" | .cancelled => "cancelled" | .absent => "absent"
def Cairn.Mark.s : Mark → String | .clear => "clear" | .retracted => "retracted" | .expired => "expired" | .late => "late"
def Cairn.Answer.s : Answer → String | .true => "true" | .false => "false" | .unknown => "unknown"
def optJ (o : Option Nat) : Json := match o with | some n => toJson n | none => Json.null

def recJ (r : Record) : Json := Json.mkObj [("truth", r.truth.s), ("phase", r.phase.s), ("mark", r.mark.s),
  ("out_of_time", r.outOfTime), ("rule", r.hasRule), ("any_open", r.anyOpenRule), ("verified", r.verified), ("cached", r.cached.s)]
def rowJ (r : Row) : Json := Json.mkObj [("version", r.version), ("rev", optJ r.rev)]

/-- The record of a fact never written: no state, nothing marked. -/
def blank : Record := ⟨.recorded, .absent, .clear, false, false, false, false, .unknown⟩

/-- Apply the fields a test names. Only these may be named. -/
def patch (r : Record) (p : Json) : IO Record := do
  let mut r := r
  if let .ok s := (field p "truth").getStr? then r := { r with truth := ← truthOf s }
  if let .ok s := (field p "phase").getStr? then r := { r with phase := ← phaseOf s }
  if let .ok s := (field p "mark").getStr? then r := { r with mark := ← markOf s }
  if let .ok b := (field p "out_of_time").getBool? then r := { r with outOfTime := b }
  if let .ok b := (field p "rule").getBool? then r := { r with hasRule := b }
  if let .ok b := (field p "any_open").getBool? then r := { r with anyOpenRule := b }
  if let .ok b := (field p "verified").getBool? then r := { r with verified := b }
  if let .ok s := (field p "cached").getStr? then
    r := { r with cached := ← match s with
      | "true" => pure Answer.true | "false" => pure Answer.false | "unknown" => pure Answer.unknown
      | s => throw (IO.userError s!"cached {s}") }
  pure r

/-- TRANSLATION (assumption, not proved): one server fact operation as a Cairn `Step`.
* `revise` (and `assert`, a first or renewed text) starts from `reviseEdit` (truth kept only if contradicted, verification cleared).
* hard, per docs/memory-model.tex "hard": not a `verify`, and the text, state, mark, truth label or waiting flag changes.
* restates: assert, revise and verify (the server's `restated`). writesRule: the operation names a rule. -/
def stepOf (cur : Memory) (j : Json) : IO Step := do
  let i ← nat j "fact"; let op := str j "op"
  let text ← optNat j "text"
  let base := if text.isSome then (reviseEdit cur i).record else cur i
  let r ← patch base (field j "set")
  let old := cur i
  let hard := op != "verify" && (text.isSome || r.phase != old.phase || r.mark != old.mark || r.truth != old.truth ||
    r.outOfTime != old.outOfTime)
  pure ⟨⟨i, text, ← optNat j "expected_version", ← optNat j "expected_head"⟩, r, hard,
    op == "assert" || op == "revise" || op == "verify", (field j "set" |>.getObjVal? "rule").isOk⟩

def actionsOf (M : Memory) (acts : Array Json) : IO (List Action) := do
  let mut cur := M; let mut out := #[]
  for a in acts do
    match str a "kind" with
    | "fact" =>
      let s ← stepOf cur a
      cur := write cur s.op.fact s.record; out := out.push (Action.fact s)
    | "link" => out := out.push (Action.link (← nat a "dependent") (← nat a "prerequisite") (flag a "live"))
    | "unlink" => out := out.push (Action.unlink (← nat a "dependent") (← nat a "prerequisite"))
    | k => throw (IO.userError s!"action {k}")
  pure out.toList

def disputesOf (ds : Array Json) : IO (List Dispute) := ds.toList.mapM fun d => do
  let a ← nat d "a"; let b ← nat d "b"
  match str d "kind" with
  | "contradict" => pure (Dispute.contra a b)
  | "resolve" => pure (Dispute.resolve a b)
  | k => throw (IO.userError s!"dispute {k}")

def ledgerJ (n : Nat) (L0 L : Ledger) : Json :=
  let ids := List.range n
  Json.mkObj [
    ("mem", Json.arr (ids.map (recJ ∘ L.graph.mem)).toArray),
    ("replayed_mem", Json.arr (ids.map (recJ ∘ replay L0.graph.mem L.graph.log)).toArray),
    ("rows", Json.arr (ids.map (rowJ ∘ L.graph.rows)).toArray),
    ("revs", Json.arr (L.graph.revs.map fun r => Json.mkObj [("id", r.id), ("fact", r.fact), ("text", r.text), ("pred", optJ r.pred)]).toArray),
    ("log", Json.arr (L.graph.log.map fun e => Json.mkObj [("id", e.id), ("prev", e.prev),
      ("deltas", Json.arr (e.deltas.map fun d => Json.mkObj [("fact", d.fact), ("old", rowJ d.old), ("new", rowJ d.new)]).toArray),
      ("writes", Json.arr (e.writes.map fun w => toJson w.id).toArray)]).toArray),
    ("links", Json.arr (L.graph.links.map fun r => Json.mkObj [("dependent", r.dep.dependent), ("prerequisite", r.dep.prerequisite),
      ("live", r.dep.live), ("opened", r.opened), ("closed", optJ r.closedBy)]).toArray),
    ("contras", Json.arr (L.contras.map fun c => Json.mkObj [("lo", c.lo), ("hi", c.hi), ("opened", c.opened),
      ("closed", optJ c.closedBy)]).toArray)]

/-- A history of tasks and clock events from the empty ledger, through `commitLedger` and `clockLedger` (that is `ledgerRun`,
one occurrence at a time so that every intermediate ledger can be compared). -/
def recOf (j : Json) : IO Record := patch blank j

/-- A starting ledger: empty, or (for one-step checks) the state the server was in, given as records, versions, links and open or
closed contradiction rows, after `events` events that are not replayed (their writes are not part of the input). -/
def initOf (j : Json) : IO Ledger := do
  match field j "init" with
  | Json.null => pure ⟨⟨fun _ => blank, fun _ => ⟨0, none⟩, [], [], []⟩, []⟩
  | i => do
    let mem ← (arr i "mem").toList.mapM recOf
    let vs ← natList i "versions"
    let links ← (arr i "links").toList.mapM fun l => do
      pure (⟨⟨← nat l "dependent", ← nat l "prerequisite", flag l "live"⟩, ← nat l "opened", ← optNat l "closed"⟩ : EdgeRow)
    let contras ← (arr i "contras").toList.mapM fun c => do
      pure (⟨← nat c "lo", ← nat c "hi", ← nat c "opened", ← optNat c "closed"⟩ : Contra)
    let events ← nat i "events"
    pure ⟨⟨fun k => mem.getD k blank, fun k => ⟨vs.getD k 0, none⟩, [],
      (List.range events).map fun e => ⟨e + 1, e, [], []⟩, links⟩, contras⟩

/-- The writes of the last event that leave a fact exactly as it was. The model gives such a fact the event's version; the server does
not count it as a change. Tests use this to tell when a case falls outside the comparison. -/
def noopWrites (before : Memory) (e : Entry) : List Nat :=
  let texts := (e.deltas.filter fun d => d.new.rev != d.old.rev).map (·.fact)  -- a new text is a change even if the record is not
  (e.writes.foldl (fun (acc : Memory × List Nat) w =>
    (write acc.1 w.id w.record,
      if acc.1 w.id == w.record && !texts.contains w.id then acc.2 ++ [w.id] else acc.2)) (before, [])).2

def runLedger (j : Json) : IO Json := do
  let n ← nat j "facts"; let fuel ← nat j "fuel"
  let L0 ← initOf j
  let mut L := L0; let mut outs := #[]; let mut occs : List Occurrence := []
  for o in arr j "occurrences" do
    let before := L.graph.log.length; let mem0 := L.graph.mem
    let occ ← match str o "kind" with
      | "task" => pure (Occurrence.task (← actionsOf L.graph.mem (arr o "acts")) (← disputesOf (arr o "disputes")) (!flag o "unlimited"))
      | "clock" => pure (Occurrence.clock ⟨← natList o "ended_facts", ← natList o "started_facts", ← pairList o "ended_edges",
          ← pairList o "started_edges"⟩)
      | k => throw (IO.userError s!"occurrence {k}")
    occs := occs ++ [occ]
    L := ledgerRun fuel L [occ]
    let noop := if L.graph.log.length == before + 1 then (L.graph.log.getLast?.map (noopWrites mem0)).getD [] else []
    outs := outs.push (Json.mkObj [("accepted", L.graph.log.length == before + 1), ("noop_writes", toJson noop), ("ledger", ledgerJ n L0 L)])
  -- the same history in one call of `ledgerRun`, to show the step-by-step run is that function
  let whole := ledgerRun fuel L0 occs
  pure (Json.mkObj [("steps", Json.arr outs), ("whole_equals_steps", decide (whole.graph.log.length = L.graph.log.length) &&
    (List.range n).all fun i => whole.graph.mem i == L.graph.mem i)])

/-- Retries around the full commit (`serveFull`): each request's reply, and the event count after it. -/
def runServe (j : Json) : IO Json := do
  let fuel ← nat j "fuel"
  let mut S : Service := ⟨⟨fun _ => blank, fun _ => ⟨0, none⟩, [], [], []⟩, []⟩
  let mut outs := #[]
  for r in arr j "requests" do
    let acts ← actionsOf S.graph.mem (arr r "acts")
    let (S', reply) := serveFull fuel S (← optNat r "key") (← nat r "digest") acts true
    S := S'
    outs := outs.push (Json.mkObj [("reply", match reply with
      | .event id replayed => Json.mkObj [("event", id), ("replayed", replayed)]
      | .refused => Json.str "refused"), ("events", S.graph.log.length),
      ("mem", Json.arr ((List.range (← nat j "facts")).map (recJ ∘ S.graph.mem)).toArray)])
  pure (Json.arr outs)

def inputOf (j : Json) : IO Input := do
  pure ⟨← markOf (str j "mark"), flag j "out_of_time", ← truthOf (str j "truth"), ← phaseOf (str j "phase")⟩

/-- The two rules on a list of inputs, through `ruleAnswer` (which counts `isO`, `isU` and the length), and `recompute`. -/
def runRules (j : Json) : IO Json := do
  let xs ← (arr j "inputs").toList.mapM inputOf
  let r : Record := { blank with hasRule := true, anyOpenRule := flag j "any_open" }
  let a := ruleAnswer r xs
  let c := recompute ⟨← truthOf (str j "previous"), flag j "verified"⟩ a
  pure (Json.mkObj [("answer", a.s), ("o", xs.countP Input.isO), ("u", xs.countP Input.isU), ("m", xs.length),
    ("next_truth", c.truth.s), ("verified", c.verified)])

def condOf (j : Json) : IO Cond := do
  let v ← nat j "value"
  match str j "kind" with
  | "entity" => pure (.entity v) | "key" => pure (.key v) | "type" => pure (.type v)
  | "state" => pure (.state (← phaseOf (str j "phase"))) | "waiting_on" => pure (.waitingOn v) | "owner" => pure (.owner v)
  | "topic" => pure (.topic v) | "truth" => pure (.truth (← truthOf (str j "truth"))) | "due_before" => pure (.dueBefore v)
  | "unverified_since" => pure (.unverifiedSince v)
  | k => throw (IO.userError s!"condition {k}")

def factRowOf (j : Json) : IO FactRow := do
  let st ← match field j "state" with | Json.null => pure none | v => some <$> phaseOf ((v.getStr?).toOption.getD "")
  let tr ← truthOf (str j "truth")
  pure ⟨← nat j "id", ← nat j "entity", ← nat j "key", ← nat j "type", st, ← optNat j "waiting_on", ← optNat j "owner",
    ← optNat j "topic", tr, ← optNat j "due_on", ← optNat j "verified_at", ← optNat j "valid_from", ← optNat j "valid_to",
    ← markOf (str j "mark"), []⟩

def cursorJ (c : Option Cursor) : Json := match c with
  | some c => Json.mkObj [("query", c.query), ("last", Json.arr #[toJson c.last.1, toJson c.last.2]), ("seen", c.seen)]
  | none => Json.null

/-- One `find_facts` page through `readPage`, and the whole answer through `results`. -/
def runFilter (j : Json) : IO Json := do
  let D : Snapshot := ⟨← (arr j "table").toList.mapM factRowOf, ← nat j "head", ← nat j "now"⟩
  let q : Query := ⟨← (arr j "conds").toList.mapM condOf, ← optNat j "valid_at"⟩
  let cur ← match field j "cursor" with
    | Json.null => pure none
    | c => do let l ← need (field c "last").getArr?; pure (some ⟨← nat c "query", (← need l[0]!.getNat?, ← need l[1]!.getNat?), ← nat c "seen"⟩)
  let qid ← nat j "qid"; let limit ← nat j "limit"
  let pageJ : Option Page → Json := fun page => match page with
    | none => Json.str "refused"
    | some p => Json.mkObj [("rows", Json.arr (p.rows.map fun f => toJson f.id).toArray), ("total", p.total), ("complete", p.complete),
        ("next", cursorJ p.next), ("as_of", p.asOf), ("last_page", match p.lastPage with | some b => toJson b | none => Json.null),
        ("restart", p.restart)]
  -- with "follow", every page of the chain that `readPage`'s own next cursors give (at most 100), as `readFrom` follows them
  let mut chain := #[]; let mut c := cur
  if flag j "follow" then
    for _ in List.range 100 do
      let p := readPage D q qid limit c
      chain := chain.push (pageJ p)
      match p with
      | some p => match p.next with | some n => c := some n | none => break
      | none => break
  pure (Json.mkObj [("results", Json.arr ((results D q).map fun f => toJson f.id).toArray),
    ("page", pageJ (readPage D q qid limit cur)), ("chain", Json.arr chain)])

/-- Late news: `reviseCurrent` and `archiveLate`. -/
def runLate (j : Json) : IO Json := do
  let c : Current := ⟨← optNat j "occurred", ← nat j "revision", ← truthOf (str j "truth"), ← phaseOf (str j "phase")⟩
  let r := reviseCurrent c (← optNat j "submitted") (← nat j "new_revision") (← truthOf (str j "new_truth")) (← phaseOf (str j "new_phase"))
  let a := archiveLate (← nat j "current_id") ((← optNat j "occurred").getD 0)
  pure (Json.mkObj [("revision", r.revision), ("truth", r.truth.s), ("phase", r.phase.s), ("kept", r == c),
    ("archive", Json.mkObj [("mark", a.mark.s), ("valid_to", a.validTo), ("related_to", a.relatedTo)])])

def depsOf (j : Json) : IO (List Dep) := (arr j "deps").toList.mapM fun d => do
  pure ⟨← nat d "dependent", ← nat d "prerequisite", flag d "live"⟩

def runGates (j : Json) : IO Json := do
  let es ← depsOf j
  pure (Json.mkObj [("over_size", overSize es (← natList j "seeds")),
    ("reaches", Json.arr ((arr j "reach").map fun p => match p.getArr? with
      | .ok a => toJson (reachB es ((a[0]!.getNat?).toOption.getD 0) ((a[1]!.getNat?).toOption.getD 0))
      | .error _ => Json.null))])

/-- The server's must-show rule (`formal/CairnFormal/MustShow.lean`) on candidate rows, and the
verified selection's must-show part and reply for given scores and budget. -/
def runMust (j : Json) : IO Json := do
  let rows ← (arr j "rows").toList.mapM fun r => do
    let st := match field r "state" with | Json.str x => some x | _ => none
    pure (⟨← nat r "id", ← nat r "tokens", str r "type", st, str r "truth", flag r "blocks"⟩ : ScopeRow)
  let scores ← (arr j "scores").toList.mapM fun x => do
    let a ← need x.getArr?
    pure (← need a[0]!.getNat?, ← need a[1]!.getNat?)
  let S : Item → ℚ := fun f => ((scores.find? (·.1 == f.id)).map (·.2)).getD 0
  let B : ℤ := (← nat j "budget")
  let items := rows.map itemOf
  pure (Json.mkObj [("must", Json.arr ((rows.filter mustRow).map fun r => toJson r.id).toArray),
    ("must_show", Json.arr ((mustShow items).map fun f => toJson f.id).toArray),
    ("reply", Json.arr ((reply S B items).map fun f => toJson f.id).toArray)])

/-! ## Score and selection: `meaning`, `relevance`, `support`, `Terms.score`, `reply`, `leftOut`.
Rationals travel as `[num, den]`. Caps are built only when their side conditions hold. `L` is passed in to `score`; `learned`
(C7 and C8) is its own request. -/

def ratOf (x : Json) : IO ℚ := do
  let a ← need x.getArr?
  let n ← need a[0]!.getInt?
  let d ← need a[1]!.getNat?
  if d = 0 then throw (IO.userError "denominator 0") else pure ((n : ℚ) / (d : ℚ))
def ratJ (q : ℚ) : Json := Json.arr #[toJson q.num, toJson q.den]
def rf (j : Json) (k : String) : IO ℚ := ratOf (field j k)

/-- Without a cosine (no embedding) V is absent and D = relevance 0 0 X = X. -/
def runScore (j : Json) : IO Json := do
  let a ← rf j "a"; let pm ← rf j "pmax"; let lm ← rf j "lmax"
  if h : 0 ≤ a ∧ 0 ≤ pm ∧ 0 ≤ lm then
    let c : Caps := ⟨a, pm, lm, h.1, h.2.1, h.2.2⟩
    let X ← rf j "X"
    let (V, D) ← match field j "cos" with
      | Json.null => pure (Json.null, relevance 0 0 X)
      | cj => do
        let V := meaning (← rf j "c0") (← rf j "c1") (← ratOf cj)
        pure (ratJ V, relevance (← rf j "b") V X)
    let ls ← (arr j "links").toList.mapM fun l => do
      let p ← need l.getArr?
      pure (⟨← need p[0]!.getNat?, ← ratOf p[1]!⟩ : Link Nat)
    let N := support ls
    let t : Terms := ⟨D, N, ← rf j "P", ← rf j "L"⟩
    pure (Json.mkObj [("V", V), ("D", ratJ D), ("N", ratJ N), ("S", ratJ (t.score c)), ("base", ratJ (t.base c))])
  else throw (IO.userError "caps must be non-negative")

def runSelect (j : Json) : IO Json := do
  let raw ← (arr j "items").toList.mapM fun x => do
    pure ((⟨← nat x "id", ← nat x "tokens", ← need (field x "must").getBool?⟩ : Item), ← rf x "score")
  let S : Item → ℚ := fun f => ((raw.find? (·.1.id == f.id)).map (·.2)).getD 0
  let B : ℤ ← need (field j "budget").getInt?
  let C := raw.map (·.1)
  let ids := fun (fs : List Item) => Json.arr (fs.map fun f => toJson f.id).toArray
  pure (Json.mkObj [("reply", ids (reply S B C)), ("left_out", ids (leftOut S B C)), ("must_tokens", toJson (total (mustShow C)))])

/-- Cairn `learned` (Learn.lean). The Prior is built only when its side conditions hold; Counts are naturals. -/
def runLearned (j : Json) : IO Json := do
  let s0 ← rf j "s0"; let r0 ← rf j "r0"; let s ← rf j "s"; let lm ← rf j "lmax"
  if h : 0 < s0 ∧ 0 < r0 ∧ r0 < 1 ∧ 0 < s then
    let p : Prior := ⟨s0, r0, s, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    let k : Counts := ⟨← nat j "n", ← nat j "u", ← nat j "nI", ← nat j "uI"⟩
    pure (Json.mkObj [("mean", ratJ (mean p k)), ("rate", ratJ (rate p k)), ("L", ratJ (learned lm p k))])
  else throw (IO.userError "prior out of range")

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let reqs ← need ((← need (Json.parse input)).getArr?)
  let outs ← reqs.mapM fun r => do
    match str r "kind" with
    | "ledger" => runLedger r | "serve" => runServe r | "rules" => runRules r | "filter" => runFilter r
    | "late" => runLate r | "gates" => runGates r | "must" => runMust r
    | "score" => runScore r | "select" => runSelect r | "learned" => runLearned r
    | k => throw (IO.userError s!"request {k}")
  IO.println (Json.arr outs).compress
