import CairnFormal.Commit

/-! # Retry, and what the index cannot change

`Definition Idempotency`, `Proposition Idempotent retry` and `Proposition Usefulness is not truth`
of `docs/memory-model.tex`, as `commit` and `_replay` in `server/cairn/graph.py` run them.

The server stores the key and the digest on the event row, in the same transaction as the event.
A refused task rolls back, so a key is bound only when its event is appended. A request whose key
is already bound to the same digest gets that event back and writes nothing. A request whose key
is bound to a different digest is refused.

The search index sits beside the world. No transition here reads it. -/

namespace Cairn

/-- What a request gets back. -/
inductive Reply where
  | event (id : Nat) (replayed : Bool)
  | refused
  deriving DecidableEq, Repr

/-- The world, and each bound key with its digest and its event. -/
structure Server where
  world : World
  keys : List (Nat × Nat × Nat)

def lookup (keys : List (Nat × Nat × Nat)) (k : Nat) : Option (Nat × Nat) :=
  (keys.find? (·.1 == k)).map (·.2)

/-- Commit without a key: the event, or a refusal. -/
def plainCommit (fuel : Nat) (S : Server) (t : Task) : Server × Reply :=
  if (commitAll fuel S.world t).log.length = S.world.log.length + 1 then
    (⟨commitAll fuel S.world t, S.keys⟩, Reply.event (S.world.log.length + 1) false)
  else
    (S, Reply.refused)

def serve (fuel : Nat) (S : Server) (key : Option Nat) (digest : Nat) (t : Task) : Server × Reply :=
  match key with
  | none => plainCommit fuel S t
  | some k =>
    match lookup S.keys k with
    | some (d, j) => if d = digest then (S, Reply.event j true) else (S, Reply.refused)
    | none =>
      if (commitAll fuel S.world t).log.length = S.world.log.length + 1 then
        (⟨commitAll fuel S.world t, S.keys ++ [(k, digest, S.world.log.length + 1)]⟩,
          Reply.event (S.world.log.length + 1) false)
      else
        (S, Reply.refused)

/-- One request after another. -/
structure Request where
  key : Option Nat
  digest : Nat
  task : Task

def serveAll (fuel : Nat) (S : Server) : List Request → Server
  | [] => S
  | r :: rs => serveAll fuel (serve fuel S r.key r.digest r.task).1 rs

/-! ## Idempotent retry -/

/-- The same key and digest return the bound event and change nothing, whatever task comes
with them. -/
theorem retry_same (fuel : Nat) (S : Server) (k h j : Nat) (t : Task)
    (hb : lookup S.keys k = some (h, j)) : serve fuel S (some k) h t = (S, Reply.event j true) := by
  simp [serve, hb]

/-- The same key with a different digest is refused, and nothing changes. -/
theorem retry_different (fuel : Nat) (S : Server) (k h h' j : Nat) (t : Task)
    (hb : lookup S.keys k = some (h, j)) (hne : h ≠ h') :
    serve fuel S (some k) h' t = (S, Reply.refused) := by
  simp [serve, hb, hne]

theorem lookup_append (keys more : List (Nat × Nat × Nat)) (k : Nat) (x : Nat × Nat)
    (h : lookup keys k = some x) : lookup (keys ++ more) k = some x := by
  unfold lookup at h ⊢
  rw [List.find?_append]
  cases hf : keys.find? (·.1 == k) with
  | none => rw [hf] at h; cases h
  | some y => rw [hf] at h; simpa using h

theorem serve_keys_grow (fuel : Nat) (S : Server) (key : Option Nat) (digest : Nat) (t : Task) :
    ∃ more, (serve fuel S key digest t).1.keys = S.keys ++ more := by
  unfold serve
  split
  · unfold plainCommit
    split <;> exact ⟨[], by simp⟩
  · split
    · split <;> exact ⟨[], by simp⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨[], by simp⟩

theorem serveAll_keeps_binding (fuel : Nat) (S : Server) (rs : List Request) (k : Nat)
    (x : Nat × Nat) (h : lookup S.keys k = some x) : lookup (serveAll fuel S rs).keys k = some x := by
  induction rs generalizing S with
  | nil => exact h
  | cons r rs ih =>
    apply ih
    obtain ⟨more, hm⟩ := serve_keys_grow fuel S r.key r.digest r.task
    rw [hm]
    exact lookup_append _ _ _ _ h

/-- Proposition Idempotent retry: a key bound to digest `h` at event `j` keeps answering, after any
later requests, with event `j` and no change. A different digest is refused. -/
theorem idempotent_retry (fuel : Nat) (S : Server) (rs : List Request) (k h j : Nat) (t : Task)
    (hb : lookup S.keys k = some (h, j)) :
    serve fuel (serveAll fuel S rs) (some k) h t = (serveAll fuel S rs, Reply.event j true) ∧
      ∀ h', h ≠ h' → serve fuel (serveAll fuel S rs) (some k) h' t =
        (serveAll fuel S rs, Reply.refused) :=
  ⟨retry_same fuel _ k h j t (serveAll_keeps_binding fuel S rs k _ hb),
    fun h' hne => retry_different fuel _ k h h' j t (serveAll_keeps_binding fuel S rs k _ hb) hne⟩

/-- Every bound key names an event that is on the log. -/
def KeysOnLog (S : Server) : Prop :=
  ∀ x ∈ S.keys, 1 ≤ x.2.2 ∧ x.2.2 ≤ S.world.log.length

theorem commitAll_log_mono (fuel : Nat) (W : World) (t : Task) :
    W.log.length ≤ (commitAll fuel W t).log.length :=
  (commitAll_grows fuel W t).2.length_le

theorem serve_keys_on_log (fuel : Nat) (S : Server) (key : Option Nat) (digest : Nat) (t : Task)
    (hS : KeysOnLog S) : KeysOnLog (serve fuel S key digest t).1 := by
  unfold serve
  split
  · unfold plainCommit
    split
    · rename_i hgrew
      intro x hx
      have := hS x hx
      exact ⟨this.1, by simp only at hgrew ⊢; omega⟩
    · exact hS
  · split
    · split <;> exact hS
    · split
      · rename_i hgrew
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have := hS x hx
          exact ⟨this.1, by simp only at hgrew ⊢; omega⟩
        · rw [List.mem_singleton] at hx
          subst hx
          exact ⟨by simp, by simp only at hgrew ⊢; omega⟩
      · exact hS

theorem serveAll_keys_on_log (fuel : Nat) (S : Server) (rs : List Request) (hS : KeysOnLog S) :
    KeysOnLog (serveAll fuel S rs) := by
  induction rs generalizing S with
  | nil => exact hS
  | cons r rs ih => exact ih _ (serve_keys_on_log fuel S r.key r.digest r.task hS)

/-- A refused task binds no key: a retry of it is a fresh attempt. -/
theorem refused_binds_nothing (fuel : Nat) (S : Server) (k digest : Nat) (t : Task)
    (hfree : lookup S.keys k = none) (hno : commitAll fuel S.world t = S.world) :
    serve fuel S (some k) digest t = (S, Reply.refused) := by
  simp [serve, hfree, hno]

/-! ## Usefulness is not truth -/

/-- The server with its search index. The index type is left open: vectors, scores, anything. -/
structure Indexed (α : Type) where
  server : Server
  index : α

/-- A request, then any refresh of the index. The refresh may read the world; the commit does not
read the index. -/
def serveIndexed {α : Type} (fuel : Nat) (refresh : Server → α → α) (F : Indexed α)
    (r : Request) : Indexed α :=
  ⟨(serve fuel F.server r.key r.digest r.task).1,
    refresh (serve fuel F.server r.key r.digest r.task).1 F.index⟩

/-- Proposition Usefulness is not truth: two worlds that differ only in their index are the
same world after the same request. No field of the index is an input to the next memory. -/
theorem index_not_input {α : Type} (fuel : Nat) (refresh : Server → α → α) (S : Server)
    (V V' : α) (r : Request) :
    (serveIndexed fuel refresh ⟨S, V⟩ r).server = (serveIndexed fuel refresh ⟨S, V'⟩ r).server :=
  rfl

/-- Changing the index changes no fact, link or event. -/
theorem reindex_keeps_world {α : Type} (F : Indexed α) (V : α) :
    ({ F with index := V } : Indexed α).server = F.server :=
  rfl

/-! ## Examples -/

def exampleServer : Server := ⟨exampleWorld, []⟩

-- The first request with key 5 commits event 2 and binds the key.
#guard (serve 8 exampleServer (some 5) 77 (closeFact0 3)).2 == Reply.event 2 false
-- Retrying it returns event 2 and appends nothing; another digest is refused.
#guard (serve 8 (serve 8 exampleServer (some 5) 77 (closeFact0 3)).1 (some 5) 77 (closeFact0 3)).2 ==
  Reply.event 2 true
#guard (serve 8 (serve 8 exampleServer (some 5) 77 (closeFact0 3)).1 (some 5) 77
  (closeFact0 3)).1.world.log.length == 2
#guard (serve 8 (serve 8 exampleServer (some 5) 77 (closeFact0 3)).1 (some 5) 78 (closeFact0 3)).2 ==
  Reply.refused
-- A refused task binds nothing.
#guard (serve 8 exampleServer (some 5) 77 (closeFact0 2)).1.keys.isEmpty

end Cairn
