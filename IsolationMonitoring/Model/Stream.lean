module

public import IsolationMonitoring.Model.Abstraction

/-!
# Streams

An online checker gets the history in parts. This file gives the input model.

## Main definitions

* `Arrival κ ν`: one committed transaction of one session.
* `SingleSession l` holds if all arrivals in `l` have the same session index.
* `History.add H a`: the history after the arrival `a`.
* `History.ofTrace l`: the history after the arrivals `l`, from the empty history.
* `Batch κ ν`: a list of arrivals that the checker gets together.
* `Stream κ ν`: a list of batches. It is a finite prefix of an unlimited stream.
* `Stream.trace S`, `Stream.history S`: the arrivals of the stream in order, and their history.
* `Stream.SelfContained S`: in the history after each batch, each external read has a matching last
  write.

## Main statements

* `History.ofTrace_le_of_prefix`: the history of a prefix of a trace is a prefix of the history.
* `History.session_ofTrace`: the session `s` of the history of a trace contains the arrivals of
  session `s` in arrival order.
* `History.session_ofTrace_append`: a session of the history of `l ++ w` is the session of `l`
  and then the session of `w`.
* `History.session_ofTrace_ne_nil_iff`: a session has a transaction if and only if an arrival has
  its index.
* `History.txn_mem_session`: the transaction of an arrival is in its session.
* `History.sid_lt_numSessions`: the session index of an arrival is less than the number of sessions.
* `Stream.SelfContained.of_prefix`: a prefix of a self-contained stream is self-contained.
* `Stream.SelfContained.readsResolved`: in the history of a self-contained stream, each external
  read has a writer.
-/

@[expose] public section

namespace IsolationMonitoring

/-- One committed transaction of one session. -/
structure Arrival (κ ν : Type) where
  /-- The session of the transaction. -/
  sid : ℕ
  /-- The transaction. -/
  txn : Txn κ ν
deriving DecidableEq, Repr

/-- All arrivals of the input have the same session index. -/
def SingleSession {κ ν : Type} (l : List (Arrival κ ν)) : Prop := ∃ s, ∀ a ∈ l, a.sid = s

namespace History

variable {κ ν : Type} {H : History κ ν}

/-- The history after one arrival. -/
def add (H : History κ ν) (a : Arrival κ ν) : History κ ν := H.push a.sid a.txn

/-- The history after a list of arrivals, from the empty history. -/
def ofTrace (l : List (Arrival κ ν)) : History κ ν := l.foldl add ∅

@[simp] theorem ofTrace_nil : ofTrace ([] : List (Arrival κ ν)) = ∅ := rfl

theorem ofTrace_append (l₁ l₂ : List (Arrival κ ν)) :
    ofTrace (l₁ ++ l₂) = l₂.foldl add (ofTrace l₁) := List.foldl_append

@[simp] theorem ofTrace_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    ofTrace (l ++ [a]) = (ofTrace l).add a := by
  simp [ofTrace_append]

theorem le_add (H : History κ ν) (a : Arrival κ ν) : H ≤ H.add a := le_push H _ _

theorem le_foldl_add (H : History κ ν) (l : List (Arrival κ ν)) : H ≤ l.foldl add H := by
  induction l generalizing H with
  | nil => exact le_refl H
  | cons a l ih => exact le_trans (le_add H a) (ih _)

/-- The history of a prefix of a trace is a prefix of the history of the trace. -/
theorem ofTrace_le_of_prefix {l₁ l₂ : List (Arrival κ ν)} (h : l₁ <+: l₂) :
    ofTrace l₁ ≤ ofTrace l₂ := by
  obtain ⟨r, rfl⟩ := h
  rw [ofTrace_append]
  exact le_foldl_add _ _

/-- The session `s` of the history of a trace: the arrivals of session `s` in arrival order. -/
theorem session_ofTrace (l : List (Arrival κ ν)) (s : ℕ) :
    (ofTrace l).session s = (l.filter fun a => a.sid = s).map Arrival.txn := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [ofTrace_concat, add, session_push, List.filter_append, List.map_append]
    by_cases h : s = a.sid
    · subst h
      simp [ih]
    · have h' : ¬ a.sid = s := fun e => h e.symm
      simp [h, h', ih]

/-- A session of the history of `l ++ w` is the session of `l` and then the session of `w`. -/
theorem session_ofTrace_append (l w : List (Arrival κ ν)) (s : ℕ) :
    (ofTrace (l ++ w)).session s = (ofTrace l).session s ++ (ofTrace w).session s := by
  simp only [session_ofTrace, List.filter_append, List.map_append]

/-- A session has a transaction if and only if an arrival has its index. -/
theorem session_ofTrace_ne_nil_iff {l : List (Arrival κ ν)} {s : ℕ} :
    (ofTrace l).session s ≠ [] ↔ ∃ a ∈ l, a.sid = s := by
  simp [session_ofTrace, List.filter_eq_nil_iff]

theorem txn_mem_session {l : List (Arrival κ ν)} {a : Arrival κ ν} (ha : a ∈ l) :
    a.txn ∈ (ofTrace l).session a.sid := by
  rw [session_ofTrace]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, decide_eq_true rfl⟩)

/-- The session index of an arrival is less than the number of sessions. -/
theorem sid_lt_numSessions {l : List (Arrival κ ν)} {a : Arrival κ ν} (ha : a ∈ l) :
    a.sid < (ofTrace l).numSessions :=
  sid_lt_of_mem (t := ⟨a.sid, 0⟩) (List.length_pos_of_mem (txn_mem_session ha))

end History

/-- A list of arrivals that the checker gets together. -/
abbrev Batch (κ ν : Type) := List (Arrival κ ν)

/-- A list of batches: a finite prefix of an unlimited stream. -/
abbrev Stream (κ ν : Type) := List (Batch κ ν)

namespace Stream

variable {κ ν : Type}

/-- The arrivals of a stream, in arrival order. -/
def trace (S : Stream κ ν) : List (Arrival κ ν) := S.flatten

/-- The history of a stream. -/
def history (S : Stream κ ν) : History κ ν := History.ofTrace S.trace

/-- After each batch, each external read has a writer. -/
def SelfContained [DecidableEq κ] [DecidableEq ν] (S : Stream κ ν) : Prop :=
  ∀ S' : Stream κ ν, S' <+: S → S'.history.ReadsResolved

theorem history_le_of_prefix {S₁ S₂ : Stream κ ν} (h : S₁ <+: S₂) : S₁.history ≤ S₂.history := by
  obtain ⟨r, rfl⟩ := h
  refine History.ofTrace_le_of_prefix ?_
  simp [trace]

theorem SelfContained.of_prefix [DecidableEq κ] [DecidableEq ν] {S₁ S₂ : Stream κ ν}
    (h : S₁ <+: S₂) (hs : S₂.SelfContained) : S₁.SelfContained :=
  fun S' hS' => hs S' (hS'.trans h)

theorem SelfContained.readsResolved [DecidableEq κ] [DecidableEq ν] {S : Stream κ ν}
    (hs : S.SelfContained) : S.history.ReadsResolved :=
  hs S (List.prefix_refl S)

end Stream

end IsolationMonitoring
