module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontGraph
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontVersions

/-!
# The new edges of the SI graph with no blind overwrite

`Role` names a group of transactions. `Group` specifies the ends of the paths to each role.
The group for the readers of the newest version contains its writer and the direct
predecessors of its readers in session order or the write-read relation. Each update
of this version already has an edge from the writer.

For an arrival that satisfies `Latest l a`, `graph_concat` gives the new SI graph.
It adds edges from predecessors to the children of stale versions and edges into the new node.
For a prefix with writer chains and an acyclic graph, `sat_concat` tests for a fork and a cycle.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Relation
open Incremental (newId)

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {l : List (Arrival κ ν)} {a : Arrival κ ν} {k : κ} {x y : TxnId}

/-- A target for a path in the SI graph. -/
inductive Role (κ : Type) where
  /-- All transactions in a session. A path to this group reaches the last transaction. -/
  | last (s : ℕ)
  /-- The writer of the version with the given lag. -/
  | version (k : κ) (i : ℕ)
  /-- The newest writer and the direct predecessors of readers of its version. -/
  | readers (k : κ)
deriving DecidableEq

/-- The set of possible ends for a path. A path to any transaction of a session also reaches
its last transaction. A reader group includes the newest writer and each direct predecessor
of a reader of that version. -/
def Group (l : List (Arrival κ ν)) : Role κ → TxnId → Prop
  | .last s => fun x => x ∈ ofTrace l ∧ x.sid = s
  | .version k i => Writer l k i
  | .readers k => fun x => Writer l k 0 x ∨
      ∃ w t, Writer l k 0 w ∧ (ofTrace l).toAbs.wrK k w t ∧ (ofTrace l).toAbs.rel x t

/-- The SI graph of a trace. -/
abbrev graph (l : List (Arrival κ ν)) := (ofTrace l).toAbs.siGraph

/-- The predecessors of an arrival by session order or a write-read edge. -/
def Pred (l : List (Arrival κ ν)) (a : Arrival κ ν) (x : TxnId) : Prop :=
  Group l (.last a.sid) x ∨ ∃ k, Reads l a k x

/-- The children of the versions that the arrival reads. -/
def Target (l : List (Arrival κ ν)) (a : Arrival κ ν) (x : TxnId) : Prop :=
  ∃ k w, Reads l a k w ∧ (ofTrace l).toAbs.Child k w x

/-- The members of the reader groups of the keys that the arrival writes. -/
def Other (l : List (Arrival κ ν)) (a : Arrival κ ν) (x : TxnId) : Prop :=
  ∃ k, a.txn.Writes k ∧ Group l (.readers k) x

/-- Each member of a role group belongs to the history. -/
theorem Group.mem {r : Role κ} (h : Group l r x) : x ∈ ofTrace l := by
  cases r with
  | last => exact h.1
  | version => exact Writer.mem h
  | readers =>
    rcases h with hw | h
    · exact hw.mem
    obtain ⟨_, _, _, _, hr⟩ := h
    exact (mem_of_rel hr).1

/-- Each predecessor of the arrival belongs to the old history. -/
theorem Pred.mem (h : Pred l a x) : x ∈ ofTrace l := by
  rcases h with h | ⟨_, h⟩
  · exact h.1
  · exact h.mem

/-- Each target of the arrival belongs to the old history. -/
theorem Target.mem (h : Target l a x) : x ∈ ofTrace l := by
  obtain ⟨_, _, _, hc⟩ := h
  exact mem_of_toAbs_writes hc.2

/-- Both ends of an SI graph edge belong to the history. -/
theorem graph_mem (h : graph l x y) : x ∈ ofTrace l ∧ y ∈ ofTrace l := by
  rcases h with h | ⟨t, hr, _, _, _, hc, _⟩
  · exact mem_of_rel h
  · exact ⟨(mem_of_rel hr).1, mem_of_toAbs_writes hc.2⟩

/-- The old graph and the three sets for the extension exclude the new identifier. -/
theorem new_node (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    New (graph l) (Pred l a) (Target l a) (Other l a) (newId l a) := by
  have hn : newId l a ∉ ofTrace l := nextId_notMem _ _
  exact ⟨fun _ h => hn (graph_mem h).1, fun _ h => hn (graph_mem h).2,
    fun h => hn h.mem, fun h => hn h.mem, fun ⟨_, _, h⟩ => hn h.mem⟩

variable (ha : Admissible.noBlindOverwrite (l ++ [a]))
include ha

/-- With no blind overwrite, session order and the write-read relation add exactly
the edges from the predecessors to the arrival. -/
theorem rel_concat : (ofTrace (l ++ [a])).toAbs.rel x y ↔
    (ofTrace l).toAbs.rel x y ∨ Pred l a x ∧ y = newId l a := by
  have hs : (ofTrace (l ++ [a])).so x y ↔
      (ofTrace l).so x y ∨ Group l (.last a.sid) x ∧ y = newId l a := by
    rw [ofTrace_concat]
    exact so_push
  simp only [AbsHistory.rel_iff, toAbs_so, hs, AbsHistory.wr_iff, wr_concat ha, exists_or,
    exists_and_right, Pred]
  tauto

/-- Assume no blind overwrite and `Latest l a`. On each written key with an earlier writer,
the external reads use exactly the newest version. The graph adds edges into the arrival
and from its predecessors to the children of stale versions that it reads. -/
theorem graph_concat (hl : Latest l a) :
    graph (l ++ [a]) = extend (graph l) (Pred l a) (Target l a) (Other l a) (newId l a) := by
  funext x y
  apply propext
  constructor
  · rintro (he | ⟨t, he, k, w, hr, hc, hn⟩)
    · rcases (rel_concat ha).mp he with he | ⟨hp, rfl⟩
      · exact Or.inl (Or.inl he)
      · exact Or.inr (Or.inr ⟨Or.inl hp, rfl⟩)
    rcases (rel_concat ha).mp he with he | ⟨hp, rfl⟩
    · have hro := ((wr_concat ha).mp hr).resolve_right fun h =>
        ne_nextId_of_mem (mem_of_rel he).2 h.2
      rcases (child_concat ha).mp hc with hc | ⟨hw, hk, rfl⟩
      · exact Or.inl (Or.inr ⟨t, he, k, w, hro, hc, hn⟩)
      · exact .inr (.inr ⟨.inr ⟨k, hk, .inr ⟨w, t, (hl hk).mp hw, hro, he⟩⟩, rfl⟩)
    · have hnew := ((wr_concat ha).mp hr).resolve_left fun h =>
        nextId_notMem _ _ (mem_of_mem_reads h)
      have hc' := ((child_concat ha).mp hc).resolve_right fun h => hn h.2.2
      exact Or.inr (Or.inl ⟨hp, k, w, hnew.1, hc'⟩)
  · rintro ((he | ⟨t, he, k, w, hr, hc, hn⟩) | ⟨hp, k, w, hr, hc⟩ |
      ⟨hp | ⟨k, hk, hw | ⟨w, t, hw, hr, he⟩⟩, rfl⟩)
    · exact Or.inl ((rel_concat ha).mpr (Or.inl he))
    · exact Or.inr ⟨t, (rel_concat ha).mpr (Or.inl he), k, w,
        (wr_concat ha).mpr (Or.inl hr), (child_concat ha).mpr (Or.inl hc), hn⟩
    · exact Or.inr ⟨newId l a, (rel_concat ha).mpr (Or.inr ⟨hp, rfl⟩), k, w,
        (wr_concat ha).mpr (Or.inr ⟨hr, rfl⟩), (child_concat ha).mpr (Or.inl hc),
        ne_nextId_of_mem (mem_of_toAbs_writes hc.2)⟩
    · exact Or.inl ((rel_concat ha).mpr (Or.inr ⟨hp, rfl⟩))
    · exact .inl ((rel_concat ha).mpr (.inr ⟨.inr ⟨k, (hl hk).mpr hw⟩, rfl⟩))
    · exact Or.inr ⟨t, (rel_concat ha).mpr (Or.inl he), k, w, (wr_concat ha).mpr (Or.inl hr),
        (child_concat ha).mpr (Or.inr ⟨(hl hk).mpr hw, hk, rfl⟩),
        Ne.symm (ne_nextId_of_mem (mem_of_mem_reads hr))⟩

/-- Assume no blind overwrite and a prefix with writer chains and an acyclic graph.
The extension satisfies SI exactly when the arrival satisfies `Latest` and no child
of a version that it reads reaches a predecessor of the arrival. -/
theorem sat_concat (h : Chains l) (hac : Acyclic (graph l)) :
    ofTrace (l ++ [a]) ⊨ .si ↔ Latest l a ∧
      ¬ ∃ t, Target l a t ∧ _root_.IsolationMonitoring.Reach (graph l) t (Pred l a) := by
  rw [ha.sat_si_iff]
  change _ ∧ Acyclic (graph (l ++ [a])) ↔ _
  constructor
  · rintro ⟨hf, hs⟩
    have hl := h.latest ha hf
    rw [graph_concat ha hl] at hs
    exact ⟨hl, ((new_node l a).acyclic_extend hac).mp hs⟩
  · rintro ⟨hl, hs⟩
    refine ⟨(h.concat ha hl).noFork, ?_⟩
    rw [graph_concat ha hl]
    exact ((new_node l a).acyclic_extend hac).mpr hs

end IsolationMonitoring.SI.Front
