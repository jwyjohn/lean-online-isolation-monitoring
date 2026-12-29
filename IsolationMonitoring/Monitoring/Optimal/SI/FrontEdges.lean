module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontGraph
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontVersions

/-!
# The new edges of the SI graph with no blind overwrite

`Role` names a group of transactions. `Group` specifies the ends of the paths to each role.
For the readers of the newest version, the last edge must be in session order or the
write-read relation. Thus the group contains the sources of these last edges.

`graph_concat` gives the edges of the SI graph after one arrival. The graph gets edges
from predecessors to the children of stale versions and edges into the new node.
`sat_concat` uses these edges to test for a cycle.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Relation

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {l : List (Arrival κ ν)} {a : Arrival κ ν} {k : κ} {x y : TxnId}

/-- A target for a path in the SI graph. -/
inductive Role (κ : Type) where
  /-- The last transaction in a session. -/
  | last (s : ℕ)
  /-- The writer of the version with the given lag. -/
  | version (k : κ) (i : ℕ)
  /-- The readers of the newest version of a key. -/
  | readers (k : κ)

/-- The set of possible ends for a path. A path to any transaction of a session also reaches
its last transaction. For readers the path stops just before the last edge. -/
def Group (l : List (Arrival κ ν)) : Role κ → TxnId → Prop
  | .last s => fun x => x ∈ ofTrace l ∧ x.sid = s
  | .version k i => Writer l k i
  | .readers k => fun x => ∃ w t, Writer l k 0 w ∧ (ofTrace l).toAbs.wrK k w t ∧
      (ofTrace l).toAbs.rel x t

/-- The SI graph of a trace. -/
abbrev graph (l : List (Arrival κ ν)) := (ofTrace l).toAbs.siGraph

/-- The predecessors of an arrival by session order or a write-read edge. -/
def Pred (l : List (Arrival κ ν)) (a : Arrival κ ν) (x : TxnId) : Prop :=
  Group l (.last a.sid) x ∨ ∃ k, Reads l a k x

/-- The children of the versions that the arrival reads. -/
def Target (l : List (Arrival κ ν)) (a : Arrival κ ν) (x : TxnId) : Prop :=
  ∃ k w, Reads l a k w ∧ (ofTrace l).toAbs.Child k w x

/-- The predecessors of the readers of the newest version of a written key. -/
def Other (l : List (Arrival κ ν)) (a : Arrival κ ν) (x : TxnId) : Prop :=
  ∃ k, a.txn.Writes k ∧ Group l (.readers k) x

theorem Group.mem {r : Role κ} (h : Group l r x) : x ∈ ofTrace l := by
  cases r with
  | last => exact h.1
  | version => exact Writer.mem h
  | readers =>
    obtain ⟨_, _, _, _, hr⟩ := h
    exact (mem_of_rel hr).1

theorem Pred.mem (h : Pred l a x) : x ∈ ofTrace l := by
  rcases h with h | ⟨_, h⟩
  · exact h.1
  · exact h.mem

theorem Target.mem (h : Target l a x) : x ∈ ofTrace l := by
  obtain ⟨_, _, _, hc⟩ := h
  exact mem_of_toAbs_writes hc.2

theorem graph_mem (h : graph l x y) : x ∈ ofTrace l ∧ y ∈ ofTrace l := by
  rcases h with h | ⟨t, hr, _, _, _, hc, _⟩
  · exact mem_of_rel h
  · exact ⟨(mem_of_rel hr).1, mem_of_toAbs_writes hc.2⟩

theorem new_node (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    New (graph l) (Pred l a) (Target l a) (Other l a) (node l a) := by
  have hn : node l a ∉ ofTrace l := nextId_notMem _ _
  exact ⟨fun _ h => hn (graph_mem h).1, fun _ h => hn (graph_mem h).2,
    fun h => hn h.mem, fun h => hn h.mem, fun ⟨_, _, h⟩ => hn h.mem⟩

variable (ha : Admissible.noBlindOverwrite (l ++ [a]))
include ha

theorem rel_concat : (ofTrace (l ++ [a])).toAbs.rel x y ↔
    (ofTrace l).toAbs.rel x y ∨ Pred l a x ∧ y = node l a := by
  have hs : (ofTrace (l ++ [a])).so x y ↔
      (ofTrace l).so x y ∨ Group l (.last a.sid) x ∧ y = node l a := by
    rw [ofTrace_concat]
    exact so_push
  simp only [AbsHistory.rel_iff, toAbs_so, hs, AbsHistory.wr_iff, wr_concat ha, exists_or,
    exists_and_right, Pred]
  tauto

/-- With no blind overwrite, a write of a key consumes all the reads of its newest version.
An arrival that reads a stale version adds edges to its child. -/
theorem graph_concat (hl : Latest l a) :
    graph (l ++ [a]) = extend (graph l) (Pred l a) (Target l a) (Other l a) (node l a) := by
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
      · exact Or.inr (Or.inr ⟨Or.inr ⟨k, hk, w, t, (hl hk).mp hw, hro, he⟩, rfl⟩)
    · have hnew := ((wr_concat ha).mp hr).resolve_left fun h =>
        nextId_notMem _ _ (mem_of_mem_reads h)
      have hc' := ((child_concat ha).mp hc).resolve_right fun h => hn h.2.2
      exact Or.inr (Or.inl ⟨hp, k, w, hnew.1, hc'⟩)
  · rintro ((he | ⟨t, he, k, w, hr, hc, hn⟩) | ⟨hp, k, w, hr, hc⟩ |
      ⟨hp | ⟨k, hk, w, t, hw, hr, he⟩, rfl⟩)
    · exact Or.inl ((rel_concat ha).mpr (Or.inl he))
    · exact Or.inr ⟨t, (rel_concat ha).mpr (Or.inl he), k, w,
        (wr_concat ha).mpr (Or.inl hr), (child_concat ha).mpr (Or.inl hc), hn⟩
    · exact Or.inr ⟨node l a, (rel_concat ha).mpr (Or.inr ⟨hp, rfl⟩), k, w,
        (wr_concat ha).mpr (Or.inr ⟨hr, rfl⟩), (child_concat ha).mpr (Or.inl hc),
        ne_nextId_of_mem (mem_of_toAbs_writes hc.2)⟩
    · exact Or.inl ((rel_concat ha).mpr (Or.inr ⟨hp, rfl⟩))
    · exact Or.inr ⟨t, (rel_concat ha).mpr (Or.inl he), k, w, (wr_concat ha).mpr (Or.inl hr),
        (child_concat ha).mpr (Or.inr ⟨(hl hk).mpr hw, hk, rfl⟩),
        Ne.symm (ne_nextId_of_mem (mem_of_mem_reads hr))⟩

/-- With no blind overwrite, the next step must avoid a fork and a path from a child of a
stale version to a predecessor of the arrival. -/
theorem sat_concat (h : Chains l) (hac : Acyclic (graph l)) :
    ofTrace (l ++ [a]) ⊨ .si ↔ Latest l a ∧ ¬ ∃ t, Target l a t ∧ Reach (graph l) t (Pred l a) := by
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
