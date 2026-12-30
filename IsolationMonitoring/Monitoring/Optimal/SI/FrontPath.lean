module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontInv

/-!
# Paths to the new roles of the front checker

The arrival becomes the last transaction in its session.
For each key that it writes, the lag of each old version increases by one.
The reader group of a written key now contains only the new writer.

The three path results below assume no blind overwrite and `Latest l a`.
The two results for `Inv` also assume freshness of the extension.

* `isNew` gives the paths from the new transaction.
* `Inv.fromOld` tests paths to valid roles from old writers at lags `i` with `i + 2 ≤ d`
  and a parent in the window.
* `Inv.path` gives all the paths that the checker needs after a change of the source lags.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Relation
open Incremental (newId)

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {l : List (Arrival κ ν)} {a : Arrival κ ν} {σ : Core κ ν}
  {k u : κ} {d i : ℕ} {w x : TxnId} {r : Role κ}

/-- The arrival leaves the groups of all other sessions unchanged. -/
theorem last_keep {s : ℕ} (hs : s ≠ a.sid) :
    Group (l ++ [a]) (.last s) = Group l (.last s) := by
  funext t
  apply propext
  simp only [Group, ofTrace_concat, add, mem_push]
  constructor
  · rintro ⟨ht | rfl, he⟩
    · exact ⟨ht, he⟩
    · exact absurd he.symm hs
  · exact fun h => ⟨Or.inl h.1, h.2⟩

variable (ha : Admissible.noBlindOverwrite (l ++ [a]))
include ha

/-- With no blind overwrite, a node reaches the session of the arrival in the new
graph exactly when it reaches the arrival. -/
theorem last_new : _root_.IsolationMonitoring.Reach (graph (l ++ [a])) w
      (Group (l ++ [a]) (.last a.sid)) ↔
    ReflTransGen (graph (l ++ [a])) w (newId l a) := by
  constructor
  · rintro ⟨t, p, ht, he⟩
    rw [ofTrace_concat, add, mem_push] at ht
    rcases ht with ht | rfl
    · exact p.tail (Or.inl ((rel_concat ha).mpr (Or.inr ⟨Or.inl ⟨ht, he⟩, rfl⟩)))
    · exact p
  · intro p
    exact ⟨_, p, nextId_mem_ofTrace_split l [] a, rfl⟩

/-- For each written key the new reader group consists of the arrival alone. -/
theorem readers_new (hu : a.txn.Writes u) :
    Group (l ++ [a]) (.readers u) x ↔ x = newId l a := by
  simp only [Group]
  rw [writer_zero ha hu]
  apply or_iff_left
  rintro ⟨y, t, hy, hr, _⟩
  obtain rfl := (writer_zero ha hu).mp hy
  rcases (wr_concat ha).mp hr with hr | ⟨hr, _⟩
  · exact nextId_notMem _ _ (writer_mem_of_mem_reads hr)
  · exact nextId_notMem _ _ hr.mem

variable (hl : Latest l a)
include hl

/-- Assume no blind overwrite and `Latest l a`. The new node reaches a role
exactly when it belongs to the role. -/
theorem isNew :
    r.isNew a = true ↔
      _root_.IsolationMonitoring.Reach (graph (l ++ [a])) (newId l a) (Group (l ++ [a]) r) := by
  rw [graph_concat ha hl]
  simp only [_root_.IsolationMonitoring.Reach, reflTransGen_iff_eq (new_node l a).out_extend,
    exists_eq_left]
  cases r with
  | last s =>
    have hm : newId l a ∈ ofTrace (l ++ [a]) := nextId_mem_ofTrace_split l [] a
    simp only [Role.isNew, decide_eq_true_eq, Group, hm, true_and]
    exact eq_comm
  | version u j =>
    have hn : ∀ i, ¬ Writer l u i (newId l a) :=
      fun _ hw => nextId_notMem _ _ hw.mem
    by_cases hu : a.txn.Writes u
    · cases j <;> simp [Role.isNew, Group, hu, writer_zero ha hu, writer_succ ha hu, hn]
    · simp [Role.isNew, Group, hu, writer_keep ha hu, hn]
  | readers u =>
    by_cases hu : a.txn.Writes u
    · simp [Role.isNew, readers_new ha hu, hu]
    refine ⟨fun he => (by simp [Role.isNew, hu] at he), ?_⟩
    rintro (hw | ⟨_, _, _, _, he⟩)
    · exact absurd ((writer_keep ha hu).mp hw).mem (nextId_notMem _ _)
    rcases (rel_concat ha).mp he with he | ⟨hp, _⟩
    · exact absurd (mem_of_rel he).1 (nextId_notMem _ _)
    · exact absurd hp (new_node l a).pred

namespace Inv

variable (h : Inv d l σ) (hf : Fresh d (l ++ [a]))
include h hf

omit hl in
/-- Assume `Inv`, freshness and no blind overwrite. On a key that the arrival leaves
unchanged, the reader group keeps its members. It also includes the predecessors
of the arrival if the arrival reads the newest version. -/
theorem readers_keep (hu : ¬ a.txn.Writes u) :
    Group (l ++ [a]) (.readers u) x ↔
      Group l (.readers u) x ∨ ((u, 0) ∈ σ.reads d a ∧ Pred l a x) := by
  constructor
  · rintro (hw | ⟨y, t, hy, hr, he⟩)
    · exact .inl (.inl ((writer_keep ha hu).mp hw))
    have hw := (writer_keep ha hu).mp hy
    rcases (wr_concat ha).mp hr with hold | ⟨hnew, rfl⟩
    · have ho := ((rel_concat ha).mp he).resolve_right fun hn =>
        ne_nextId_of_mem (mem_of_mem_reads hold) hn.2
      exact .inl (.inr ⟨y, t, hw, hold, ho⟩)
    · have hp := ((rel_concat ha).mp he).resolve_left fun hn =>
        nextId_notMem _ _ (mem_of_rel hn).2
      obtain ⟨i, hi, _⟩ := hnew.lag hf
      exact Or.inr ⟨h.mem_reads.mpr ⟨by omega, y, hw, hnew⟩, hp.1⟩
  · rintro ((hw | ⟨y, t, hw, hr, he⟩) | ⟨hm, hp⟩)
    · exact .inl ((writer_keep ha hu).mpr hw)
    · exact .inr ⟨y, t, (writer_keep ha hu).mpr hw, (wr_concat ha).mpr (Or.inl hr),
        (rel_concat ha).mpr (Or.inl he)⟩
    · obtain ⟨_, y, hw, hr⟩ := h.mem_reads.mp hm
      exact .inr ⟨y, newId l a, (writer_keep ha hu).mpr hw, (wr_concat ha).mpr (Or.inr ⟨hr, rfl⟩),
        (rel_concat ha).mpr (Or.inr ⟨hp, rfl⟩)⟩

/-- Assume `Inv`, `Latest`, freshness and no blind overwrite. On an unchanged key,
a node reaches the new reader group exactly when one of two conditions holds.
The node reaches the old group in the new graph. Alternatively, the arrival reads
the newest version and the node reaches a predecessor in the old graph. -/
theorem reach_readers (hu : ¬ a.txn.Writes u) :
    _root_.IsolationMonitoring.Reach (graph (l ++ [a])) w (Group (l ++ [a]) (.readers u)) ↔
      _root_.IsolationMonitoring.Reach (graph (l ++ [a])) w (Group l (.readers u)) ∨
        ((u, 0) ∈ σ.reads d a ∧ _root_.IsolationMonitoring.Reach (graph l) w (Pred l a)) := by
  have he : _root_.IsolationMonitoring.Reach (graph (l ++ [a])) w (Pred l a) ↔
      _root_.IsolationMonitoring.Reach (graph l) w (Pred l a) := by
    rw [graph_concat ha hl]
    exact (new_node l a).reach_pred
  rw [← he]
  simp only [_root_.IsolationMonitoring.Reach, h.readers_keep ha hf hu, and_or_left, exists_or]
  exact or_congr_right (by
    constructor
    · rintro ⟨x, p, hm, hp⟩
      exact ⟨hm, x, p, hp⟩
    · rintro ⟨hm, x, p, hp⟩
      exact ⟨x, p, hm, hp⟩)

/-- Assume `Inv d l σ` and `Latest l a`. The extension has no blind overwrite and
satisfies `Fresh d`. Let the old writer at lag `i` have its parent in the old window.
The checker tests whether this writer reaches a valid role in the new graph. -/
theorem fromOld (hw : Writer l k i w) (hi : i + 1 < ((versions l k).take d).length)
    (hr : r.valid d = true) :
    σ.fromOld d a k i r = true ↔
      _root_.IsolationMonitoring.Reach (graph (l ++ [a])) w (Group (l ++ [a]) r) := by
  cases r with
  | last s =>
    rw [Core.fromOld]
    by_cases hs : s = a.sid
    · subst s
      have hlast :
          _root_.IsolationMonitoring.Reach (graph (l ++ [a])) w
              (Group (l ++ [a]) (.last a.sid)) ↔
            ReflTransGen (graph (l ++ [a])) w (newId l a) := by
        exact last_new ha
      rw [ite_eq_left rfl]
      rw [hlast]
      exact h.incoming hf ha hl hw hi
    · rw [ite_eq_right hs, last_keep hs, h.inherited hf ha hl hw hi hr]
  | version u j =>
    rw [Core.fromOld.eq_def]
    dsimp only
    by_cases hu : a.txn.Writes u
    · rw [ite_eq_left hu]
      cases j with
      | zero =>
        simpa only [Group, _root_.IsolationMonitoring.Reach, writer_zero ha hu, exists_eq_right]
          using h.incoming hf ha hl hw hi
      | succ j =>
        have hj : (Role.version u j).valid d = true := by
          simp only [Role.valid, decide_eq_true_eq] at hr ⊢
          omega
        simpa only [Group, _root_.IsolationMonitoring.Reach, writer_succ ha hu] using
          h.inherited hf ha hl hw hi hj
    · rw [ite_eq_right hu]
      simpa only [Group, _root_.IsolationMonitoring.Reach, writer_keep ha hu] using
        h.inherited hf ha hl hw hi hr
  | readers u =>
    rw [Core.fromOld]
    by_cases hu : a.txn.Writes u
    · rw [ite_eq_left hu]
      simpa only [_root_.IsolationMonitoring.Reach, readers_new ha hu, exists_eq_right] using
        h.incoming hf ha hl hw hi
    · rw [ite_eq_right hu, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        h.inherited hf ha hl hw hi hr, h.direct hf hw hi, h.reach_readers ha hl hf hu]

/-- Assume `Inv d l σ` and `Latest l a`. The extension has no blind overwrite and
satisfies `Fresh d`. For a writer with a parent in the new window, the path query
tests reachability to a valid role in the new graph. -/
theorem path (hw : Writer (l ++ [a]) k i w)
    (hi : i + 1 < ((versions (l ++ [a]) k).take d).length) (hr : r.valid d = true) :
    σ.path d a r k i = true ↔
      _root_.IsolationMonitoring.Reach (graph (l ++ [a])) w (Group (l ++ [a]) r) := by
  rw [Core.path.eq_def]
  by_cases hk : a.txn.Writes k
  · rw [ite_eq_left hk]
    cases i with
    | zero =>
      obtain rfl := (writer_zero ha hk).mp hw
      exact isNew ha hl
    | succ j =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
      refine h.fromOld ha hl hf ((writer_succ ha hk).mp hw) ?_ hr
      simp only [versions_concat, hv, Option.toList_some, List.length_take, List.length_append,
        List.length_singleton] at hi ⊢
      omega
  · rw [ite_eq_right hk]
    rw [versions_concat, Txn.lastWrite_eq_none.mpr hk, Option.toList_none, List.nil_append] at hi
    exact h.fromOld ha hl hf ((writer_keep ha hk).mp hw) hi hr

end Inv

end IsolationMonitoring.SI.Front
