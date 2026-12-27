module

public import IsolationMonitoring.Monitoring.Incremental.Checker
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The number of queries of the incremental checker

This file counts the queries of one step of the incremental checker. The count does not depend
on the implementation of the queries.

## What the count contains

The count contains the instructions of the query program (`ReachProg`) only: each `addEdge` and
each `reachable` is one query. It does not contain the local computation of the step. The step
finds the inferred edges from the full history. For CC, this computation tests paths of `so ∪ wr`
(`Level.premiseFin`). These tests are not queries of the program, and they have no cost in this
model. Thus the count is not a time bound for the checker.

## Main definitions

* `Incremental.stepQueries R M l a`: the number of queries of the step for the arrival `a` after
  the arrivals `l`.

## Main statements

* `Incremental.numQueries_stepProg`: from each state, the step makes one query for each base
  edge and two queries for each new inferred edge.
* `Incremental.mem_checker_added_iff`: after a `prefixResolved` input, the added inferred edges
  are the inferred edges of the history.
* `Incremental.stepQueries_checker`: **the exact count.** The step makes one query for the
  session edge (if the session has an earlier transaction), one query for each write-read edge
  into the new transaction, and two queries for each new inferred edge.
* `Incremental.time_stepProg_le`: if each query uses at most `c` time units, the queries of the
  step use at most `c` time units for each counted query.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation Cslib.Algorithms.Lean

/-! ### General lemmas -/

/-- The number of elements of a set is the length of each list without duplicates that has the
same elements. -/
theorem ncard_eq_length {α : Type*} [DecidableEq α] {S : Set α} {L : List α} (hL : L.Nodup)
    (h : ∀ x, x ∈ L ↔ x ∈ S) : S.ncard = L.length := by
  have hS : S = {x | x ∈ L} := Set.ext fun x => (h x).symm
  rw [hS, List.ncard_ofPred_mem, List.dedup_eq_self.mpr hL]

/-! ### The count from an arbitrary state -/

variable {κ ν : Type}

/-- A session with an earlier transaction gives one session edge. -/
theorem length_sessionEdges (H : History κ ν) (s : ℕ) :
    (sessionEdges H s).length = if H.session s = [] then 0 else 1 := by
  unfold sessionEdges
  split <;> rename_i h
  · simp [List.length_eq_zero_iff.mp h]
  · have hne : H.session s ≠ [] := fun e => by simp [e] at h
    simp [hne]

variable [DecidableEq κ] [DecidableEq ν] {R : EdgeRule κ ν} {M : ReachImpl TxnId}
  {I : Level} {l : List (Arrival κ ν)} {a : Arrival κ ν}

/-- The number of write-read edges is the number of transactions that the new transaction
reads. -/
theorem length_wrEdges (H : History κ ν) (a : Arrival κ ν) :
    (wrEdges H a).length = {u | (H.add a).toAbs.wr u (H.nextId a.sid)}.ncard := by
  rw [wrEdges, List.length_map]
  exact List.ncard_ofPred_mem.symm

/--
The number of queries of the step for the arrival `a` after the arrivals `l`.

The definition accepts each rule, each implementation, and each input. It counts the
instructions of the query program only: each `addEdge` and each `reachable`. The computation of
the edge lists has no cost in this model. Thus the number is not a time bound.
-/
def stepQueries (R : EdgeRule κ ν) (M : ReachImpl TxnId) (l : List (Arrival κ ν))
    (a : Arrival κ ν) : ℕ :=
  M.numQueries (stepProg R ((checkerOf R M).run l).1 a) ((checkerOf R M).run l).2

/--
From each state, the step makes one query for each base edge and two queries for each inferred
edge that it adds.
-/
theorem numQueries_stepProg (R : EdgeRule κ ν) (M : ReachImpl TxnId) (c : LocalState κ ν)
    (g : M.State) (a : Arrival κ ν) :
    M.numQueries (stepProg R c a) g =
      (if c.hist.session a.sid = [] then 0 else 1) +
      {u | (c.hist.add a).toAbs.wr u (c.hist.nextId a.sid)}.ncard +
      2 * (newEdges R c a).length := by
  rw [stepProg, numQueries_bind, numQueries_bind, numQueries_addEdges, numQueries_addChecked,
    baseEdges, List.length_append, length_sessionEdges, length_wrEdges]
  rfl

/-- The number of queries of one step after the arrivals `l`, with the number of inferred edges
that the step adds. -/
theorem stepQueries_eq (R : EdgeRule κ ν) (M : ReachImpl TxnId) (l : List (Arrival κ ν))
    (a : Arrival κ ν) :
    stepQueries R M l a =
      (if (ofTrace l).session a.sid = [] then 0 else 1) +
      {u | (ofTrace (l ++ [a])).toAbs.wr u (newId l a)}.ncard +
      2 * (newEdges R ((checkerOf R M).run l).1 a).length := by
  rw [stepQueries, numQueries_stepProg, checkerOf_hist, ofTrace_concat]
  rfl

/-- If each query uses at most `c` time units, the queries of one step use at most `c` time
units for each counted query. The local computation has no cost in this model. -/
theorem time_stepProg_le (c : ℕ) (hadd : ∀ s u v, (M.addEdge s u v).time ≤ c)
    (hreach : ∀ s u v, (M.reachable s u v).time ≤ c) (R : EdgeRule κ ν)
    (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    (M.run (stepProg R ((checkerOf R M).run l).1 a) ((checkerOf R M).run l).2).time ≤
      c * stepQueries R M l a :=
  ReachImpl.run_time_le c hadd hreach _ _

/-! ### The exact count of the incremental checker -/

/-- An edge is a new edge of the rule `fullRule I` if and only if the new transaction gives it
and the checker did not add it before. -/
theorem mem_newEdges_checker_iff {e : TxnId × TxnId} :
    e ∈ newEdges (fullRule I) ((checker I M).run l).1 a ↔
      inferredBy I (ofTrace (l ++ [a])).toAbs (newId l a) e.1 e.2 ∧
        e ∉ ((checker I M).run l).1.added := by
  have hhist : ((checker I M).run l).1.hist = ofTrace l := checkerOf_hist (fullRule I) M l
  rw [mem_newEdges, mem_fullRule_edges, hhist, ofTrace_concat]
  exact Iff.rfl

/-- After a `prefixResolved` input, the added inferred edges are the inferred edges of the
history. This is true for each implementation of the queries. -/
theorem mem_checker_added_iff (hI : I ≤ .cc) (hw : Admissible.prefixResolved l)
    (e : TxnId × TxnId) :
    e ∈ ((checker I M).run l).1.added ↔ (ofTrace l).toAbs.inferred I.premise e.1 e.2 := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩
    exact absurd (mem_of_saturation (I := I) (Or.inr h)).1 (notMem_empty _)
  | append_singleton l a ih =>
    have ih := ih (hw.of_prefix (List.prefix_append _ _))
    have hstep : ((checker I M).run (l ++ [a])).1.added =
        newEdges (fullRule I) ((checker I M).run l).1 a ++ ((checker I M).run l).1.added := by
      rw [OnlineChecker.run_concat]
      exact congrArg (fun x => x.1.added) (run_stepProg (fullRule I) M _ _ a)
    rw [hstep, List.mem_append, mem_newEdges_checker_iff, inferred_concat_iff hI hw, ← ih]
    by_cases h : e ∈ ((checker I M).run l).1.added <;> simp [h]

/--
**The exact number of queries.** Let `l ++ [a]` satisfy `prefixResolved`, let `t` be the new
transaction, and let `I ≤ cc`. The step for the arrival `a` makes

* one query for the session edge, if the session of `t` has an earlier transaction;
* one query for each write-read edge into `t`;
* two queries for each new inferred edge: each inferred edge of the new history that is not an
  inferred edge of the old history.

The count is the same for each implementation `M`. It does not contain the local computation that
finds the inferred edges.
-/
theorem stepQueries_checker (hI : I ≤ .cc) (M : ReachImpl TxnId)
    (hw : Admissible.prefixResolved (l ++ [a])) :
    stepQueries (fullRule I) M l a =
      (if (ofTrace l).session a.sid = [] then 0 else 1) +
      {u | (ofTrace (l ++ [a])).toAbs.wr u (newId l a)}.ncard +
      2 * {e : TxnId × TxnId | (ofTrace (l ++ [a])).toAbs.inferred I.premise e.1 e.2 ∧
        ¬ (ofTrace l).toAbs.inferred I.premise e.1 e.2}.ncard := by
  have hnew : {e : TxnId × TxnId | (ofTrace (l ++ [a])).toAbs.inferred I.premise e.1 e.2 ∧
      ¬ (ofTrace l).toAbs.inferred I.premise e.1 e.2}.ncard =
        (newEdges (fullRule I) ((checkerOf (fullRule I) M).run l).1 a).length := by
    refine ncard_eq_length (nodup_newEdges _ _ _) fun e => mem_newEdges_checker_iff.trans ?_
    rw [mem_checker_added_iff hI (hw.of_prefix (List.prefix_append _ _)), Set.mem_ofPred_eq,
      inferred_concat_iff hI hw]
    exact ⟨fun h => ⟨Or.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left h.2, h.2⟩⟩
  rw [stepQueries_eq, hnew]

/-- **The exact number of queries** (`stepQueries_checker`) for writer-first inputs. -/
theorem stepQueries_checker_of_writerFirst (hI : I ≤ .cc) (M : ReachImpl TxnId)
    (hw : Admissible.writerFirst (l ++ [a])) :
    stepQueries (fullRule I) M l a =
      (if (ofTrace l).session a.sid = [] then 0 else 1) +
      {u | (ofTrace (l ++ [a])).toAbs.wr u (newId l a)}.ncard +
      2 * {e : TxnId × TxnId | (ofTrace (l ++ [a])).toAbs.inferred I.premise e.1 e.2 ∧
        ¬ (ofTrace l).toAbs.inferred I.premise e.1 e.2}.ncard :=
  stepQueries_checker hI M hw.prefixResolved

end IsolationMonitoring.Incremental
