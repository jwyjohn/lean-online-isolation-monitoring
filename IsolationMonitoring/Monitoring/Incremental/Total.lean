module

public import IsolationMonitoring.Complexity.Params
public import IsolationMonitoring.Monitoring.Incremental.Arrivals
public import IsolationMonitoring.Monitoring.Incremental.Count
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

/-!
# The total number of queries of the incremental checker

This file adds the numbers of queries of all steps of a run. Let `I ≤ cc`, and let the input satisfy
`Admissible.prefixResolved`. Then the total for the rule `fullRule I` has a closed form with four
numbers of the last history:

* `N`: the number of transactions;
* `s`: the number of sessions that have a transaction;
* `W`: the number of write-read pairs;
* `D`: the number of inferred pairs.

The closed form is `total + s = N + W + 2 * D` (`Incremental.totalQueries_checker`). It is only for
the rule `fullRule I` under these two conditions. A general rule can select a pair that is not an
inferred edge, for example a base edge. The closed form does not count the queries for such a pair.

## What the count contains

The total contains the instructions of the query programs only: each `addEdge` and each `reachable`
is one query. It does not contain these computations:

* the search for the writer of each read, and the lists of the base edges;
* the computation of the pairs that the rule selects, and the test if a pair is in the list `added`;
* for `fullRule .cc`, the tests of paths of `so ∪ wr` in this computation;
* the local test `selfRead` and the update of the history.

Thus the total is not a time bound for the checker.

## Main definitions

* `Incremental.totalQueries R M l`: the number of queries of the run on the input `l`.
* `Incremental.queryRun R M l`: the run on `l` with the time of its queries.
* `Incremental.numExtReads l`: the number of external reads of the input.
* `Incremental.orderedPairs L`: the pairs of an earlier and a later element of a list.

## Main statements

* `Incremental.totalQueries_concat`: one more arrival adds the number of queries of its step.
* `Incremental.totalQueries_congr`: for each rule and each input, the total is the same for each two
  implementations.
* `Incremental.totalQueries_checker`: **the closed form** for `fullRule`, for `I ≤ cc` and an input
  that satisfies `prefixResolved`.
* `Incremental.time_queryRun_le`: if each query uses at most `c` time units, the queries of the run
  use at most `c * totalQueries R M l` time units.
* `Incremental.ncard_wr_le`: `W` is at most the number of external reads.
* `Incremental.two_mul_ncard_inferred_le`: if the history satisfies `I ≤ cc`, then
  `2 * D ≤ N * (N - 1)`.
* `Incremental.totalQueries_le_of_sat`: the bound on the total for `fullRule I` and `I ≤ cc`. The
  input satisfies `prefixResolved`, and its history satisfies `I`.
* `Incremental.ncard_inferred_rc_le`: a bound on `D` for RC, if each transaction has at most `r`
  external reads.
* `Incremental.totalQueries_rc_le`: the bound `N * (r * r + 1)` on the total for `fullRule .rc`. The
  input satisfies `prefixResolved`, and each transaction has at most `r` external reads.
* `Incremental.totalQueries_rc_le_of_size_one`: the bound `2 * N` on the total for `fullRule .rc`.
  The input satisfies `prefixResolved`, and each transaction has one operation.

The names with `_of_writerFirst` give the same statements for writer-first inputs.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation Cslib.Algorithms.Lean

variable {κ ν : Type}

/-! ### General lemmas -/

/-- The pairs of an earlier element and a later element of a list. -/
def orderedPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: L => L.map (Prod.mk x) ++ orderedPairs L

theorem length_orderedPairs {α : Type*} (L : List α) :
    (orderedPairs L).length = L.length * (L.length - 1) / 2 := by
  have h : 2 * (orderedPairs L).length = L.length * (L.length - 1) := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [orderedPairs, List.length_append, List.length_map, Nat.mul_add, ih, List.length_cons,
        Nat.add_sub_cancel]
      cases L.length with
      | zero => rfl
      | succ n =>
        rw [Nat.add_sub_cancel]
        ring
  omega

theorem mem_orderedPairs {α : Type*} {L : List α} {i j : ℕ} {x y : α} (hij : i < j)
    (hx : L[i]? = some x) (hy : L[j]? = some y) : (x, y) ∈ orderedPairs L := by
  induction L generalizing i j with
  | nil => simp at hx
  | cons z L ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
    rw [List.getElem?_cons_succ] at hy
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hx
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? hy))
    | succ i => exact List.mem_append_right _ (ih (Nat.lt_of_succ_lt_succ hij) hx hy)

/-- A relation on the transactions of a history has a finite number of pairs. -/
theorem finite_pairs {H : History κ ν} {ρ : TxnId → TxnId → Prop}
    (h : ∀ u v, ρ u v → u ∈ H ∧ v ∈ H) : {e : TxnId × TxnId | ρ e.1 e.2}.Finite := by
  refine (List.finite_toSet (H.ids ×ˢ H.ids)).subset fun e he => ?_
  obtain ⟨hu, hv⟩ := h _ _ he
  exact List.mem_product.mpr ⟨mem_ids.mpr hu, mem_ids.mpr hv⟩

/-- A transaction has at most as many external reads as operations. -/
theorem length_extReads_le_size [DecidableEq κ] (T : Txn κ ν) : T.extReads.length ≤ T.size := by
  have h (w : κ → Option ν) (ops : List (Op κ ν)) :
      (Txn.extReadsAux w ops).length ≤ ops.length := by
    induction ops generalizing w with
    | nil => exact Nat.le_refl _
    | cons o ops ih =>
      cases o with
      | read k v =>
        unfold Txn.extReadsAux
        split
        · exact (ih w).trans (Nat.le_succ _)
        · exact Nat.succ_le_succ (ih w)
      | write k v => exact (ih _).trans (Nat.le_succ _)
  exact h _ _

variable [DecidableEq κ] [DecidableEq ν]

theorem mem_of_wr {H : History κ ν} {u v : TxnId} (h : H.toAbs.wr u v) : u ∈ H ∧ v ∈ H :=
  mem_of_rel (Or.inr h)

theorem mem_of_inferred {H : History κ ν} {I : Level} {u v : TxnId}
    (h : H.toAbs.inferred I.premise u v) : u ∈ H ∧ v ∈ H :=
  mem_of_saturation (I := I) (Or.inr h)

/-! ### The total -/

/-- The number of queries of the steps for the arrivals `l` after the arrivals `p`. -/
def queriesFrom (R : EdgeRule κ ν) (M : ReachImpl TxnId) (p : List (Arrival κ ν)) :
    List (Arrival κ ν) → ℕ
  | [] => 0
  | a :: l => stepQueries R M p a + queriesFrom R M (p ++ [a]) l

/--
The total number of queries of the run on the input `l`. It is the sum of `stepQueries R M p a` for
each prefix `p ++ [a]` of `l`.

The definition accepts each rule, each implementation, and each input. It counts the instructions
of the query programs only. The local computation of the steps has no cost in this model.
-/
def totalQueries (R : EdgeRule κ ν) (M : ReachImpl TxnId) (l : List (Arrival κ ν)) : ℕ :=
  queriesFrom R M [] l

variable {R : EdgeRule κ ν} {M : ReachImpl TxnId} {I : Level} {l : List (Arrival κ ν)}
  {a : Arrival κ ν}

theorem queriesFrom_append (p l₁ l₂ : List (Arrival κ ν)) :
    queriesFrom R M p (l₁ ++ l₂) = queriesFrom R M p l₁ + queriesFrom R M (p ++ l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => simp [queriesFrom]
  | cons a l₁ ih => simp [queriesFrom, ih, Nat.add_assoc]

@[simp] theorem totalQueries_nil : totalQueries R M [] = 0 := rfl

/-- One more arrival adds the number of queries of its step. -/
theorem totalQueries_concat :
    totalQueries R M (l ++ [a]) = totalQueries R M l + stepQueries R M l a := by
  simp [totalQueries, queriesFrom_append, queriesFrom]

/-- The total of a prefix is at most the total of the input. -/
theorem totalQueries_le_of_prefix {l₁ l₂ : List (Arrival κ ν)} (h : l₁ <+: l₂) :
    totalQueries R M l₁ ≤ totalQueries R M l₂ := by
  obtain ⟨r, rfl⟩ := h
  rw [totalQueries, totalQueries, queriesFrom_append]
  exact Nat.le_add_right _ _

/-- The list `added` of the checker does not depend on the implementation. This is true for each
rule and each input, and the implementations can be incorrect. -/
theorem checkerOf_added_congr (R : EdgeRule κ ν) (M₁ M₂ : ReachImpl TxnId)
    (l : List (Arrival κ ν)) :
    ((checkerOf R M₁).run l).1.added = ((checkerOf R M₂).run l).1.added := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have h (M : ReachImpl TxnId) : ((checkerOf R M).run (l ++ [a])).1.added =
        newEdges R ((checkerOf R M).run l).1 a ++ ((checkerOf R M).run l).1.added := by
      rw [OnlineChecker.run_concat]
      exact congrArg (fun x => x.1.added) (run_stepProg R M _ _ a)
    rw [h, h, newEdges, newEdges, checkerOf_hist, checkerOf_hist, ih]

/-- **The total does not depend on the implementation.** This is true for each rule and each
input, and the implementations can be incorrect. -/
theorem totalQueries_congr (R : EdgeRule κ ν) (M₁ M₂ : ReachImpl TxnId)
    (l : List (Arrival κ ν)) : totalQueries R M₁ l = totalQueries R M₂ l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [totalQueries_concat, totalQueries_concat, ih, stepQueries_eq, stepQueries_eq, newEdges,
      newEdges, checkerOf_hist, checkerOf_hist, checkerOf_added_congr R M₁ M₂]

/-! ### The closed form -/

omit [DecidableEq κ] [DecidableEq ν] in
/-- If the session of the arrival `a` has no transaction, the arrival increases the number of
nonempty sessions by one. If not, this number stays the same. -/
theorem ncard_sessions_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    {s | (ofTrace (l ++ [a])).session s ≠ []}.ncard =
      {s | (ofTrace l).session s ≠ []}.ncard +
        if (ofTrace l).session a.sid = [] then 1 else 0 := by
  have hset : {s | (ofTrace (l ++ [a])).session s ≠ []} =
      insert a.sid {s | (ofTrace l).session s ≠ []} := by
    ext s
    simp only [Set.mem_ofPred_eq, session_ofTrace_ne_nil_iff, Set.mem_insert_iff, List.mem_append,
      List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    rw [or_comm, eq_comm]
  have hfin : {s | (ofTrace l).session s ≠ []}.Finite := by
    refine (List.finite_toSet (l.map Arrival.sid)).subset fun s hs => ?_
    obtain ⟨b, hb, rfl⟩ := session_ofTrace_ne_nil_iff.mp hs
    exact List.mem_map_of_mem hb
  rw [hset]
  split <;> rename_i h
  · exact Set.ncard_insert_of_notMem (fun hs => hs h) hfin
  · rw [Set.insert_eq_of_mem h, Nat.add_zero]

/-- Let `l ++ [a]` satisfy `prefixResolved`. The arrival `a` increases the number of write-read
pairs by the number of write-read edges into the new transaction. -/
theorem ncard_wr_concat (hw : Admissible.prefixResolved (l ++ [a])) :
    {e : TxnId × TxnId | (ofTrace (l ++ [a])).toAbs.wr e.1 e.2}.ncard =
      {e : TxnId × TxnId | (ofTrace l).toAbs.wr e.1 e.2}.ncard +
        {u | (ofTrace (l ++ [a])).toAbs.wr u (newId l a)}.ncard := by
  obtain ⟨hd, hr⟩ := push_of_prefixResolved hw
  have hset : {e : TxnId × TxnId | (ofTrace (l ++ [a])).toAbs.wr e.1 e.2} =
      {e : TxnId × TxnId | (ofTrace l).toAbs.wr e.1 e.2} ∪
        (fun u => (u, newId l a)) '' {u | (ofTrace (l ++ [a])).toAbs.wr u (newId l a)} := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hv : v = newId l a
      · exact Or.inr ⟨u, hv ▸ h, rfl, hv.symm⟩
      · rw [ofTrace_concat] at h
        exact Or.inl (push_wr_of_ne hd hr hv h)
    · rintro (h | ⟨u, h, rfl, rfl⟩)
      · exact AbsHistory.wr_mono
          (toAbs_mono (ofTrace_le_of_prefix (List.prefix_append _ _)) hw.1) _ _ h
      · exact h
  have hfin : {u | (ofTrace (l ++ [a])).toAbs.wr u (newId l a)}.Finite :=
    (List.finite_toSet (ofTrace (l ++ [a])).ids).subset fun u hu => mem_ids.mpr (mem_of_wr hu).1
  rw [hset, Set.ncard_union_eq ?_ (finite_pairs fun _ _ => mem_of_wr) (hfin.image _),
    Set.ncard_image_of_injective _ fun u v h => congrArg Prod.fst h]
  refine Set.disjoint_left.mpr ?_
  rintro ⟨u, v⟩ h ⟨u', -, he⟩
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  exact nextId_notMem _ _ (mem_of_wr h).2

/-- Let `l ++ [a]` satisfy `prefixResolved`. The arrival `a` increases the number of inferred pairs
by the number of inferred pairs that are not in the old history. This is true for each level. -/
theorem ncard_inferred_concat (I : Level) (hw : Admissible.prefixResolved (l ++ [a])) :
    {e : TxnId × TxnId | (ofTrace (l ++ [a])).toAbs.inferred I.premise e.1 e.2}.ncard =
      {e : TxnId × TxnId | (ofTrace l).toAbs.inferred I.premise e.1 e.2}.ncard +
        {e : TxnId × TxnId | (ofTrace (l ++ [a])).toAbs.inferred I.premise e.1 e.2 ∧
          ¬ (ofTrace l).toAbs.inferred I.premise e.1 e.2}.ncard := by
  have hsub : {e : TxnId × TxnId | (ofTrace l).toAbs.inferred I.premise e.1 e.2} ⊆
      {e : TxnId × TxnId | (ofTrace (l ++ [a])).toAbs.inferred I.premise e.1 e.2} := fun e he =>
    inferred_mono (toAbs_mono (ofTrace_le_of_prefix (List.prefix_append _ _)) hw.1) _ _ he
  rw [Nat.add_comm]
  exact (Set.ncard_sdiff_add_ncard_of_subset hsub
    (finite_pairs (H := ofTrace (l ++ [a])) fun _ _ h => mem_of_inferred h)).symm

/--
**The closed form of the total for the rule `fullRule`.** Let `I ≤ cc`, and let the input `l`
satisfy `prefixResolved`. The total number of queries and the number of nonempty sessions have the
sum `N + W + 2 * D`. Here `N` is the number of transactions, `W` is the number of write-read pairs,
and `D` is the number of inferred pairs of the history.

The count is the same for each implementation `M`. It does not contain the local computation of the
steps.
-/
theorem totalQueries_checker (hI : I ≤ .cc) (M : ReachImpl TxnId)
    (hw : Admissible.prefixResolved l) :
    totalQueries (fullRule I) M l + {s | (ofTrace l).session s ≠ []}.ncard =
      (ofTrace l).numTxns + {e : TxnId × TxnId | (ofTrace l).toAbs.wr e.1 e.2}.ncard +
        2 * {e : TxnId × TxnId | (ofTrace l).toAbs.inferred I.premise e.1 e.2}.ncard := by
  induction l using List.reverseRecOn with
  | nil =>
    have h₁ : {e : TxnId × TxnId | (ofTrace ([] : List (Arrival κ ν))).toAbs.wr e.1 e.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he => notMem_empty _ (mem_of_wr he).1
    have h₂ : {e : TxnId × TxnId |
        (ofTrace ([] : List (Arrival κ ν))).toAbs.inferred I.premise e.1 e.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he => notMem_empty _ (mem_of_inferred he).1
    rw [h₁, h₂, numTxns_ofTrace]
    simp
  | append_singleton l a ih =>
    have ih := ih (hw.of_prefix (List.prefix_append _ _))
    rw [numTxns_ofTrace] at ih ⊢
    rw [totalQueries_concat, stepQueries_checker hI M hw, ncard_sessions_concat,
      ncard_wr_concat hw, ncard_inferred_concat I hw, List.length_append, List.length_singleton]
    split <;> omega

/-- **The closed form of the total** (`totalQueries_checker`), for `I ≤ cc` and a writer-first
input. -/
theorem totalQueries_checker_of_writerFirst (hI : I ≤ .cc) (M : ReachImpl TxnId)
    (hw : Admissible.writerFirst l) :
    totalQueries (fullRule I) M l + {s | (ofTrace l).session s ≠ []}.ncard =
      (ofTrace l).numTxns + {e : TxnId × TxnId | (ofTrace l).toAbs.wr e.1 e.2}.ncard +
        2 * {e : TxnId × TxnId | (ofTrace l).toAbs.inferred I.premise e.1 e.2}.ncard :=
  totalQueries_checker hI M hw.prefixResolved

/-! ### The time of the queries -/

/--
The run of the checker on the input `l` with the time of its queries. The result is the state of
the checker after `l` (`queryRun_ret`). The time is the sum of the times of the `addEdge` and
`reachable` operations of the implementation. The local computation of the steps has no cost.
-/
def queryRun (R : EdgeRule κ ν) (M : ReachImpl TxnId) (l : List (Arrival κ ν)) :
    TimeM ℕ (LocalState κ ν × M.State) :=
  foldlT (fun s a => M.run (stepProg R s.1 a) s.2) (⟨∅, [], true⟩, M.empty) l

/-- The result of the run with times is the state of the checker. -/
theorem queryRun_ret (R : EdgeRule κ ν) (M : ReachImpl TxnId) (l : List (Arrival κ ν)) :
    (queryRun R M l).ret = (checkerOf R M).run l := foldlT_ret _ _ _

/--
**The time of the queries of the full run.** Let each query use at most `c` time units, from each
state of the implementation. Then the queries of the run on `l` use at most
`c * totalQueries R M l` time units. This is true for each rule and each input, and the
implementation can be incorrect.

The time does not contain the local computation of the steps. The checker finds the writers of the
reads and the edge lists from the full history. For the rule `fullRule .cc`, this computation
includes tests of paths of `so ∪ wr`.
-/
theorem time_queryRun_le (c : ℕ) (hadd : ∀ s u v, (M.addEdge s u v).time ≤ c)
    (hreach : ∀ s u v, (M.reachable s u v).time ≤ c) (R : EdgeRule κ ν)
    (l : List (Arrival κ ν)) : (queryRun R M l).time ≤ c * totalQueries R M l := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton l a ih =>
    have h := time_stepProg_le c hadd hreach R l a
    rw [← queryRun_ret] at h
    have htime : (queryRun R M (l ++ [a])).time = (queryRun R M l).time +
        (M.run (stepProg R (queryRun R M l).ret.1 a) (queryRun R M l).ret.2).time := by
      rw [queryRun, foldlT_time_append, foldlT_cons, TimeM.time_bind]
      rfl
    rw [htime, totalQueries_concat, Nat.mul_add]
    exact Nat.add_le_add ih h

/-! ### Upper bounds -/

/-- The number of external reads of the input. -/
def numExtReads (l : List (Arrival κ ν)) : ℕ := (l.map fun a => a.txn.extReads.length).sum

/-- **The write-read pairs.** Their number is at most the number of external reads. This is true
for each input. -/
theorem ncard_wr_le (l : List (Arrival κ ν)) :
    {e : TxnId × TxnId | (ofTrace l).toAbs.wr e.1 e.2}.ncard ≤ numExtReads l := by
  have hmap : (arrivalIds l).map (ofTrace l).txn = l.map Arrival.txn := map_txn_idsFrom ∅ l
  have hsum : numExtReads l =
      ((arrivalIds l).map fun t => ((ofTrace l).txn t).extReads.length).sum := by
    have h := congrArg (fun L => (L.map fun T : Txn κ ν => T.extReads.length).sum) hmap
    simpa [numExtReads, Function.comp_def] using h.symm
  refine (ncard_le_length (L := (arrivalIds l).flatMap fun t =>
    ((ofTrace l).toAbs.reads t).map fun x => (x.2, t)) ?_).trans ?_
  · rintro ⟨u, v⟩ h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (show u ∈ _ from h)
    exact List.mem_flatMap.mpr
      ⟨v, mem_arrivalIds.mpr (mem_of_mem_reads hx), List.mem_map.mpr ⟨x, hx, rfl⟩⟩
  · rw [hsum, List.length_flatMap]
    refine List.sum_le_sum fun t _ => ?_
    rw [List.length_map]
    exact List.length_filterMap_le _ _

/--
**The inferred pairs of a satisfied input.** Let the history satisfy a level `I ≤ cc`. Then
`2 * D ≤ N * (N - 1)`, where `D` is the number of inferred pairs and `N` is the number of
transactions. The saturation relation is acyclic. Thus it contains at most one direction of each
pair of different transactions.
-/
theorem two_mul_ncard_inferred_le (hI : I ≤ .cc) (hs : ofTrace l ⊨ I) :
    2 * {e : TxnId × TxnId | (ofTrace l).toAbs.inferred I.premise e.1 e.2}.ncard ≤
      (ofTrace l).numTxns * ((ofTrace l).numTxns - 1) := by
  have hac := (sat_iff_acyclic hI).mp hs
  let S : Set (TxnId × TxnId) := {e | (ofTrace l).toAbs.inferred I.premise e.1 e.2}
  have hfin : S.Finite := finite_pairs fun _ _ => mem_of_inferred
  have hdis : Disjoint S (Prod.swap '' S) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h ⟨⟨u, v⟩, h', rfl⟩
    exact hac.irrefl u (TransGen.head (Or.inr h') (TransGen.single (Or.inr h)))
  have hsub : S ∪ Prod.swap '' S ⊆ ((arrivalIds l).toFinset.offDiag : Set (TxnId × TxnId)) := by
    have key : ∀ u v, (u, v) ∈ S → u ∈ ofTrace l ∧ v ∈ ofTrace l ∧ u ≠ v := fun u v h =>
      ⟨(mem_of_inferred h).1, (mem_of_inferred h).2, fun e =>
        Acyclic.irrefl' hac u (Or.inr (by rw [Set.mem_ofPred_eq] at h; exact e ▸ h))⟩
    rintro e (h | ⟨⟨u, v⟩, h, rfl⟩)
    · obtain ⟨h₁, h₂, h₃⟩ := key _ _ h
      simp [mem_arrivalIds, h₁, h₂, h₃]
    · obtain ⟨h₁, h₂, h₃⟩ := key _ _ h
      simp [mem_arrivalIds, h₁, h₂, h₃.symm]
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_union_eq hdis hfin (hfin.image _),
    Set.ncard_image_of_injective _ Prod.swap_injective, Set.ncard_coe_finset,
    Finset.offDiag_card, List.toFinset_card_of_nodup (nodup_arrivalIds l), length_arrivalIds] at h
  rw [numTxns_ofTrace, Nat.mul_sub, Nat.mul_one]
  change 2 * S.ncard ≤ _
  omega

/--
**The total for a satisfied input.** Let `I ≤ cc`, let the input satisfy `prefixResolved`, and let
its history satisfy `I`. Then the total number of queries for the rule `fullRule I` is at most
`N + R + N * (N - 1)`. Here `N` is the number of transactions, and `R` is the number of external
reads. This is true for each implementation `M`.
-/
theorem totalQueries_le_of_sat (hI : I ≤ .cc) (M : ReachImpl TxnId)
    (hw : Admissible.prefixResolved l) (hs : ofTrace l ⊨ I) :
    totalQueries (fullRule I) M l ≤ (ofTrace l).numTxns + numExtReads l +
      (ofTrace l).numTxns * ((ofTrace l).numTxns - 1) := by
  have h₁ := totalQueries_checker hI M hw
  have h₂ := ncard_wr_le l
  have h₃ := two_mul_ncard_inferred_le hI hs
  omega

/-- **The total for a satisfied input** (`totalQueries_le_of_sat`), for `I ≤ cc` and a writer-first
input that satisfies `I`. -/
theorem totalQueries_le_of_sat_of_writerFirst (hI : I ≤ .cc) (M : ReachImpl TxnId)
    (hw : Admissible.writerFirst l) (hs : ofTrace l ⊨ I) :
    totalQueries (fullRule I) M l ≤ (ofTrace l).numTxns + numExtReads l +
      (ofTrace l).numTxns * ((ofTrace l).numTxns - 1) :=
  totalQueries_le_of_sat hI M hw.prefixResolved hs

/-! ### Read Committed with small transactions -/

/--
**The inferred pairs of RC.** Let each transaction have at most `r` external reads. Then the number
of inferred pairs is at most `N * (r * (r - 1) / 2)`. Each inferred edge of RC joins two writers
that one transaction reads from. This is true for each input, also if the history violates RC.
-/
theorem ncard_inferred_rc_le {r : ℕ} (hr : ∀ a ∈ l, a.txn.extReads.length ≤ r) :
    {e : TxnId × TxnId | (ofTrace l).toAbs.inferred Level.rc.premise e.1 e.2}.ncard ≤
      (ofTrace l).numTxns * (r * (r - 1) / 2) := by
  refine (ncard_le_length (L := (arrivalIds l).flatMap fun t =>
    orderedPairs (((ofTrace l).toAbs.reads t).map Prod.snd)) ?_).trans ?_
  · rintro ⟨u, v⟩ ⟨t, j, k, hj, -, -, i, hij, hi⟩
    refine List.mem_flatMap.mpr
      ⟨t, mem_arrivalIds.mpr (mem_of_mem_reads (List.mem_of_getElem? hj)), ?_⟩
    exact mem_orderedPairs hij (by simpa using hi) (by simp [hj])
  · rw [numTxns_ofTrace, ← length_arrivalIds, Nat.mul_comm]
    refine length_flatMap_le _ _ _ fun t ht => ?_
    obtain ⟨b, hb, -, hbt⟩ := exists_arrival_of_mem_ofTrace (mem_arrivalIds.mp ht)
    have hlen : ((ofTrace l).toAbs.reads t).length ≤ r :=
      (List.length_filterMap_le _ _).trans (hbt ▸ hr b hb)
    rw [length_orderedPairs, List.length_map]
    exact Nat.div_le_div_right (Nat.mul_le_mul hlen (Nat.sub_le_sub_right hlen 1))

/--
**The total for RC is linear for small transactions.** Let the input satisfy `prefixResolved`, and
let each transaction have at most `r` external reads. Then the total number of queries for the rule
`fullRule .rc` is at most `N * (r * r + 1)`, where `N` is the number of transactions. This is true
for each implementation `M`, also if the history violates RC.
-/
theorem totalQueries_rc_le {r : ℕ} (M : ReachImpl TxnId) (hw : Admissible.prefixResolved l)
    (hr : ∀ a ∈ l, a.txn.extReads.length ≤ r) :
    totalQueries (fullRule .rc) M l ≤ (ofTrace l).numTxns * (r * r + 1) := by
  have h₁ := totalQueries_checker (I := .rc) (by decide) M hw
  have h₂ := ncard_wr_le l
  have h₃ := ncard_inferred_rc_le hr
  have h₄ : numExtReads l ≤ (ofTrace l).numTxns * r := by
    rw [numTxns_ofTrace, numExtReads]
    simpa using
      List.sum_le_length_nsmul (l.map fun a => a.txn.extReads.length) r (by simpa using hr)
  have h₅ : 2 * (r * (r - 1) / 2) + r ≤ r * r := by
    have h := Nat.div_mul_le_self (r * (r - 1)) 2
    have h' : r * (r - 1) + r = r * r := by
      cases r with
      | zero => rfl
      | succ r => rw [Nat.add_sub_cancel]; ring
    omega
  calc totalQueries (fullRule .rc) M l
      ≤ (ofTrace l).numTxns + (ofTrace l).numTxns * r +
          2 * ((ofTrace l).numTxns * (r * (r - 1) / 2)) := by omega
    _ = (ofTrace l).numTxns * (2 * (r * (r - 1) / 2) + r + 1) := by ring
    _ ≤ (ofTrace l).numTxns * (r * r + 1) := Nat.mul_le_mul_left _ (by omega)

/-- **The total for RC is linear for small transactions** (`totalQueries_rc_le`), for a writer-first
input with at most `r` external reads in each transaction. -/
theorem totalQueries_rc_le_of_writerFirst {r : ℕ} (M : ReachImpl TxnId)
    (hw : Admissible.writerFirst l) (hr : ∀ a ∈ l, a.txn.extReads.length ≤ r) :
    totalQueries (fullRule .rc) M l ≤ (ofTrace l).numTxns * (r * r + 1) :=
  totalQueries_rc_le M hw.prefixResolved hr

/-- **The total for RC with one operation in each transaction.** Let the input satisfy
`prefixResolved`, and let each transaction have exactly one operation. Then the total for the rule
`fullRule .rc` is at most two queries for each transaction. -/
theorem totalQueries_rc_le_of_size_one (M : ReachImpl TxnId) (hw : Admissible.prefixResolved l)
    (h : ∀ a ∈ l, a.txn.size = 1) :
    totalQueries (fullRule .rc) M l ≤ 2 * (ofTrace l).numTxns := by
  have h₁ := totalQueries_rc_le (r := 1) M hw fun a ha =>
    (length_extReads_le_size a.txn).trans (h a ha).le
  omega

end IsolationMonitoring.Incremental
