module

public import IsolationMonitoring.Machine.Query

/-!
# Query programs that add a list of edges

This file gives the two programs that the incremental checker uses. The first program adds a
list of edges and makes no `reachable` query. The second program makes one `reachable` query
before it adds each edge. By `acyclic_sup_edge_iff`, the answers show if an edge closes a cycle.

## Main definitions

* `Incremental.addEdges E`: add each edge of `E`.
* `Incremental.addChecked ok E`: for each edge `(u, v)` of `E`, ask if `v` reaches `u`, then add
  the edge. The result is `false` if `ok` is `false` or one answer is positive.

## Main statements

The statements about the relation and about acyclicity need a correct implementation
(`M.Correct`). The numbers of queries do not need this condition.

* `Incremental.rel_addEdges`, `Incremental.rel_addChecked`: the two programs add the relation of
  the list `E`.
* `Incremental.addChecked_iff`: from an acyclic relation, the result of `addChecked ok E` is
  `true` if and only if `ok` is `true` and the new relation is acyclic.
* `Incremental.addChecked_iff_acyclic`: for a correct implementation, the second program decides if
  a relation `r` is acyclic. The theorem has two more hypotheses about the start value. One of them
  contains the equality of the transitive closures.
* `Incremental.numQueries_addEdges`, `Incremental.numQueries_addChecked`: the number of queries
  is `E.length` for the first program and `2 * E.length` for the second program. Each `addEdge`
  and each `reachable` is one query.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open Cslib Relation

variable {α : Type} {M : ReachImpl α}

/-- Add each edge of a list. This program makes no `reachable` query. -/
def addEdges : List (α × α) → ReachProg α PUnit
  | [] => pure PUnit.unit
  | e :: E => ReachProg.addEdge e.1 e.2 >>= fun _ => addEdges E

/--
For each edge `(u, v)` of a list: ask if `v` reaches `u`, then add the edge. The result is
`false` if `ok` is `false` or one answer is positive. The program adds all edges in each case.
-/
def addChecked (ok : Bool) : List (α × α) → ReachProg α Bool
  | [] => pure ok
  | e :: E => ReachProg.reachable e.2 e.1 >>= fun b => ReachProg.addEdge e.1 e.2 >>= fun _ =>
      addChecked (ok && !b) E

variable {ok : Bool} {e : α × α} {E : List (α × α)} {s : M.State}

theorem run_addEdges_nil : (M.run (addEdges []) s).ret = (PUnit.unit, s) := rfl

theorem run_addEdges_cons : (M.run (addEdges (e :: E)) s).ret =
    (M.run (addEdges E) (M.addEdge s e.1 e.2).ret).ret := rfl

theorem run_addChecked_nil : (M.run (addChecked ok []) s).ret = (ok, s) := rfl

theorem run_addChecked_cons : (M.run (addChecked ok (e :: E)) s).ret =
    (M.run (addChecked (ok && !(M.reachable s e.2 e.1).ret) E)
      (M.addEdge s e.1 e.2).ret).ret := rfl

/-- The first program adds the relation of the list. -/
theorem rel_addEdges (hM : M.Correct) (E : List (α × α)) (s : M.State) :
    M.rel (M.run (addEdges E) s).ret.2 = M.rel s ⊔ FinRel.toRel E := by
  induction E generalizing s with
  | nil => rw [run_addEdges_nil, FinRel.toRel_nil, sup_bot_eq]
  | cons e E ih => rw [run_addEdges_cons, ih, hM.rel_addEdge, FinRel.toRel_cons, sup_assoc]

/-- The second program adds the relation of the list. -/
theorem rel_addChecked (hM : M.Correct) (ok : Bool) (E : List (α × α)) (s : M.State) :
    M.rel (M.run (addChecked ok E) s).ret.2 = M.rel s ⊔ FinRel.toRel E := by
  induction E generalizing s ok with
  | nil => rw [run_addChecked_nil, FinRel.toRel_nil, sup_bot_eq]
  | cons e E ih => rw [run_addChecked_cons, ih, hM.rel_addEdge, FinRel.toRel_cons, sup_assoc]

/-- If the start value is `false`, the result of the second program is `false`. -/
theorem addChecked_false (E : List (α × α)) (s : M.State) :
    (M.run (addChecked false E) s).ret.1 = false := by
  induction E generalizing s with
  | nil => rfl
  | cons e E ih => rw [run_addChecked_cons, Bool.false_and, ih]

/--
Let the start relation be acyclic. Then the result of the second program is `true` if and only if
the start value is `true` and the new relation is acyclic.
-/
theorem addChecked_iff (hM : M.Correct) (ok : Bool) (E : List (α × α)) (s : M.State)
    (hs : Acyclic (M.rel s)) :
    (M.run (addChecked ok E) s).ret.1 = true ↔
      ok = true ∧ Acyclic (M.rel s ⊔ FinRel.toRel E) := by
  induction E generalizing s ok with
  | nil =>
    rw [run_addChecked_nil, FinRel.toRel_nil, sup_bot_eq]
    exact ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
  | cons e E ih =>
    rw [run_addChecked_cons, FinRel.toRel_cons, ← sup_assoc, ← hM.rel_addEdge]
    cases hb : (M.reachable s e.2 e.1).ret with
    | true =>
      have hcyc : ¬ Acyclic (M.rel (M.addEdge s e.1 e.2).ret) := by
        rw [hM.rel_addEdge]
        exact not_acyclic_sup_edge ((hM.reachable_iff s e.2 e.1).mp hb)
      rw [Bool.not_true, Bool.and_false, addChecked_false]
      exact ⟨fun h => Bool.noConfusion h, fun h => absurd (Acyclic.mono le_sup_left h.2) hcyc⟩
    | false =>
      have hac : Acyclic (M.rel (M.addEdge s e.1 e.2).ret) := by
        rw [hM.rel_addEdge]
        refine Acyclic.sup_edge hs fun h => ?_
        rw [(hM.reachable_iff s e.2 e.1).mpr h] at hb
        exact Bool.noConfusion hb
      rw [Bool.not_false, Bool.and_true]
      exact ih ok _ hac

/--
For a correct implementation, the second program decides if a relation `r` is acyclic, under two
hypotheses:

* if `r` is acyclic, the start value is `true`;
* if the start value is `true`, the start relation is acyclic, and with the new edges it has the
  transitive closure of `r`.
-/
theorem addChecked_iff_acyclic (hM : M.Correct) (ok : Bool) (E : List (α × α)) (s : M.State)
    (r : α → α → Prop) (hn : Acyclic r → ok = true)
    (hc : ok = true →
      Acyclic (M.rel s) ∧ TransGen (M.rel s ⊔ FinRel.toRel E) = TransGen r) :
    (M.run (addChecked ok E) s).ret.1 = true ↔ Acyclic r := by
  by_cases h : ok = true
  · obtain ⟨hs, he⟩ := hc h
    rw [addChecked_iff hM ok E s hs, acyclic_congr he, and_iff_right h]
  · rw [Bool.eq_false_iff.mpr h, addChecked_false]
    exact iff_of_false (by decide) (mt hn h)

/-- The first program makes one query for each edge. -/
theorem numQueries_addEdges (E : List (α × α)) (s : M.State) :
    M.numQueries (addEdges E) s = E.length := by
  induction E generalizing s with
  | nil => rfl
  | cons e E ih =>
    change 1 + M.numQueries (addEdges E) (M.addEdge s e.1 e.2).ret = _
    rw [ih, List.length_cons, Nat.add_comm]

/-- The second program makes two queries for each edge. -/
theorem numQueries_addChecked (ok : Bool) (E : List (α × α)) (s : M.State) :
    M.numQueries (addChecked ok E) s = 2 * E.length := by
  induction E generalizing s ok with
  | nil => rfl
  | cons e E ih =>
    change 1 + (1 + M.numQueries (addChecked (ok && !(M.reachable s e.2 e.1).ret) E)
      (M.addEdge s e.1 e.2).ret) = _
    rw [ih, List.length_cons]
    omega

end IsolationMonitoring.Incremental
