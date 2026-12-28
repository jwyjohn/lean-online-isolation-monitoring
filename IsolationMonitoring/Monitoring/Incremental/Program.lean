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

General lemmas:

* `Incremental.run_bind`, `Incremental.numQueries_bind`: the run and the number of queries of a
  sequence of two programs.
* `Incremental.acyclic_sup_of_no_out`: edges into a node `t` keep a relation acyclic, if no edge
  leaves `t`.
* `Incremental.acyclic_congr`: two relations with the same transitive closure are acyclic
  together.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open Cslib Cslib.Algorithms.Lean Relation

/-! ### General lemmas -/

section General

variable {α β γ : Type} {δ : Type*} {r₁ r₂ : δ → δ → Prop} {t : δ}

/--
Let each edge of `r₂` go into `t`. Let no edge of `r₁` and no edge of `r₂` leave `t`. Then the
relation `r₁ ⊔ r₂` is acyclic if `r₁` is acyclic.
-/
theorem acyclic_sup_of_no_out (h₁ : Acyclic r₁) (hin : ∀ a b, r₂ a b → b = t)
    (hout₁ : ∀ b, ¬ r₁ t b) (hout₂ : ∀ b, ¬ r₂ t b) : Acyclic (r₁ ⊔ r₂) := by
  have hout : ∀ b, ¬ (r₁ ⊔ r₂) t b := fun b h => h.elim (hout₁ b) (hout₂ b)
  have key : ∀ a b, TransGen (r₁ ⊔ r₂) a b → b ≠ t → TransGen r₁ a b := by
    intro a b h
    induction h with
    | single hab => exact fun hb => TransGen.single (hab.resolve_right fun h => hb (hin _ _ h))
    | tail _ hcb ih =>
      intro hb
      exact (ih fun hc => hout _ (hc ▸ hcb)).tail (hcb.resolve_right fun h => hb (hin _ _ h))
  refine acyclic_iff.mpr fun a ha => ?_
  by_cases hat : a = t
  · obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp ha
    exact hout c (hat ▸ hc)
  · exact h₁.irrefl a (key a a ha hat)

/-- Two relations with the same transitive closure are acyclic together. -/
theorem acyclic_congr (h : TransGen r₁ = TransGen r₂) : Acyclic r₁ ↔ Acyclic r₂ := by
  rw [acyclic_iff, acyclic_iff, h]

/-- The relation of a list with one more edge. -/
theorem toRel_cons {e : α × α} {E : List (α × α)} :
    FinRel.toRel (e :: E) = Rel.edge e.1 e.2 ⊔ FinRel.toRel E := by
  funext a b
  obtain ⟨u, v⟩ := e
  simp [FinRel.toRel]

/-- The relation of the empty list. -/
theorem toRel_nil : FinRel.toRel ([] : List (α × α)) = ⊥ := by
  funext a b
  simp [FinRel.toRel]

/-- The run of a sequence: run the first program, then run the second program on its result. -/
theorem run_bind (M : ReachImpl α) (p : ReachProg α β) (f : β → ReachProg α γ) (s : M.State) :
    M.run (p >>= f) s = M.run p s >>= fun x => M.run (f x.1) x.2 := by
  induction p generalizing s with
  | pure b => simp [ReachImpl.run]
  | liftBind op k ih =>
    cases op with
    | addEdge u v =>
      change (M.addEdge s u v >>= fun s' => M.run (k PUnit.unit >>= f) s') = _
      simp only [ih, ReachImpl.run, bind_assoc]
    | reachable u v =>
      change (M.reachable s u v >>= fun b => M.run (k b >>= f) s) = _
      simp only [ih, ReachImpl.run, bind_assoc]

/-- The number of queries of a sequence is the sum of the numbers of the two parts. -/
theorem numQueries_bind (M : ReachImpl α) (p : ReachProg α β) (f : β → ReachProg α γ)
    (s : M.State) :
    M.numQueries (p >>= f) s =
      M.numQueries p s + M.numQueries (f (M.run p s).ret.1) (M.run p s).ret.2 := by
  induction p generalizing s with
  | pure b => simp [ReachImpl.numQueries, ReachImpl.run]
  | liftBind op k ih =>
    cases op with
    | addEdge u v =>
      change 1 + M.numQueries (k PUnit.unit >>= f) (M.addEdge s u v).ret = _
      simp only [ih, ReachImpl.numQueries, ReachImpl.run, TimeM.ret_bind, Nat.add_assoc]
    | reachable u v =>
      change 1 + M.numQueries (k (M.reachable s u v).ret >>= f) s = _
      simp only [ih, ReachImpl.numQueries, ReachImpl.run, TimeM.ret_bind, Nat.add_assoc]

end General

/-! ### The two programs -/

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
  | nil => rw [run_addEdges_nil, toRel_nil, sup_bot_eq]
  | cons e E ih => rw [run_addEdges_cons, ih, hM.rel_addEdge, toRel_cons, sup_assoc]

/-- The second program adds the relation of the list. -/
theorem rel_addChecked (hM : M.Correct) (ok : Bool) (E : List (α × α)) (s : M.State) :
    M.rel (M.run (addChecked ok E) s).ret.2 = M.rel s ⊔ FinRel.toRel E := by
  induction E generalizing s ok with
  | nil => rw [run_addChecked_nil, toRel_nil, sup_bot_eq]
  | cons e E ih => rw [run_addChecked_cons, ih, hM.rel_addEdge, toRel_cons, sup_assoc]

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
    rw [run_addChecked_nil, toRel_nil, sup_bot_eq]
    exact ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
  | cons e E ih =>
    rw [run_addChecked_cons, toRel_cons, ← sup_assoc, ← hM.rel_addEdge]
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
