module

public import IsolationMonitoring.Foundations.FinRel
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.ProdSigma

/-!
# The transitive closure on a set of nodes

A checker can keep the transitive closure of a graph on a set `S` of nodes only. This file shows
that this data is sufficient when each new edge joins two members of `S`.

The relation `Relation.restrict r S` of CSLib contains the pairs of `r` with the two members in the
set `S`.

## Main definitions

* `FinRel.addEdge R u v`: the closed edge list `R` after the new edge `(u, v)`.
* `FinRel.addEdges c E`: the closed edge list and the cycle flag after the new edges `E`.

## Main statements

In each statement, each new edge joins two members of `S`. For the first two statements, the new
edges are the edges of `e`.

* `restrict_transGen_sup`: on `S`, the relations `r ⊔ e` and
  `Relation.restrict (TransGen r) S ⊔ e` have the same transitive closure.
* `acyclic_sup_iff_restrict`: the relation `r ⊔ e` is acyclic if and only if `r` and
  `Relation.restrict (TransGen r) S ⊔ e` are acyclic.
* `FinRel.addEdges_spec`: let the old list be the closure on `S`, and let the old flag be correct.
  Then `FinRel.addEdges` calculates the new closure on `S` and the new flag.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {α : Type*} {r e : α → α → Prop} {S : Set α} {a b u v : α}

/-- If `Relation.restrict (TransGen r) S ⊔ e` has a path from `a` to `b`, then `r ⊔ e` has a path
from `a` to `b`. -/
theorem transGen_of_restrict_sup (h : TransGen (Relation.restrict (TransGen r) S ⊔ e) a b) :
    TransGen (r ⊔ e) a b := by
  refine TransGen.closed (fun a b hab => ?_) _ _ h
  rcases hab with ⟨-, -, hab⟩ | hab
  · exact TransGen.mono le_sup_left _ _ hab
  · exact TransGen.single (Or.inr hab)

/--
Let each edge of `e` join two members of `S`. Then a path of `r ⊔ e` from `a` to `b` has two cases.
In the first case, `r` has a path from `a` to `b`. In the second case, the path has three parts. The
first part is in `r` and ends in a member `c` of `S`. The middle part is in
`Relation.restrict (TransGen r) S ⊔ e` and ends in a member `c'` of `S`. The last part is in `r`.
The first part and the last part can be empty.
-/
theorem transGen_sup_cases (he : ∀ a b, e a b → a ∈ S ∧ b ∈ S) (h : TransGen (r ⊔ e) a b) :
    TransGen r a b ∨ ∃ c c', c ∈ S ∧ c' ∈ S ∧ ReflTransGen r a c ∧
      TransGen (Relation.restrict (TransGen r) S ⊔ e) c c' ∧ ReflTransGen r c' b := by
  induction h with
  | single hab =>
    rcases hab with hab | hab
    · exact Or.inl (TransGen.single hab)
    · exact Or.inr ⟨_, _, (he _ _ hab).1, (he _ _ hab).2, ReflTransGen.refl,
        TransGen.single (Or.inr hab), ReflTransGen.refl⟩
  | tail _ hcb ih =>
    rcases hcb with hcb | hcb
    · rcases ih with ih | ⟨c, c', hc, hc', h₁, h₂, h₃⟩
      · exact Or.inl (ih.tail hcb)
      · exact Or.inr ⟨c, c', hc, hc', h₁, h₂, h₃.tail hcb⟩
    · obtain ⟨hS, hS'⟩ := he _ _ hcb
      rcases ih with ih | ⟨c, c', hc, hc', h₁, h₂, h₃⟩
      · exact Or.inr ⟨_, _, hS, hS', ih.to_reflTransGen, TransGen.single (Or.inr hcb),
          ReflTransGen.refl⟩
      · refine Or.inr ⟨c, _, hc, hS', h₁, ?_, ReflTransGen.refl⟩
        rcases reflTransGen_iff_eq_or_transGen.mp h₃ with heq | h₃
        · subst heq
          exact h₂.tail (Or.inr hcb)
        · exact (h₂.tail (Or.inl ⟨hc', hS, h₃⟩)).tail (Or.inr hcb)

/--
**Restricted closure.** Let each edge of `e` join two members of `S`, and let `a` and `b` be members
of `S`. Then `r ⊔ e` has a path from `a` to `b` if and only if
`Relation.restrict (TransGen r) S ⊔ e` has a path from `a` to `b`.
-/
theorem transGen_sup_iff_restrict (he : ∀ a b, e a b → a ∈ S ∧ b ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    TransGen (r ⊔ e) a b ↔ TransGen (Relation.restrict (TransGen r) S ⊔ e) a b := by
  refine ⟨fun h => ?_, transGen_of_restrict_sup⟩
  rcases transGen_sup_cases he h with h | ⟨c, c', hc, hc', h₁, h₂, h₃⟩
  · exact TransGen.single (Or.inl ⟨ha, hb, h⟩)
  · have h₄ : TransGen (Relation.restrict (TransGen r) S ⊔ e) a c' := by
      rcases reflTransGen_iff_eq_or_transGen.mp h₁ with heq | h₁
      · exact heq ▸ h₂
      · exact TransGen.head (Or.inl ⟨ha, hc, h₁⟩) h₂
    rcases reflTransGen_iff_eq_or_transGen.mp h₃ with heq | h₃
    · exact heq ▸ h₄
    · exact h₄.tail (Or.inl ⟨hc', hb, h₃⟩)

/-- Let each edge of `e` join two members of `S`. This is the statement of
`transGen_sup_iff_restrict` as an equation between relations. -/
theorem restrict_transGen_sup (he : ∀ a b, e a b → a ∈ S ∧ b ∈ S) :
    Relation.restrict (TransGen (r ⊔ e)) S =
      Relation.restrict (TransGen (Relation.restrict (TransGen r) S ⊔ e)) S := by
  funext a b
  exact propext ⟨fun ⟨ha, hb, h⟩ => ⟨ha, hb, (transGen_sup_iff_restrict he ha hb).mp h⟩,
    fun ⟨ha, hb, h⟩ => ⟨ha, hb, (transGen_sup_iff_restrict he ha hb).mpr h⟩⟩

/--
**Restricted acyclicity.** Let each edge of `e` join two members of `S`. Then the relation `r ⊔ e`
is acyclic if and only if `r` and `Relation.restrict (TransGen r) S ⊔ e` are acyclic.
-/
theorem acyclic_sup_iff_restrict (he : ∀ a b, e a b → a ∈ S ∧ b ∈ S) :
    Acyclic (r ⊔ e) ↔ Acyclic r ∧ Acyclic (Relation.restrict (TransGen r) S ⊔ e) := by
  constructor
  · intro h
    exact ⟨Acyclic.mono le_sup_left h,
      acyclic_iff.mpr fun a ha => h.irrefl a (transGen_of_restrict_sup ha)⟩
  · rintro ⟨h₁, h₂⟩
    refine acyclic_iff.mpr fun a ha => ?_
    rcases transGen_sup_cases he ha with ha | ⟨c, c', hc, hc', h₃, h₄, h₅⟩
    · exact h₁.irrefl a ha
    · refine h₂.irrefl c ?_
      rcases reflTransGen_iff_eq_or_transGen.mp (h₅.trans h₃) with heq | h
      · exact heq ▸ h₄
      · exact h₄.tail (Or.inl ⟨hc', hc, h⟩)

/-! ### Closed edge lists -/

namespace FinRel

variable [DecidableEq α]

/--
The closed edge list `R` after the new edge `(u, v)`. Each node that is `u` or reaches `u` gets an
edge to each node that is `v` or that `v` reaches.
-/
def addEdge (R : FinRel α) (u v : α) : FinRel α :=
  R ++ ((u :: (R.filter fun p => p.2 = u).map Prod.fst).dedup ×ˢ
    (v :: (R.filter fun p => p.1 = v).map Prod.snd).dedup).filter fun p => p ∉ R

/--
The closed edge list and the cycle flag after the new edges `E`. The flag becomes `true` if a new
edge `(u, v)` has `u = v`, or if the list contains `(v, u)` before the edge.
-/
def addEdges : FinRel α × Bool → List (α × α) → FinRel α × Bool
  | c, [] => c
  | c, p :: E => addEdges (c.1.addEdge p.1 p.2, c.2 || decide (p.1 = p.2 ∨ (p.2, p.1) ∈ c.1)) E

theorem mem_addEdge {R : FinRel α} : (a, b) ∈ R.addEdge u v ↔
    (a, b) ∈ R ∨ (a = u ∨ (a, u) ∈ R) ∧ (b = v ∨ (v, b) ∈ R) := by
  simp only [addEdge, List.mem_append, List.mem_filter, List.mem_product, List.mem_dedup,
    List.mem_cons, List.mem_map, decide_eq_true_eq, Prod.exists, exists_and_right, exists_eq_right]
  by_cases h : (a, b) ∈ R <;> simp [h]

omit [DecidableEq α] in
/-- Let the list `R` be the restriction of `r` to `S`. Then `R` contains `(a, b)` if and only if `a`
and `b` are in `S` and `r a b` holds. -/
theorem mem_iff_of_toRel_eq_restrict {R : FinRel α} (hR : R.toRel = Relation.restrict r S) :
    (a, b) ∈ R ↔ a ∈ S ∧ b ∈ S ∧ r a b :=
  iff_of_eq (congrFun (congrFun hR a) b)

/-- Let `R` be the closure of `r` on `S`, and let `u` and `v` be members of `S`. Then
`R.addEdge u v` is the closure on `S` of `r` with the new edge `(u, v)`. -/
theorem toRel_addEdge {R : FinRel α} (hR : R.toRel = Relation.restrict (TransGen r) S)
    (hu : u ∈ S) (hv : v ∈ S) :
    (R.addEdge u v).toRel = Relation.restrict (TransGen (r ⊔ Rel.edge u v)) S := by
  funext a b
  refine propext (mem_addEdge.trans ?_)
  simp only [mem_iff_of_toRel_eq_restrict hR]
  constructor
  · rintro (⟨ha, hb, h⟩ | ⟨h₁, h₂⟩)
    · exact ⟨ha, hb, TransGen.mono le_sup_left _ _ h⟩
    · have ha : a ∈ S ∧ ReflTransGen (r ⊔ Rel.edge u v) a u := by
        rcases h₁ with rfl | ⟨ha, -, h⟩
        · exact ⟨hu, ReflTransGen.refl⟩
        · exact ⟨ha, (TransGen.mono le_sup_left _ _ h).to_reflTransGen⟩
      have hb : b ∈ S ∧ ReflTransGen (r ⊔ Rel.edge u v) v b := by
        rcases h₂ with rfl | ⟨-, hb, h⟩
        · exact ⟨hv, ReflTransGen.refl⟩
        · exact ⟨hb, (TransGen.mono le_sup_left _ _ h).to_reflTransGen⟩
      exact ⟨ha.1, hb.1, (TransGen.tail' ha.2 (Or.inr Rel.edge_self)).trans_left hb.2⟩
  · rintro ⟨ha, hb, h⟩
    rcases transGen_sup_edge h with h | ⟨h₁, h₂⟩
    · exact Or.inl ⟨ha, hb, h⟩
    · refine Or.inr ⟨?_, ?_⟩
      · exact (reflTransGen_iff_eq_or_transGen.mp h₁).imp (fun h => h.symm) fun h => ⟨ha, hu, h⟩
      · exact (reflTransGen_iff_eq_or_transGen.mp h₂).imp id fun h => ⟨hv, hb, h⟩

omit [DecidableEq α] in
/-- Let `R` be the closure of `r` on `S`, and let `u` and `v` be members of `S`. The relation `r`
with the edge `(u, v)` is acyclic if and only if three conditions hold. The relation `r` is acyclic,
`u` and `v` are different, and `R` does not contain `(v, u)`. -/
theorem acyclic_sup_edge_iff_mem {R : FinRel α} (hR : R.toRel = Relation.restrict (TransGen r) S)
    (hu : u ∈ S) (hv : v ∈ S) :
    Acyclic (r ⊔ Rel.edge u v) ↔ Acyclic r ∧ ¬ (u = v ∨ (v, u) ∈ R) := by
  rw [acyclic_sup_edge_iff, mem_iff_of_toRel_eq_restrict hR, reflTransGen_iff_eq_or_transGen]
  simp [hu, hv]

/--
**`addEdges` is correct.** Let `R` be the closure of `r` on `S`. Let the flag `c` be `false` if and
only if `r` is acyclic. Let each edge of `E` join two members of `S`. Then the new list is the
closure on `S` of `r` with the edges `E`. The new flag is `false` if and only if this relation is
acyclic.
-/
theorem addEdges_spec {R : FinRel α} {c : Bool} {E : List (α × α)}
    (hR : R.toRel = Relation.restrict (TransGen r) S) (hc : c = false ↔ Acyclic r)
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S) :
    (addEdges (R, c) E).1.toRel = Relation.restrict (TransGen (r ⊔ toRel E)) S ∧
      ((addEdges (R, c) E).2 = false ↔ Acyclic (r ⊔ toRel E)) := by
  induction E generalizing R c r with
  | nil =>
    have h : r ⊔ toRel ([] : FinRel α) = r := by
      funext a b
      simp [toRel]
    rw [h]
    exact ⟨hR, hc⟩
  | cons p E ih =>
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv⟩ := hE (u, v) List.mem_cons_self
    have h : r ⊔ toRel ((u, v) :: E) = (r ⊔ Rel.edge u v) ⊔ toRel E := by
      funext a b
      simp [toRel, or_assoc]
    rw [h]
    refine ih (toRel_addEdge hR hu hv) ?_ fun p hp => hE p (List.mem_cons_of_mem _ hp)
    rw [acyclic_sup_edge_iff_mem hR hu hv, ← hc]
    simp

end FinRel

end IsolationMonitoring
