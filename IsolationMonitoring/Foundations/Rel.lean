module

public import Cslib.Foundations.Relation.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice
public import Mathlib.Order.PropInstances

/-!
# Relations and acyclicity

This file contains the lemmas about binary relations that the framework uses.
A relation on `α` has the type `α → α → Prop`. The union of two relations `r` and `s` is `r ⊔ s`.

## Main definitions

* `Rel.edge u v`: the relation that contains only the pair `(u, v)`.

## Main statements

* `acyclic_iff`: a relation is acyclic if and only if no element reaches itself in one or more
  steps.
* `Acyclic.mono`: a relation that is contained in an acyclic relation is acyclic.
* `transGen_sup_edge`: a path in `r ⊔ Rel.edge u v` is a path in `r`, or it goes to `u` and
  continues from `v`.
* `acyclic_sup_edge_iff`: the relation `r ⊔ Rel.edge u v` is acyclic if and only if `r` is
  acyclic and `v` does not reach `u` in `r`. Incremental cycle detection uses this statement:
  a checker must only make one reachability query before it adds an edge.
* `acyclic_sup_edge_of_transGen`: an edge that the transitive closure already contains does not
  change acyclicity.
* `acyclic_sup_of_no_out`: edges into a node `t` keep a relation acyclic, if no edge leaves `t`.
* `acyclic_congr`: two relations with the same transitive closure are acyclic together.

The definition of `Relation.Acyclic` comes from CSLib.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {α : Type*} {r s : α → α → Prop} {a b u v : α}

/-- The relation that contains only the pair `(u, v)`. -/
def Rel.edge (u v : α) : α → α → Prop := fun a b => a = u ∧ b = v

@[simp]
theorem Rel.edge_apply : Rel.edge u v a b ↔ a = u ∧ b = v := Iff.rfl

theorem Rel.edge_self : Rel.edge u v u v := ⟨rfl, rfl⟩

@[simp]
theorem rel_sup_apply : (r ⊔ s) a b ↔ r a b ∨ s a b := Iff.rfl

/-- A relation is acyclic if and only if no element reaches itself in one or more steps. -/
theorem acyclic_iff : Acyclic r ↔ ∀ a, ¬ TransGen r a a :=
  ⟨fun h => h.irrefl, fun h => ⟨h⟩⟩

/-- A relation that is contained in an acyclic relation is acyclic. -/
theorem Acyclic.mono (h : r ≤ s) (hs : Acyclic s) : Acyclic r :=
  acyclic_le h hs

/-- In an acyclic relation, no element is related to itself. -/
theorem Acyclic.irrefl' (h : Acyclic r) (a : α) : ¬ r a a :=
  fun haa => h.irrefl a (TransGen.single haa)

/-- In an acyclic relation, two elements that reach each other are equal. -/
theorem Acyclic.antisymm (h : Acyclic r) (hab : ReflTransGen r a b) (hba : ReflTransGen r b a) :
    a = b := by
  rcases reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab'
  · rfl
  · exact absurd (hab'.trans_left hba) (h.irrefl a)

/-- The transitive closure of an acyclic relation is acyclic. -/
theorem Acyclic.transGen (h : Acyclic r) : Acyclic (TransGen r) := by
  refine acyclic_iff.mpr fun a ha => h.irrefl a ?_
  exact TransGen.closed le_rfl _ _ ha

/--
A path in `r ⊔ Rel.edge u v` from `a` to `b` is a path in `r`,
or it has a part in `r` from `a` to `u` and a part in `r` from `v` to `b`.
-/
theorem transGen_sup_edge (h : TransGen (r ⊔ Rel.edge u v) a b) :
    TransGen r a b ∨ (ReflTransGen r a u ∧ ReflTransGen r v b) := by
  induction h with
  | single hab =>
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact Or.inl (TransGen.single hab)
    · exact Or.inr ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hcb ih =>
    rcases hcb with hcb | ⟨rfl, rfl⟩
    · rcases ih with ih | ⟨h₁, h₂⟩
      · exact Or.inl (ih.tail hcb)
      · exact Or.inr ⟨h₁, h₂.tail hcb⟩
    · rcases ih with ih | ⟨h₁, _⟩
      · exact Or.inr ⟨ih.to_reflTransGen, ReflTransGen.refl⟩
      · exact Or.inr ⟨h₁, ReflTransGen.refl⟩

/--
**Incremental cycle detection.** The relation `r ⊔ Rel.edge u v` is acyclic if and only if
`r` is acyclic and `v` does not reach `u` in `r`.
-/
theorem acyclic_sup_edge_iff :
    Acyclic (r ⊔ Rel.edge u v) ↔ Acyclic r ∧ ¬ ReflTransGen r v u := by
  constructor
  · intro h
    refine ⟨Acyclic.mono le_sup_left h, fun hvu => h.irrefl u ?_⟩
    exact TransGen.head' (Or.inr Rel.edge_self) (ReflTransGen.mono le_sup_left _ _ hvu)
  · rintro ⟨hr, hvu⟩
    refine acyclic_iff.mpr fun a ha => ?_
    rcases transGen_sup_edge ha with ha | ⟨h₁, h₂⟩
    · exact hr.irrefl a ha
    · exact hvu (h₂.trans h₁)

/-- If `r` is acyclic and `v` does not reach `u`, then the edge `(u, v)` can be added. -/
theorem Acyclic.sup_edge (hr : Acyclic r) (hvu : ¬ ReflTransGen r v u) :
    Acyclic (r ⊔ Rel.edge u v) :=
  acyclic_sup_edge_iff.mpr ⟨hr, hvu⟩

/-- If `v` reaches `u` in `r`, then the edge `(u, v)` closes a cycle. -/
theorem not_acyclic_sup_edge (hvu : ReflTransGen r v u) : ¬ Acyclic (r ⊔ Rel.edge u v) :=
  fun h => (acyclic_sup_edge_iff.mp h).2 hvu

/-- An edge that the transitive closure already contains does not change acyclicity. -/
theorem acyclic_sup_edge_of_transGen (huv : TransGen r u v) :
    Acyclic (r ⊔ Rel.edge u v) ↔ Acyclic r := by
  refine ⟨fun h => Acyclic.mono le_sup_left h, fun hr => Acyclic.sup_edge hr fun hvu => ?_⟩
  exact hr.irrefl u (huv.trans_left hvu)

section Union

variable {r₁ r₂ : α → α → Prop} {t : α}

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

end Union

end IsolationMonitoring
