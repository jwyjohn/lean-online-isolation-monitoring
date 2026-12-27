module

public import IsolationMonitoring.Foundations.Rel
public import Mathlib.Order.Extension.Linear

/-!
# Linear extension of an acyclic relation

A commit order is a strict total order. This file connects acyclic relations and strict total
orders.

## Main statements

* `acyclic_of_le_strictOrder`: a relation that is contained in a strict order is acyclic.
* `Acyclic.exists_strictTotalOrder`: an acyclic relation is contained in a strict total order.
  The proof uses the Szpilrajn extension theorem of Mathlib (`extend_partialOrder`).
* `acyclic_iff_exists_strictTotalOrder`: the two directions together.

The carrier type can be infinite.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {α : Type*} {r s : α → α → Prop}

/-- A relation that is contained in a strict order is acyclic. -/
theorem acyclic_of_le_strictOrder [IsStrictOrder α s] (h : r ≤ s) : Acyclic r := by
  refine acyclic_iff.mpr fun a ha => ?_
  have hs : TransGen s a a := TransGen.mono h _ _ ha
  rw [transGen_eq_self] at hs
  exact Std.Irrefl.irrefl a hs

/-- **Linear extension.** An acyclic relation is contained in a strict total order. -/
theorem Acyclic.exists_strictTotalOrder (h : Acyclic r) :
    ∃ s : α → α → Prop, IsStrictTotalOrder α s ∧ r ≤ s := by
  have : IsPartialOrder α (ReflTransGen r) :=
    { refl := fun _ => ReflTransGen.refl
      trans := fun _ _ _ => ReflTransGen.trans
      antisymm := fun _ _ hab hba => Acyclic.antisymm h hab hba }
  obtain ⟨s, hs, hle⟩ := extend_partialOrder (ReflTransGen r)
  refine ⟨fun a b => s a b ∧ a ≠ b, ?_, ?_⟩
  · exact
      { trichotomous := fun a b hab hba => by
          by_contra hne
          rcases Std.Total.total (r := s) a b with h1 | h1
          · exact hab ⟨h1, hne⟩
          · exact hba ⟨h1, Ne.symm hne⟩
        irrefl := fun a ha => ha.2 rfl
        trans := fun a b c hab hbc => by
          refine ⟨IsTrans.trans a b c hab.1 hbc.1, fun hac => ?_⟩
          subst hac
          exact hab.2 (Std.Antisymm.antisymm (r := s) _ _ hab.1 hbc.1) }
  · intro a b hab
    refine ⟨hle _ _ (ReflTransGen.single hab), fun heq => ?_⟩
    subst heq
    exact Acyclic.irrefl' h a hab

/-- A relation is acyclic if and only if a strict total order contains it. -/
theorem acyclic_iff_exists_strictTotalOrder :
    Acyclic r ↔ ∃ s : α → α → Prop, IsStrictTotalOrder α s ∧ r ≤ s := by
  refine ⟨Acyclic.exists_strictTotalOrder, ?_⟩
  rintro ⟨s, hs, hle⟩
  exact acyclic_of_le_strictOrder hle

end IsolationMonitoring
