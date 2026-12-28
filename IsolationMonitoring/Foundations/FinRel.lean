module

public import IsolationMonitoring.Foundations.Rel
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.List.Basic

/-!
# Finite relations with executable tests

A finite relation is a list of edges. This file gives an executable reachability test and an
executable acyclicity test, and proves that the two tests are correct.

The tests use structural recursion on a fuel value. Thus the Lean kernel can evaluate them, and
the tactic `decide` can prove statements about small examples.

## Main definitions

* `FinRel α`: a list of edges.
* `FinRel.toRel E`: the relation of the edge list `E`.
* `FinRel.reachable E a b`: `true` if `b` is reachable from `a` in zero or more steps.
* `FinRel.reachable₁ E a b`: `true` if `b` is reachable from `a` in one or more steps.
* `FinRel.acyclicB E`: `true` if `E` has no cycle.

## Main statements

* `FinRel.reachable_iff`: `E.reachable a b = true ↔ ReflTransGen E.toRel a b`.
* `FinRel.reachable₁_iff`: `E.reachable₁ a b = true ↔ TransGen E.toRel a b`.
* `FinRel.acyclicB_iff`: `E.acyclicB = true ↔ Acyclic E.toRel`.

## Implementation

`saturate` adds the successors of a node set again and again until no new node appears.
Each step that does not stop adds a new edge target. The number of edge targets is not more
than the number of edges. Thus `E.length + 1` steps are sufficient.

These tests are reference implementations. They are not efficient.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

/-- A finite relation: a list of edges. -/
abbrev FinRel (α : Type*) := List (α × α)

namespace FinRel

variable {α : Type*}

/-- The relation of an edge list. -/
def toRel (E : FinRel α) : α → α → Prop := fun a b => (a, b) ∈ E

@[simp]
theorem toRel_apply {E : FinRel α} {a b : α} : E.toRel a b ↔ (a, b) ∈ E := Iff.rfl

theorem toRel_append (E₁ E₂ : FinRel α) : (E₁ ++ E₂).toRel = E₁.toRel ⊔ E₂.toRel := by
  funext a b
  simp [toRel]

theorem toRel_mono {E₁ E₂ : FinRel α} (h : E₁ ⊆ E₂) : E₁.toRel ≤ E₂.toRel :=
  fun _ _ hab => h hab

variable [DecidableEq α] (E : FinRel α)

instance : DecidableRel E.toRel := fun a b => inferInstanceAs (Decidable ((a, b) ∈ E))

/-- The direct successors of `a`. -/
def succs (a : α) : List α := (E.filter fun e => e.1 = a).map Prod.snd

theorem mem_succs {a b : α} : b ∈ E.succs a ↔ E.toRel a b := by
  simp only [succs, List.mem_map, List.mem_filter, decide_eq_true_eq, toRel_apply]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro h
    exact ⟨(a, b), ⟨h, rfl⟩, rfl⟩

/-- The successors of the elements of `S` that are not in `S`. -/
def frontier (S : List α) : List α := (S.flatMap E.succs).filter fun b => b ∉ S

theorem mem_frontier {S : List α} {b : α} :
    b ∈ E.frontier S ↔ (∃ a ∈ S, E.toRel a b) ∧ b ∉ S := by
  simp [frontier, mem_succs]

/-- Add successors to `S` until no new node appears. `fuel` is the maximum number of steps. -/
def saturate : ℕ → List α → List α
  | 0, S => S
  | fuel + 1, S => if (E.frontier S).isEmpty then S else saturate fuel (E.frontier S ++ S)

/-- A node set is closed if it contains each successor of each of its elements. -/
def Closed (S : List α) : Prop := ∀ a ∈ S, ∀ b, E.toRel a b → b ∈ S

theorem subset_saturate (fuel : ℕ) (S : List α) : S ⊆ E.saturate fuel S := by
  induction fuel generalizing S with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    unfold saturate
    split
    · exact fun _ h => h
    · exact fun x hx => ih _ (List.mem_append_right _ hx)

/-- Each element of the saturation is reachable from an element of the start set. -/
theorem saturate_sound (fuel : ℕ) (S : List α) :
    ∀ x ∈ E.saturate fuel S, ∃ s ∈ S, ReflTransGen E.toRel s x := by
  induction fuel generalizing S with
  | zero => exact fun x hx => ⟨x, hx, ReflTransGen.refl⟩
  | succ fuel ih =>
    unfold saturate
    split
    · exact fun x hx => ⟨x, hx, ReflTransGen.refl⟩
    · intro x hx
      obtain ⟨s, hs, hsx⟩ := ih _ x hx
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨⟨a, ha, hab⟩, -⟩ := (E.mem_frontier).mp hs
        exact ⟨a, ha, ReflTransGen.head hab hsx⟩
      · exact ⟨s, hs, hsx⟩

/-- If the fuel is larger than the number of edge targets outside `S`, the saturation is closed. -/
theorem closed_saturate (fuel : ℕ) (S : List α)
    (h : ((E.map Prod.snd).toFinset \ S.toFinset).card < fuel) :
    E.Closed (E.saturate fuel S) := by
  induction fuel generalizing S with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    unfold saturate
    split
    · rename_i hempty
      intro a ha b hab
      by_contra hb
      have hmem : b ∈ E.frontier S := (E.mem_frontier).mpr ⟨⟨a, ha, hab⟩, hb⟩
      rw [List.isEmpty_iff] at hempty
      rw [hempty] at hmem
      exact absurd hmem List.not_mem_nil
    · rename_i hne
      apply ih
      refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.mp h)
      rw [Finset.ssubset_def]
      constructor
      · intro x hx
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, not_or] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩
      · intro hsub
        obtain ⟨x, hx⟩ : ∃ x, x ∈ E.frontier S := by
          cases hF : E.frontier S with
          | nil => simp [hF] at hne
          | cons x _ => exact ⟨x, List.mem_cons_self⟩
        obtain ⟨⟨a, -, hax⟩, hxS⟩ := (E.mem_frontier).mp hx
        have hx₁ : x ∈ (E.map Prod.snd).toFinset \ S.toFinset := by
          simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_map]
          exact ⟨⟨(a, x), hax, rfl⟩, hxS⟩
        have hx₂ := hsub hx₁
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, not_or] at hx₂
        exact hx₂.2.1 hx

omit [DecidableEq α] in
theorem Closed.mem_of_reflTransGen {S : List α} (hS : E.Closed S) {a b : α} (ha : a ∈ S)
    (hab : ReflTransGen E.toRel a b) : b ∈ S := by
  induction hab with
  | refl => exact ha
  | tail _ hcb ih => exact hS _ ih _ hcb

/-- `true` if `b` is reachable from `a` in zero or more steps. -/
def reachable (a b : α) : Bool := decide (b ∈ E.saturate (E.length + 1) [a])

/-- The reachability test is correct. -/
theorem reachable_iff {a b : α} : E.reachable a b = true ↔ ReflTransGen E.toRel a b := by
  simp only [reachable, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨s, hs, hsb⟩ := E.saturate_sound _ _ b h
    rw [List.mem_singleton] at hs
    exact hs ▸ hsb
  · intro h
    have hcard : ((E.map Prod.snd).toFinset \ [a].toFinset).card < E.length + 1 := by
      refine Nat.lt_succ_of_le ?_
      calc ((E.map Prod.snd).toFinset \ [a].toFinset).card
          ≤ (E.map Prod.snd).toFinset.card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ (E.map Prod.snd).length := List.toFinset_card_le _
        _ = E.length := List.length_map _
    exact (E.closed_saturate _ _ hcard).mem_of_reflTransGen E
      (E.subset_saturate _ _ List.mem_cons_self) h

instance (a b : α) : Decidable (ReflTransGen E.toRel a b) :=
  decidable_of_iff _ E.reachable_iff

/-- `true` if `b` is reachable from `a` in one or more steps. -/
def reachable₁ (a b : α) : Bool := (E.succs a).any fun c => E.reachable c b

/-- The test for reachability in one or more steps is correct. -/
theorem reachable₁_iff {a b : α} : E.reachable₁ a b = true ↔ TransGen E.toRel a b := by
  simp only [reachable₁, List.any_eq_true, mem_succs, reachable_iff]
  exact TransGen.head'_iff.symm

instance (a b : α) : Decidable (TransGen E.toRel a b) :=
  decidable_of_iff _ E.reachable₁_iff

/-- `true` if the edge list has no cycle. -/
def acyclicB : Bool := E.all fun e => !E.reachable e.2 e.1

/-- The acyclicity test is correct. -/
theorem acyclicB_iff : E.acyclicB = true ↔ Acyclic E.toRel := by
  simp only [acyclicB, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, reachable_iff]
  constructor
  · intro h
    refine acyclic_iff.mpr fun a ha => ?_
    obtain ⟨b, hab, hba⟩ := TransGen.head'_iff.mp ha
    exact h (a, b) hab hba
  · intro h e he hreach
    exact h.irrefl e.1 (TransGen.head' he hreach)

instance : Decidable (Acyclic E.toRel) :=
  decidable_of_iff _ E.acyclicB_iff

/-- The relation of a list with one more edge. -/
theorem toRel_cons {α : Type} {e : α × α} {E : List (α × α)} :
    FinRel.toRel (e :: E) = Rel.edge e.1 e.2 ⊔ FinRel.toRel E := by
  funext a b
  obtain ⟨u, v⟩ := e
  simp [FinRel.toRel]

/-- The relation of the empty list. -/
theorem toRel_nil {α : Type} : FinRel.toRel ([] : List (α × α)) = ⊥ := by
  funext a b
  simp [FinRel.toRel]

end FinRel

end IsolationMonitoring
