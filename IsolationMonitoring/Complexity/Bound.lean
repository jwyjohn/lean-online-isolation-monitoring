module

public import IsolationMonitoring.Machine.OnlineAlg
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Complexity bounds

A bound of the form `O(g)` with more than one parameter has no standard filter. This file uses
a direct definition: `f` is at most a constant times `g + 1`, for all parameter values. The
`+ 1` makes the definition correct when `g` is zero.

## Main definitions

* `BoundedBy f g`: a constant `c` exists such that `f p ≤ c * (g p + 1)` for all `p`.
* `SameOrder f g`: `BoundedBy f g` and `BoundedBy g f`.
* `OnlineAlg.TimeIn A size g`: the total time of `A` is bounded by `g` of the size parameters.
* `OnlineAlg.SpaceIn A size g`: the state size of `A` is bounded by `g` of the size parameters.
* `OnlineAlg.SpaceAtLeast A size g`: `g` of the size parameters is bounded by the state size.

## Main statements

* `BoundedBy.refl`, `BoundedBy.trans`, `BoundedBy.add`, `BoundedBy.const_mul`, `BoundedBy.mul`,
  `BoundedBy.comp`: the algebra of bounds.
* `boundedBy_iff_isBigO`: `BoundedBy f g` is the same as `f =O[⊤] (g + 1)` in Mathlib.
* `OnlineAlg.AmortizedTimeLE.timeIn`: an amortized bound gives linear total time.
-/

@[expose] public section

namespace IsolationMonitoring

variable {P Q : Type} {f f₁ f₂ g g₁ g₂ h : P → ℕ}

/-- `f` is at most a constant times `g + 1`. -/
def BoundedBy (f g : P → ℕ) : Prop := ∃ c, ∀ p, f p ≤ c * (g p + 1)

/-- `f` and `g` bound each other. -/
def SameOrder (f g : P → ℕ) : Prop := BoundedBy f g ∧ BoundedBy g f

namespace BoundedBy

theorem of_le (hfg : ∀ p, f p ≤ g p) : BoundedBy f g :=
  ⟨1, fun p => by have := hfg p; omega⟩

theorem refl (f : P → ℕ) : BoundedBy f f := of_le fun _ => Nat.le_refl _

theorem trans (h₁ : BoundedBy f g) (h₂ : BoundedBy g h) : BoundedBy f h := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨c₁ * (c₂ + 1), fun p => ?_⟩
  calc f p ≤ c₁ * (g p + 1) := hc₁ p
    _ ≤ c₁ * (c₂ * (h p + 1) + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (hc₂ p))
    _ ≤ c₁ * ((c₂ + 1) * (h p + 1)) := Nat.mul_le_mul_left _ (by
        rw [Nat.add_mul, Nat.one_mul]; omega)
    _ = c₁ * (c₂ + 1) * (h p + 1) := (Nat.mul_assoc _ _ _).symm

theorem add (h₁ : BoundedBy f₁ g) (h₂ : BoundedBy f₂ g) :
    BoundedBy (fun p => f₁ p + f₂ p) g := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨c₁ + c₂, fun p => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (hc₁ p) (hc₂ p)

theorem const_mul (c : ℕ) (h₁ : BoundedBy f g) : BoundedBy (fun p => c * f p) g := by
  obtain ⟨c₁, hc₁⟩ := h₁
  refine ⟨c * c₁, fun p => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hc₁ p)

theorem mul (h₁ : BoundedBy f₁ g₁) (h₂ : BoundedBy f₂ g₂) :
    BoundedBy (fun p => f₁ p * f₂ p) (fun p => (g₁ p + 1) * (g₂ p + 1)) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨c₁ * c₂, fun p => ?_⟩
  calc f₁ p * f₂ p ≤ c₁ * (g₁ p + 1) * (c₂ * (g₂ p + 1)) := Nat.mul_le_mul (hc₁ p) (hc₂ p)
    _ = c₁ * c₂ * ((g₁ p + 1) * (g₂ p + 1)) := by ac_rfl
    _ ≤ c₁ * c₂ * ((g₁ p + 1) * (g₂ p + 1) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- A bound stays correct after a change of the parameter type. -/
theorem comp (h₁ : BoundedBy f g) (φ : Q → P) :
    BoundedBy (fun q => f (φ q)) (fun q => g (φ q)) := by
  obtain ⟨c, hc⟩ := h₁
  exact ⟨c, fun q => hc (φ q)⟩

/-- A larger bound function is also a bound. -/
theorem mono_right (h₁ : BoundedBy f g) (hgh : ∀ p, g p ≤ h p) : BoundedBy f h :=
  h₁.trans (of_le hgh)

end BoundedBy

/-- The definition `BoundedBy` agrees with the relation `=O[⊤]` of Mathlib. -/
theorem boundedBy_iff_isBigO :
    BoundedBy f g ↔ (fun p => (f p : ℝ)) =O[⊤] fun p => (g p : ℝ) + 1 := by
  rw [Asymptotics.isBigO_top]
  have hnorm : ∀ p, ‖(g p : ℝ) + 1‖ = (g p : ℝ) + 1 := fun p =>
    Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hnorm' : ∀ p, ‖(f p : ℝ)‖ = (f p : ℝ) := fun p => Real.norm_of_nonneg (Nat.cast_nonneg _)
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun p => ?_⟩
    rw [hnorm, hnorm']
    exact_mod_cast hc p
  · rintro ⟨C, hC⟩
    refine ⟨⌈C⌉₊, fun p => ?_⟩
    have h₁ := hC p
    rw [hnorm, hnorm'] at h₁
    have h₂ : C * ((g p : ℝ) + 1) ≤ (⌈C⌉₊ : ℝ) * ((g p : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil C) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    exact_mod_cast h₁.trans h₂

/-! ### Bounds for online algorithms -/

namespace OnlineAlg

variable {ι ο : Type} (A : OnlineAlg ι ο)

/-- The total time of `A` is bounded by `g` of the size parameters. -/
def TimeIn (size : List ι → P) (g : P → ℕ) : Prop :=
  BoundedBy (fun l => A.totalTime l) (fun l => g (size l))

/-- The state size of `A` is bounded by `g` of the size parameters. -/
def SpaceIn (size : List ι → P) (g : P → ℕ) : Prop :=
  BoundedBy (fun l => A.size (A.state l)) (fun l => g (size l))

/-- `g` of the size parameters is bounded by the state size of `A`: a lower bound on space. -/
def SpaceAtLeast (size : List ι → P) (g : P → ℕ) : Prop :=
  BoundedBy (fun l => g (size l)) (fun l => A.size (A.state l))

variable {A}

/-- An amortized bound gives linear total time. -/
theorem AmortizedTimeLE.timeIn {c : ℕ} (hA : A.AmortizedTimeLE c) :
    A.TimeIn List.length id :=
  ⟨c, fun l => (hA l).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

/-- A bound on each step gives linear total time. -/
theorem StepTimeLE.timeIn {c : ℕ} (hA : A.StepTimeLE c) : A.TimeIn List.length id :=
  hA.amortized.timeIn

end OnlineAlg

end IsolationMonitoring
