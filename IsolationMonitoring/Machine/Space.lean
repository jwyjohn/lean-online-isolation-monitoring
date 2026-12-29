module

public import IsolationMonitoring.Checker.Online
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

/-!
# Tools for space lower bounds

A deterministic online checker that is in the same state after two inputs gives the same
verdicts for each continuation. Thus two inputs that need different verdicts for some
continuation force two different states. A large family of such inputs forces a large number of
states, and thus a large number of bits.

## Main definitions

* `OnlineChecker.Distinguishable I A l₁ l₂`: a continuation `w` exists such that `l₁ ++ w` and
  `l₂ ++ w` are admissible inputs and only one of the two histories satisfies `I`.
* `OnlineChecker.UsesBits C P b`: the checker keeps the states that it reaches on the inputs in
  `P` in `b` bits. An injective code into `Fin (2 ^ b)` shows this.

## Main statements

* `OnlineChecker.run_append_of_run_eq`, `OnlineChecker.verdictAfter_append_of_run_eq`: the same
  state gives the same future states and the same future verdicts.
* `OnlineChecker.Distinguishable.mono`: a larger set of admissible inputs keeps distinguishable
  inputs distinguishable.
* `OnlineChecker.not_distinguishable_self`, `OnlineChecker.distinguishable_symm`: no input is
  distinguishable from itself, and the relation "distinguishable" is symmetric.
* `OnlineChecker.distinguishable_of_append`: two inputs are distinguishable if they are
  distinguishable after the same new arrivals.
* `OnlineChecker.not_distinguishable_of_not_sat`: let each admissible input be differentiated. Then
  two inputs with a violation are not distinguishable.
* `OnlineChecker.Monitors.run_ne_of_distinguishable`: a correct checker is in different states
  after distinguishable inputs.
* `OnlineChecker.Monitors.not_distinguishable_of_eq` gives the contrapositive.
* `OnlineChecker.Monitors.injective_run_of_distinguishable` gives an injective state map
  for a family of inputs that are distinguishable in pairs. The index type can be infinite.
* `OnlineChecker.Monitors.card_le_of_distinguishable`: a family of `n` inputs that are
  distinguishable in pairs forces `n` states.
* `OnlineChecker.Monitors.le_bits_of_distinguishable`: a family of `2 ^ N` such inputs forces
  `N` bits.
-/

@[expose] public section

namespace IsolationMonitoring

open History

namespace OnlineChecker

variable {κ ν : Type} {C : OnlineChecker κ ν} {l₁ l₂ : List (Arrival κ ν)}

/-- The same state gives the same future states. -/
theorem run_append_of_run_eq (h : C.run l₁ = C.run l₂) (w : List (Arrival κ ν)) :
    C.run (l₁ ++ w) = C.run (l₂ ++ w) := by
  rw [run_append, run_append, h]

/-- The same state gives the same future verdicts. -/
theorem verdictAfter_append_of_run_eq (h : C.run l₁ = C.run l₂) (w : List (Arrival κ ν)) :
    C.verdictAfter (l₁ ++ w) = C.verdictAfter (l₂ ++ w) :=
  congrArg C.verdict (run_append_of_run_eq h w)

variable [DecidableEq κ] [DecidableEq ν] {I : Level} {A P : List (Arrival κ ν) → Prop}

/--
The inputs `l₁` and `l₂` are distinguishable: for some continuation `w`, the two inputs
`l₁ ++ w` and `l₂ ++ w` are admissible and only one of the two histories satisfies `I`.
-/
def Distinguishable (I : Level) (A : List (Arrival κ ν) → Prop) (l₁ l₂ : List (Arrival κ ν)) :
    Prop :=
  ∃ w, A (l₁ ++ w) ∧ A (l₂ ++ w) ∧ ¬ (ofTrace (l₁ ++ w) ⊨ I ↔ ofTrace (l₂ ++ w) ⊨ I)

/-- A larger set of admissible inputs keeps distinguishable inputs distinguishable. -/
theorem Distinguishable.mono {A' : List (Arrival κ ν) → Prop} {l₁ l₂ : List (Arrival κ ν)}
    (hA : ∀ l, A l → A' l) (h : Distinguishable I A l₁ l₂) :
    Distinguishable I A' l₁ l₂ := by
  obtain ⟨w, h₁, h₂, hne⟩ := h
  exact ⟨w, hA _ h₁, hA _ h₂, hne⟩

/-- No input is distinguishable from itself. -/
theorem not_distinguishable_self (l : List (Arrival κ ν)) : ¬ Distinguishable I A l l :=
  fun ⟨_, _, _, hne⟩ => hne Iff.rfl

/-- The relation "distinguishable" is symmetric. -/
theorem distinguishable_symm {l₁ l₂ : List (Arrival κ ν)} (h : Distinguishable I A l₁ l₂) :
    Distinguishable I A l₂ l₁ := by
  obtain ⟨w, h₁, h₂, hne⟩ := h
  exact ⟨w, h₂, h₁, fun e => hne e.symm⟩

/-- If two inputs are distinguishable after the same arrivals `w`, they are distinguishable. -/
theorem distinguishable_of_append {l₁ l₂ w : List (Arrival κ ν)}
    (h : Distinguishable I A (l₁ ++ w) (l₂ ++ w)) : Distinguishable I A l₁ l₂ := by
  obtain ⟨w', h₁, h₂, hne⟩ := h
  rw [List.append_assoc] at h₁ h₂
  rw [List.append_assoc, List.append_assoc] at hne
  exact ⟨w ++ w', h₁, h₂, hne⟩

/-- Let each admissible input be differentiated. Then a violation is final, and two inputs with a
violation are not distinguishable. -/
theorem not_distinguishable_of_not_sat {l₁ l₂ : List (Arrival κ ν)}
    (hA : ∀ l, A l → (ofTrace l).Differentiated)
    (h₁ : ¬ ofTrace l₁ ⊨ I) (h₂ : ¬ ofTrace l₂ ⊨ I) : ¬ Distinguishable I A l₁ l₂ := by
  rintro ⟨w, hw₁, hw₂, hne⟩
  have hp : ∀ l, l <+: l ++ w := fun l => List.prefix_append l w
  exact hne (iff_of_false (not_sat_of_le (ofTrace_le_of_prefix (hp l₁)) (hA _ hw₁) h₁)
    (not_sat_of_le (ofTrace_le_of_prefix (hp l₂)) (hA _ hw₂) h₂))

/-- A correct checker is in different states after distinguishable inputs. -/
theorem Monitors.run_ne_of_distinguishable (h : C.Monitors I A)
    (hd : Distinguishable I A l₁ l₂) : C.run l₁ ≠ C.run l₂ := by
  obtain ⟨w, h₁, h₂, hne⟩ := hd
  intro heq
  apply hne
  rw [← h (l₁ ++ w) h₁, ← h (l₂ ++ w) h₂, verdictAfter_append_of_run_eq heq w]

/-- No continuation distinguishes inputs that give a correct checker the same state. -/
theorem Monitors.not_distinguishable_of_eq (h : C.Monitors I A) (he : C.run l₁ = C.run l₂) :
    ¬ Distinguishable I A l₁ l₂ :=
  fun hd => h.run_ne_of_distinguishable hd he

/-- A family of `n` inputs that are distinguishable in pairs forces `n` states. -/
theorem Monitors.card_le_of_distinguishable [Fintype C.State] (h : C.Monitors I A) {n : ℕ}
    (u : Fin n → List (Arrival κ ν))
    (hu : ∀ i j, i ≠ j → Distinguishable I A (u i) (u j)) : n ≤ Fintype.card C.State := by
  have hinj : Function.Injective fun i => C.run (u i) := by
    intro i j hij
    by_contra hne
    exact h.run_ne_of_distinguishable (hu i j hne) hij
  simpa using Fintype.card_le_of_injective _ hinj

/--
The checker keeps the states that it reaches on the inputs in `P` in `b` bits: a code into
`Fin (2 ^ b)` is injective on these states.
-/
def UsesBits (C : OnlineChecker κ ν) (P : List (Arrival κ ν) → Prop) (b : ℕ) : Prop :=
  ∃ enc : C.State → Fin (2 ^ b), ∀ l₁ l₂, P l₁ → P l₂ →
    enc (C.run l₁) = enc (C.run l₂) → C.run l₁ = C.run l₂

/-- A family of `2 ^ N` inputs in `P` that are distinguishable in pairs forces `N` bits. -/
theorem Monitors.le_bits_of_distinguishable (h : C.Monitors I A) {N b : ℕ}
    (u : Fin (2 ^ N) → List (Arrival κ ν)) (hP : ∀ i, P (u i))
    (hu : ∀ i j, i ≠ j → Distinguishable I A (u i) (u j)) (hb : C.UsesBits P b) : N ≤ b := by
  obtain ⟨enc, henc⟩ := hb
  have hinj : Function.Injective fun i => enc (C.run (u i)) := by
    intro i j hij
    by_contra hne
    exact h.run_ne_of_distinguishable (hu i j hne) (henc _ _ (hP i) (hP j) hij)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-! ### Families with any index type -/

/-- A correct checker reaches different states for different indices of this family. -/
theorem Monitors.injective_run_of_distinguishable {ι : Type*} (h : C.Monitors I A)
    (u : ι → List (Arrival κ ν))
    (hu : ∀ i j, i ≠ j → Distinguishable I A (u i) (u j)) :
    Function.Injective fun i => C.run (u i) := by
  intro i j hij
  by_contra hne
  exact h.run_ne_of_distinguishable (hu i j hne) hij

end OnlineChecker

end IsolationMonitoring
