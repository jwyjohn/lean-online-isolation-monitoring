module

public import IsolationMonitoring.Machine.Space
public import IsolationMonitoring.Complexity.Params
public import Mathlib.Data.Fintype.EquivFin

/-!
# Open claims

This file contains the open claims of the project. An open claim is a definition of type `Prop`.
It has no proof in the framework. A later task proves it or disproves it. The theorems in this
file show what each open claim gives. They take the claim as a hypothesis.

## The space lower bound

A deterministic, sound, and complete black-box online checker must keep data about the inputs
that it got. The claim is that such a checker needs `N` bits of state for some input with a
number of operations that is linear in `N`. In a self-contained stream, each read has a writer.
The claim is open for self-contained streams.

## Main definitions

* `Targets.Clean`: the inputs with a differentiated, self-contained, and internally consistent
  history.
* `Targets.SpaceLowerBound I A`: a constant `c` exists such that, for each `N`, `2 ^ N` inputs
  with at most `c * (N + 1)` operations are distinguishable in pairs for the level `I` and the
  admissible inputs `A`.
* `Targets.spaceLowerBound_weak`: **open claim.** The space lower bound holds for the levels
  RC, RA, and CC on clean inputs.
* `Targets.spaceLowerBound_strong`: **open claim.** The space lower bound holds for the levels
  PC, SI, and SER on clean inputs.

## Main statements

* `Targets.SpaceLowerBound.mono`: a lower bound for a set of inputs is a lower bound for each
  larger set of inputs.
* `Targets.SpaceLowerBound.le_bits`: the claim gives a lower bound of `N` bits for each correct
  online checker.
* `Targets.SpaceLowerBound.not_finite`: the claim shows that no correct online checker has a
  finite number of states.
-/

@[expose] public section

namespace IsolationMonitoring.Targets

open History OnlineChecker

/--
The clean inputs: the arrivals are the trace of a self-contained stream, the history is
differentiated, and each transaction is internally consistent.
-/
def Clean (l : List (Arrival ℕ ℕ)) : Prop :=
  Admissible.selfContained l ∧ (ofTrace l).IntConsistent

/--
The space lower bound for the level `I` on the admissible inputs `A`: a constant `c` exists such
that, for each `N`, `2 ^ N` inputs with at most `c * (N + 1)` operations are distinguishable in
pairs.
-/
def SpaceLowerBound (I : Level) (A : List (Arrival ℕ ℕ) → Prop) : Prop :=
  ∃ c : ℕ, ∀ N : ℕ, ∃ u : Fin (2 ^ N) → List (Arrival ℕ ℕ),
    (∀ i, (Params.ofTrace (u i)).ops ≤ c * (N + 1)) ∧
      ∀ i j, i ≠ j → Distinguishable I A (u i) (u j)

/-- **Open claim.** The space lower bound holds for RC, RA, and CC on clean inputs. -/
def spaceLowerBound_weak : Prop := ∀ I : Level, I ≤ .cc → SpaceLowerBound I Clean

/-- **Open claim.** The space lower bound holds for PC, SI, and SER on clean inputs. -/
def spaceLowerBound_strong : Prop := ∀ I : Level, .pc ≤ I → SpaceLowerBound I Clean

variable {I : Level} {A A' : List (Arrival ℕ ℕ) → Prop}

/-- Inputs that are distinguishable for `A` are distinguishable for each larger set `A'`. -/
theorem distinguishable_mono (hA : ∀ l, A l → A' l) {l₁ l₂ : List (Arrival ℕ ℕ)}
    (h : Distinguishable I A l₁ l₂) : Distinguishable I A' l₁ l₂ := by
  obtain ⟨w, h₁, h₂, hne⟩ := h
  exact ⟨w, hA _ h₁, hA _ h₂, hne⟩

/-- A lower bound for a set of inputs is a lower bound for each larger set of inputs. -/
theorem SpaceLowerBound.mono (hA : ∀ l, A l → A' l) (h : SpaceLowerBound I A) :
    SpaceLowerBound I A' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun N => ?_⟩
  obtain ⟨u, hsize, hu⟩ := hc N
  exact ⟨u, hsize, fun i j hij => distinguishable_mono hA (hu i j hij)⟩

/-- A lower bound on clean inputs is a lower bound on differentiated inputs. -/
theorem SpaceLowerBound.differentiated (h : SpaceLowerBound I Clean) :
    SpaceLowerBound I Admissible.differentiated :=
  h.mono fun _ hl => hl.1.differentiated

/--
The claim gives a lower bound in bits. For each `N`, a correct online checker that keeps its
states on inputs with at most `c * (N + 1)` operations in `b` bits has `N ≤ b`.
-/
theorem SpaceLowerBound.le_bits (h : SpaceLowerBound I A) :
    ∃ c : ℕ, ∀ C : OnlineChecker ℕ ℕ, C.Monitors I A → ∀ N b : ℕ,
      C.UsesBits (fun l => (Params.ofTrace l).ops ≤ c * (N + 1)) b → N ≤ b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun C hC N b hb => ?_⟩
  obtain ⟨u, hsize, hu⟩ := hc N
  exact hC.le_bits_of_distinguishable u hsize hu hb

/-- The claim shows that no correct online checker has a finite number of states. -/
theorem SpaceLowerBound.not_finite (h : SpaceLowerBound I A) (C : OnlineChecker ℕ ℕ)
    (hC : C.Monitors I A) : ¬ Finite C.State := by
  intro hfin
  have := Fintype.ofFinite C.State
  obtain ⟨c, hc⟩ := h
  obtain ⟨u, -, hu⟩ := hc (Fintype.card C.State)
  exact absurd (hC.card_le_of_distinguishable u hu) (Nat.not_le.mpr Nat.lt_two_pow_self)

end IsolationMonitoring.Targets
