module

public import IsolationMonitoring.Machine.Space
public import IsolationMonitoring.Complexity.Params
public import Mathlib.Data.Fintype.EquivFin

/-!
# Claims of the project

This file contains the claims of the project. A claim is a definition of type `Prop`. An open
claim has no proof. The definition of a proved claim stays in this file, and its docstring names the
proof. The theorems in this file show what each claim gives. They take the claim as a hypothesis.

## The space lower bound

A deterministic, sound, and complete black-box online checker must keep data about the inputs
that it got. The claim gives, for each `N`, a family of `2 ^ N` inputs. The number of operations
in each input is at most linear in `N`. Such a checker is in a different state after each input of
the family. Thus it needs `N` bits to keep its states on the family. The bound is about the set of
these states. It is not about the state after one input.

At each batch boundary of a self-contained stream, each external read has a matching writer. The two
claims use clean inputs. The module `IsolationMonitoring/Monitoring/TwoKeys/LowerBound.lean` proves
the two claims. It proves the bound for each level on a smaller set of inputs. In these inputs, each
writer arrives before its readers. The inputs have at most two keys, at most two sessions, and at
most two operations in each transaction.

## Main definitions

* `Targets.Clean`: the inputs with natural keys and values and a differentiated, well-formed
  history. A well-formed history is internally consistent, and each external read has a writer.
* `Targets.SpaceLowerBound I A`: the space lower bound for the level `I` on the admissible inputs
  `A`. For each `N`, `2 ^ N` inputs are distinguishable in pairs for `I` and `A`. Each of these
  inputs has at most `c * (N + 1)` operations. The constant `c` is the same for each `N`.
* `Targets.spaceLowerBound_weak`: **proved claim.** The space lower bound holds for the levels
  RC, RA, and CC on clean inputs. The proof is `TwoKeys.spaceLowerBound_weak_holds`.
* `Targets.spaceLowerBound_strong`: **proved claim.** The space lower bound holds for the levels
  PC, SI, and SER on clean inputs. The proof is `TwoKeys.spaceLowerBound_strong_holds`.

## Main statements

* `Targets.SpaceLowerBound.mono`: a lower bound for a set of inputs is a lower bound for each
  larger set of inputs.
* `Targets.SpaceLowerBound.le_bits`: for each `N`, the claim gives a family of `2 ^ N` inputs. Each
  online checker that is correct on the admissible inputs needs `N` bits for its states on the
  family.
* `Targets.SpaceLowerBound.not_finite`: the claim shows that no online checker with a finite number
  of states is correct on the admissible inputs.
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
The space lower bound for the level `I` on the admissible inputs `A`. For each `N`, `2 ^ N` inputs
are distinguishable in pairs for `I` and `A`. Each of these inputs has at most `c * (N + 1)`
operations. The constant `c` is the same for each `N`.
-/
def SpaceLowerBound (I : Level) (A : List (Arrival ℕ ℕ) → Prop) : Prop :=
  ∃ c : ℕ, ∀ N : ℕ, ∃ u : Fin (2 ^ N) → List (Arrival ℕ ℕ),
    (∀ i, (Params.ofTrace (u i)).ops ≤ c * (N + 1)) ∧
      ∀ i j, i ≠ j → Distinguishable I A (u i) (u j)

/--
**Proved claim.** The space lower bound holds for RC, RA, and CC on clean inputs. The proof is
`TwoKeys.spaceLowerBound_weak_holds` in `IsolationMonitoring/Monitoring/TwoKeys/LowerBound.lean`.
-/
def spaceLowerBound_weak : Prop := ∀ I : Level, I ≤ .cc → SpaceLowerBound I Clean

/--
**Proved claim.** The space lower bound holds for PC, SI, and SER on clean inputs. The proof is
`TwoKeys.spaceLowerBound_strong_holds` in
`IsolationMonitoring/Monitoring/TwoKeys/LowerBound.lean`.
-/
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
The claim gives a lower bound in bits. For each `N`, a family of `2 ^ N` inputs with at most
`c * (N + 1)` operations exists. The family is the same for each checker. Let an online checker be
correct for `I` on `A`. If it keeps its states on the family in `b` bits, then `N ≤ b`.
-/
theorem SpaceLowerBound.le_bits (h : SpaceLowerBound I A) :
    ∃ c : ℕ, ∀ N : ℕ, ∃ u : Fin (2 ^ N) → List (Arrival ℕ ℕ),
      (∀ i, (Params.ofTrace (u i)).ops ≤ c * (N + 1)) ∧
        ∀ C : OnlineChecker ℕ ℕ, C.Monitors I A → ∀ b : ℕ,
          C.UsesBits (fun l => ∃ i, l = u i) b → N ≤ b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun N => ?_⟩
  obtain ⟨u, hsize, hu⟩ := hc N
  exact ⟨u, hsize, fun C hC b hb => hC.le_bits_of_distinguishable u (fun i => ⟨i, rfl⟩) hu hb⟩

/-- The claim shows that no online checker with a finite number of states is correct for `I` on
`A`. -/
theorem SpaceLowerBound.not_finite (h : SpaceLowerBound I A) (C : OnlineChecker ℕ ℕ)
    (hC : C.Monitors I A) : ¬ Finite C.State := by
  intro hfin
  have := Fintype.ofFinite C.State
  obtain ⟨c, hc⟩ := h
  obtain ⟨u, -, hu⟩ := hc (Fintype.card C.State)
  exact absurd (hC.card_le_of_distinguishable u hu) (Nat.not_le.mpr Nat.lt_two_pow_self)

end IsolationMonitoring.Targets
