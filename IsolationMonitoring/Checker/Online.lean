module

public import IsolationMonitoring.Checker.Offline
public import IsolationMonitoring.Model.Stream

/-!
# Online checkers

An online checker gets the arrivals one after the other. It keeps a state and gives a verdict
after each arrival. The type of `step` makes the checker a black-box checker: the checker gets
only arrivals, and an arrival contains only the data that a client sees.

## Main definitions

* `OnlineChecker κ ν`: a deterministic machine with a state, a step function, and a verdict
  function on states.
* `OnlineChecker.run C l`: the state after the arrivals `l`.
* `OnlineChecker.verdictAfter C l`: the verdict after the arrivals `l`.
* `OnlineChecker.Sound C I A`, `OnlineChecker.Complete C I A`: as for offline checkers, for each
  list of arrivals that satisfies the assumption `A`.
* `OnlineChecker.Monitors C I A`: after each list of arrivals that satisfies `A`, the verdict is
  `true` if and only if the history satisfies `I`.
* `Admissible.differentiated`, `Admissible.selfContained`: the usual assumptions.

## Main statements

* `OnlineChecker.monitors_iff`: a checker is correct on `A` if and only if it is sound and
  complete on `A`.
* `OnlineChecker.Monitors.mono`: a checker that is correct on `A` is correct on each subset of
  `A`.
* `OnlineChecker.Monitors.verdict_false_of_prefix`: let the checker be correct on `A`, and let a
  prefix and its extension be in `A`. If the longer history is differentiated, a `false` verdict
  on the prefix stays `false`.
-/

@[expose] public section

namespace IsolationMonitoring

open History

variable {κ ν : Type}

/-- An online checker: a deterministic machine that reads arrivals. -/
structure OnlineChecker (κ ν : Type) where
  /-- The states. -/
  State : Type
  /-- The initial state. -/
  init : State
  /-- The step for one arrival. -/
  step : State → Arrival κ ν → State
  /-- The verdict of a state. `true` means no violation. -/
  verdict : State → Bool

namespace OnlineChecker

section Run

variable (C : OnlineChecker κ ν)

/-- The state after a list of arrivals. -/
def run (l : List (Arrival κ ν)) : C.State := l.foldl C.step C.init

/-- The verdict after a list of arrivals. -/
def verdictAfter (l : List (Arrival κ ν)) : Bool := C.verdict (C.run l)

@[simp] theorem run_nil : C.run [] = C.init := rfl

theorem run_append (l₁ l₂ : List (Arrival κ ν)) :
    C.run (l₁ ++ l₂) = l₂.foldl C.step (C.run l₁) := List.foldl_append

@[simp] theorem run_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    C.run (l ++ [a]) = C.step (C.run l) a := by
  simp [run_append]

end Run

variable [DecidableEq κ] [DecidableEq ν] (C : OnlineChecker κ ν) (I : Level)
  (A A' : List (Arrival κ ν) → Prop)

/-- On the inputs in `A`, each reported violation is a violation. -/
def Sound : Prop := ∀ l, A l → C.verdictAfter l = false → ¬ ofTrace l ⊨ I

/-- On the inputs in `A`, the checker reports each violation. -/
def Complete : Prop := ∀ l, A l → ¬ ofTrace l ⊨ I → C.verdictAfter l = false

/-- On the inputs in `A`, the verdict is `true` if and only if the history satisfies `I`. -/
def Monitors : Prop := ∀ l, A l → (C.verdictAfter l = true ↔ ofTrace l ⊨ I)

variable {C I A A'}

theorem monitors_iff : C.Monitors I A ↔ C.Sound I A ∧ C.Complete I A := by
  constructor
  · intro h
    refine ⟨fun l hA hf hs => ?_, fun l hA hv => ?_⟩
    · rw [(h l hA).mpr hs] at hf
      exact Bool.noConfusion hf
    · cases hc : C.verdictAfter l with
      | false => rfl
      | true => exact absurd ((h l hA).mp hc) hv
  · rintro ⟨hs, hc⟩ l hA
    constructor
    · intro ht
      by_contra hv
      rw [hc l hA hv] at ht
      exact Bool.noConfusion ht
    · intro hsat
      cases hC : C.verdictAfter l with
      | false => exact absurd hsat (hs l hA hC)
      | true => rfl

theorem Monitors.sound (h : C.Monitors I A) : C.Sound I A := (monitors_iff.mp h).1

theorem Monitors.complete (h : C.Monitors I A) : C.Complete I A := (monitors_iff.mp h).2

theorem Monitors.mono (h : C.Monitors I A) (hA : ∀ l, A' l → A l) : C.Monitors I A' :=
  fun l hl => h l (hA l hl)

/-- Let the checker be correct on `A`, and let a prefix and its extension be in `A`. If the longer
history is differentiated, a `false` verdict on the prefix stays `false`. -/
theorem Monitors.verdict_false_of_prefix (h : C.Monitors I A) {l₁ l₂ : List (Arrival κ ν)}
    (hpre : l₁ <+: l₂) (h₁ : A l₁) (h₂ : A l₂) (hd : (ofTrace l₂).Differentiated)
    (hf : C.verdictAfter l₁ = false) : C.verdictAfter l₂ = false :=
  h.complete l₂ h₂ (not_sat_of_le (ofTrace_le_of_prefix hpre) hd (h.sound l₁ h₁ hf))

end OnlineChecker

namespace Admissible

variable [DecidableEq κ] [DecidableEq ν]

/-- The history of the arrivals is differentiated. -/
def differentiated (l : List (Arrival κ ν)) : Prop := (ofTrace l).Differentiated

/--
The arrivals are the trace of a stream that is self-contained, and the history is
differentiated.
-/
def selfContained (l : List (Arrival κ ν)) : Prop :=
  ∃ S : Stream κ ν, S.trace = l ∧ S.SelfContained ∧ S.history.Differentiated

theorem selfContained.differentiated {l : List (Arrival κ ν)} (h : selfContained l) :
    differentiated l := by
  obtain ⟨S, rfl, -, hd⟩ := h
  exact hd

end Admissible

end IsolationMonitoring
