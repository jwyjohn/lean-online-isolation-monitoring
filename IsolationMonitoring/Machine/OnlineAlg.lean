module

public import IsolationMonitoring.Machine.Cost
public import IsolationMonitoring.Checker.Online

/-!
# Online algorithms with costs

An online algorithm with costs is a deterministic machine. Each step has a time cost, and each
state has a size. This is the execution machine of version 1 of the framework.

## Main definitions

* `OnlineAlg ι ο`: a machine with inputs of type `ι` and outputs of type `ο`.
* `OnlineAlg.state A l`, `OnlineAlg.output A l`: the state and the output after the inputs `l`.
* `OnlineAlg.totalTime A l`: the time of the full run on `l`.
* `OnlineAlg.stepTime A l a`: the time of the step for the input `a` after the inputs `l`.
* `OnlineAlg.StepTimeLE A c`: each step uses at most `c` time units.
* `OnlineAlg.AmortizedTimeLE A c`: each run on `n` inputs uses at most `c * n` time units.
* `OnlineAlg.PeakSpaceLE A l B`: during the run on `l`, the size of the state is at most `B`.
* `OnlineAlg.toChecker A`: the online checker of an algorithm, without the costs.

## Main statements

* `OnlineAlg.totalTime_concat`: the total time is the sum of the step times.
* `OnlineAlg.StepTimeLE.amortized`: a bound on each step is an amortized bound.
-/

@[expose] public section

namespace IsolationMonitoring

open Cslib.Algorithms.Lean

/-- An online algorithm with costs. -/
structure OnlineAlg (ι ο : Type) where
  /-- The states. -/
  State : Type
  /-- The initial state. -/
  init : State
  /-- The step for one input, with its time cost. -/
  step : State → ι → TimeM ℕ State
  /-- The output of a state. -/
  out : State → ο
  /-- The size of a state. -/
  size : State → ℕ

namespace OnlineAlg

variable {ι ο : Type} (A : OnlineAlg ι ο) {c : ℕ}

/-- The run on a list of inputs, with the total time. -/
def runT (l : List ι) : TimeM ℕ A.State := foldlT A.step A.init l

/-- The state after a list of inputs. -/
def state (l : List ι) : A.State := (A.runT l).ret

/-- The time of the run on a list of inputs. -/
def totalTime (l : List ι) : ℕ := (A.runT l).time

/-- The output after a list of inputs. -/
def output (l : List ι) : ο := A.out (A.state l)

/-- The time of the step for the input `a` after the inputs `l`. -/
def stepTime (l : List ι) (a : ι) : ℕ := (A.step (A.state l) a).time

theorem state_eq_foldl (l : List ι) :
    A.state l = l.foldl (fun s a => (A.step s a).ret) A.init := foldlT_ret _ _ _

@[simp] theorem state_nil : A.state [] = A.init := rfl

@[simp] theorem totalTime_nil : A.totalTime [] = 0 := rfl

theorem state_concat (l : List ι) (a : ι) :
    A.state (l ++ [a]) = (A.step (A.state l) a).ret := by
  simp [state_eq_foldl]

/-- The total time is the sum of the step times. -/
theorem totalTime_concat (l : List ι) (a : ι) :
    A.totalTime (l ++ [a]) = A.totalTime l + A.stepTime l a := by
  simp [totalTime, runT, foldlT_time_append, stepTime, state]

/-- Each step uses at most `c` time units. -/
def StepTimeLE (c : ℕ) : Prop := ∀ l a, A.stepTime l a ≤ c

/-- Each run on `n` inputs uses at most `c * n` time units. -/
def AmortizedTimeLE (c : ℕ) : Prop := ∀ l, A.totalTime l ≤ c * l.length

/-- During the run on `l`, the size of the state is at most `B`. -/
def PeakSpaceLE (l : List ι) (B : ℕ) : Prop := ∀ p, p <+: l → A.size (A.state p) ≤ B

variable {A}

/-- A bound on each step is an amortized bound. -/
theorem StepTimeLE.amortized (h : A.StepTimeLE c) : A.AmortizedTimeLE c := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [totalTime_concat, List.length_append, List.length_singleton, Nat.mul_succ]
    have := h l a
    omega

theorem PeakSpaceLE.of_prefix {l₁ l₂ : List ι} {B : ℕ} (hp : l₁ <+: l₂)
    (h : A.PeakSpaceLE l₂ B) : A.PeakSpaceLE l₁ B :=
  fun p hpre => h p (hpre.trans hp)

end OnlineAlg

/-! ### The checker of an algorithm -/

namespace OnlineAlg

variable {κ ν : Type} (A : OnlineAlg (Arrival κ ν) Bool)

/-- The online checker of an algorithm, without the costs. -/
def toChecker : OnlineChecker κ ν where
  State := A.State
  init := A.init
  step s a := (A.step s a).ret
  verdict := A.out

theorem toChecker_run (l : List (Arrival κ ν)) : A.toChecker.run l = A.state l :=
  (A.state_eq_foldl l).symm

theorem toChecker_verdictAfter (l : List (Arrival κ ν)) :
    A.toChecker.verdictAfter l = A.output l :=
  congrArg A.out (A.toChecker_run l)

end OnlineAlg

end IsolationMonitoring
