module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Cost models

The framework measures time with the monad `TimeM ℕ` of CSLib. A computation in this monad has a
result (`ret`) and a number of time units (`time`). The function `TimeM.tick c` uses `c` time
units. The cost model is abstract: the author of an algorithm selects the operations that use
time. A concrete machine can be connected later.

## Main definitions

* `foldlT f s l`: run the step function `f` with costs through the list `l`, from the state `s`.

## Main statements

* `foldlT_ret`: the result is the fold of the results of the steps.
* `foldlT_time_append`: the time of a run on `l₁ ++ l₂` is the sum of the times of the two
  parts.
* `foldlT_time_le`: if each step uses at most `c` time units, the run uses at most
  `c * l.length` time units.
-/

@[expose] public section

namespace IsolationMonitoring

open Cslib.Algorithms.Lean

variable {σ ι : Type} {f : σ → ι → TimeM ℕ σ} {s : σ} {a : ι} {l l₁ l₂ : List ι}

/-- Run a step function with costs through a list of inputs. -/
def foldlT (f : σ → ι → TimeM ℕ σ) : σ → List ι → TimeM ℕ σ
  | s, [] => pure s
  | s, a :: l => f s a >>= fun s' => foldlT f s' l

@[simp] theorem foldlT_nil : foldlT f s [] = pure s := rfl

@[simp] theorem foldlT_cons : foldlT f s (a :: l) = f s a >>= fun s' => foldlT f s' l := rfl

/-- The result of a run is the fold of the results of the steps. -/
theorem foldlT_ret (f : σ → ι → TimeM ℕ σ) (s : σ) (l : List ι) :
    (foldlT f s l).ret = l.foldl (fun s a => (f s a).ret) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem foldlT_append (f : σ → ι → TimeM ℕ σ) (s : σ) (l₁ l₂ : List ι) :
    foldlT f s (l₁ ++ l₂) = foldlT f s l₁ >>= fun s' => foldlT f s' l₂ := by
  induction l₁ generalizing s with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The time of a run on `l₁ ++ l₂` is the sum of the times of the two parts. -/
theorem foldlT_time_append (f : σ → ι → TimeM ℕ σ) (s : σ) (l₁ l₂ : List ι) :
    (foldlT f s (l₁ ++ l₂)).time =
      (foldlT f s l₁).time + (foldlT f (foldlT f s l₁).ret l₂).time := by
  rw [foldlT_append]
  simp

/-- If each step uses at most `c` time units, the run uses at most `c * l.length` time units. -/
theorem foldlT_time_le (c : ℕ) (h : ∀ s a, (f s a).time ≤ c) (s : σ) (l : List ι) :
    (foldlT f s l).time ≤ c * l.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    simp only [foldlT_cons, TimeM.time_bind, List.length_cons]
    have h₁ := h s a
    have h₂ := ih (f s a).ret
    rw [Nat.mul_succ]
    omega

end IsolationMonitoring
