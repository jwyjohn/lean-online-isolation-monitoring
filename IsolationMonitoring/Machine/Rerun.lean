module

public import IsolationMonitoring.Machine.OnlineAlg

/-!
# The rerun baseline

The simplest online algorithm keeps all inputs and runs an offline algorithm again after each
input. Each better online algorithm must be compared with this baseline.

## Main definitions

* `OfflineAlg α β`: an offline algorithm with a time cost.
* `OfflineAlg.rerun F`: the online algorithm that runs `F` on all inputs after each input.

## Main statements

* `OfflineAlg.rerun_output`: the output of the rerun algorithm is the output of `F`.
* `OfflineAlg.rerun_totalTime`: the total time of the rerun algorithm is the sum of the times of
  `F` on all non-empty prefixes of the input.
-/

@[expose] public section

namespace IsolationMonitoring

open Cslib.Algorithms.Lean

/-- An offline algorithm with a time cost. -/
abbrev OfflineAlg (α β : Type) := α → TimeM ℕ β

namespace OfflineAlg

variable {ι ο : Type} (F : OfflineAlg (List ι) ο)

/-- Keep all inputs. After each input, run the offline algorithm on all inputs. -/
def rerun : OnlineAlg ι ο where
  State := List ι × ο
  init := ([], (F []).ret)
  step s a := F (s.1 ++ [a]) >>= fun o => pure (s.1 ++ [a], o)
  out s := s.2
  size s := s.1.length

theorem rerun_state (l : List ι) : F.rerun.state l = (l, (F l).ret) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [OnlineAlg.state_concat, ih]
    simp [rerun]

/-- The output of the rerun algorithm is the output of the offline algorithm. -/
theorem rerun_output (l : List ι) : F.rerun.output l = (F l).ret := by
  rw [OnlineAlg.output, rerun_state]
  rfl

theorem rerun_stepTime (l : List ι) (a : ι) : F.rerun.stepTime l a = (F (l ++ [a])).time := by
  rw [OnlineAlg.stepTime, rerun_state]
  simp [rerun]

/--
The total time of the rerun algorithm is the sum of the times of the offline algorithm on all
non-empty prefixes of the input.
-/
theorem rerun_totalTime (l : List ι) :
    F.rerun.totalTime l = ((List.range l.length).map fun i => (F (l.take (i + 1))).time).sum := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [OnlineAlg.totalTime_concat, ih, rerun_stepTime, List.length_append,
      List.length_singleton, List.range_succ, List.map_append, List.sum_append]
    have h₁ : (List.range l.length).map (fun i => (F ((l ++ [a]).take (i + 1))).time) =
        (List.range l.length).map (fun i => (F (l.take (i + 1))).time) := by
      refine List.map_congr_left fun i hi => ?_
      rw [List.take_append_of_le_length (by have := List.mem_range.mp hi; omega)]
    have h₂ : (l ++ [a]).take (l.length + 1) = l ++ [a] := List.take_of_length_le (by simp)
    simp [h₁, h₂]

end OfflineAlg

end IsolationMonitoring
