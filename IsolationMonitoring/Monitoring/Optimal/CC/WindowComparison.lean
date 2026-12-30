module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSingle
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOptimal
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllExtended
public import IsolationMonitoring.Monitoring.Optimal.Comparison

/-!
# Direct comparisons for the window checkers

`query_guarantees_withinFactor` combines correctness, relative exactness and a
factor comparison for the CC query checker on every name limit.
`withinFactor_all` and `withinFactor_extended` give direct comparisons for the
CC window checker on its all-limit families.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

variable {d K V S b : ℕ} {C : OnlineChecker ℕ ℕ}

/-- At every depth the CC query checker monitors `Admissible.stale d`, is
relatively exact there, and uses at most `135 * b + 1` bits on each class
`All.Within d K V S` when any correct checker uses `b` bits on that class. -/
theorem query_guarantees_withinFactor (d : ℕ) :
    (queryChecker d).Monitors .cc (Admissible.stale d) ∧
      (queryChecker d).ExactRel .cc (Admissible.stale d) (Admissible.stale d) ∧
      (queryChecker d).WithinFactor .cc (Admissible.stale d)
        (fun p : ℕ × ℕ × ℕ => All.Within d p.1 p.2.1 p.2.2) 135 1 := by
  refine ⟨monitors_query d, exactRel_query d, ?_⟩
  intro p D hm b hb
  obtain h := usesBits_query_all (d := d) (K := p.1) (V := p.2.1) (S := p.2.2) hm hb
  exact h.mono_bits (by split <;> omega)

end IsolationMonitoring.Optimal.CC.Window

namespace IsolationMonitoring.Optimal.CC.Window.All

open OnlineChecker

/-- The CC window checker compares directly with every checker that monitors
CC on `Admissible.stale d`, on the `Limits d` family. -/
theorem withinFactor_all (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).WithinFactor .cc (Admissible.stale d)
      (fun p : Limits d => Within d p.val.2.1 p.val.2.2 p.val.1) 450000 0 :=
  (monitors_tightBits d hd).2.withinFactor

/-- The CC window checker compares directly with every checker that monitors
CC on `Admissible.stale d`, on its `ExtendedLimits d` family. -/
theorem withinFactor_extended (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).WithinFactor .cc (Admissible.stale d)
      (fun p : ExtendedLimits d => Within d p.val.2.1 p.val.2.2 p.val.1) 450000 0 :=
  (monitors_extended d hd).2.withinFactor

end IsolationMonitoring.Optimal.CC.Window.All

