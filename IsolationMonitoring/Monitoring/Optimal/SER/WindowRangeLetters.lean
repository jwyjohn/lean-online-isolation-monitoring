module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeLag
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeLetters

/-!
# The count of tables of letters from SI to SER

The rows of both tables satisfy SER. Thus `lag_probe` gives the test that
`SI.Front.Rows.bound` needs at each level from SI to SER. The count applies
on `SI.Within d K V S` to checkers correct on all of `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Staleness OnlineChecker
open IsolationMonitoring.Projection (Table Avoids)
open SI.Front.Rows

variable {I : Level} {q a K V S d : ℕ}
variable {x y : Table (Coord K q) a} {s : Finset (Coord K q)}

/-- With `q*(a+2) < V` and distinct letters at the selected coordinates,
the trace of both tables belongs to `SI.Within 1 K V 1` and satisfies SER. -/
theorem sat_letters (ha : Avoids s x y) (hv : q*(a+2) < V) :
    SI.Within 1 K V 1 (trace (both x s y)) ∧ ofTrace (trace (both x s y)) ⊨ .ser := by
  have h := within_one ha hv
  exact ⟨h,sat_of_fresh_one .ser h.1.1.1.1 h.1.2⟩

/-- Assume `q*(a+2) < V`, `2*q+1 ≤ d` and `1 ≤ S`. At each level from SI to SER,
each code of the states on `SI.Within d K V S` of a checker correct on all of
`Admissible.updateStale d` satisfies this bound on the number of tables. -/
theorem values_card (hi : Level.si ≤ I) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors I (Admissible.updateStale d))
    {b : ℕ} (hh : C.UsesBits (SI.Within d K V S) b)
    (hv : q*(a+2) < V) (hd : 2*q+1 ≤ d) (hs : 1 ≤ S) :
    (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b :=
  bound (lag_probe hi) C hc hh hv hd hs

end IsolationMonitoring.Optimal.SER.Window
