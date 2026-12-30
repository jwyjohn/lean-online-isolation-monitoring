module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeGrowth
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSmall

/-!
# SI bit bounds for all depths

At depths zero and one the checker has one state. It uses value tags at depth two
and the SI front checker at larger depths. The selection depends only on the depth.

`monitors_tightBits_all` gives correctness on `Admissible.updateStale d`.
On `SI.Within d K V S` it bounds the bits in an injective code of the reached
states for `K ≥ 1`, `S ≥ 1` and `V ≥ 2`. The upper bound is 2160 times a lower
bound for every checker correct for SI on the full promise. The additive term
is zero. Theorem `growth_spec_all` gives bounds in terms of a single formula.
Both bounds are zero for `d ≤ 1`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker Staleness

/-- Use one state at depths zero and one. At greater depths use `rangeChecker`. -/
def allDepthChecker (d : ℕ) : OnlineChecker ℕ ℕ :=
  if d ≤ 1 then Staleness.unitChecker ℕ ℕ else rangeChecker d

/-- Extend the SI bit lower bound to depths zero and one by zero. -/
def allDepthLower (d K V S : ℕ) :=
  if d ≤ 1 then 0 else lowerBits d K V S

/-- Use zero at the two smallest depths and the sum of the path and name costs
at all other depths. -/
def allDepthGrowth (d K V S : ℕ) :=
  if d ≤ 1 then 0 else growth d K V S

/-- For every depth the selected checker monitors SI on `Admissible.updateStale d`.
Let `1 ≤ S`, `1 ≤ K` and `2 ≤ V`. On `SI.Within d K V S` its states have a code
of at most `2160 * allDepthLower d K V S` bits. Each checker correct for SI on
the full promise needs at least `allDepthLower d K V S` bits on that class. -/
theorem monitors_tightBits_all (d : ℕ) :
    (allDepthChecker d).Monitors .si (Admissible.updateStale d) ∧
      (allDepthChecker d).TightBits .si (Admissible.updateStale d)
        (fun p : SI.Within.RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1)
        (fun p => allDepthLower d p.val.2.1 p.val.2.2 p.val.1) 2160 0 := by
  by_cases hd : d ≤ 1
  · simp only [allDepthChecker, allDepthLower, ite_eq_left hd]
    exact ⟨OnlineChecker.monitors_unit .si hd, fun _ => OnlineChecker.usesBits_unit _,
      fun _ => (OnlineChecker.needsBits_small_iff .si hd).mpr rfl⟩
  · simp only [allDepthChecker, allDepthLower, ite_eq_right hd]
    exact monitors_tightBits d (Nat.lt_of_not_ge hd)

variable {d K V S : ℕ}

/-- For every depth, positive key and session limits and `V ≥ 2`, the growth
formula lies between the lower bound and 563 times that bound. -/
theorem growth_bounds_all (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    allDepthLower d K V S ≤ allDepthGrowth d K V S ∧
      allDepthGrowth d K V S ≤ 563 * allDepthLower d K V S := by
  by_cases hd : d ≤ 1
  · simp [allDepthLower, allDepthGrowth, hd]
  · simp only [allDepthLower, allDepthGrowth, ite_eq_right hd]
    exact growth_bounds (Nat.lt_of_not_ge hd) hk hs hv

/-- Assume positive key and session limits and `V ≥ 2`. At every depth the
selected checker monitors SI on `Admissible.updateStale d`. Its states on
`SI.Within d K V S` have a code of at most 2160 times the growth formula in bits.
Every checker correct for SI on the full promise needs at least the formula
divided by 563, rounded up, on this class. -/
theorem growth_spec_all (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    (allDepthChecker d).Monitors .si (Admissible.updateStale d) ∧
    (allDepthChecker d).UsesBits (SI.Within d K V S) (2160 * allDepthGrowth d K V S) ∧
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      ((allDepthGrowth d K V S + 562) / 563) := by
  by_cases hd : d ≤ 1
  · simp only [allDepthChecker, allDepthGrowth, ite_eq_left hd, Nat.mul_zero]
    exact ⟨OnlineChecker.monitors_unit .si hd, OnlineChecker.usesBits_unit _,
      (OnlineChecker.needsBits_small_iff .si hd).mpr rfl⟩
  · simp only [allDepthChecker, allDepthGrowth, ite_eq_right hd]
    exact growth_spec (Nat.lt_of_not_ge hd) hk hs hv

end IsolationMonitoring.SI.Front
