module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairTight
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeTight

/-!
# A checker with tight bit bounds at every depth of at least two

At depth two use the checker with value tags. At larger depths use the SI front
checker. The checker depends only on the depth. The code of its reached states
can depend on the key, value and session limits.

`monitors_tightBits` gives correctness on all of `Admissible.updateStale d`.
It gives a lower bound for every checker correct on this promise and an upper
bound within factor 2160. Both bounds count bits on `SI.Within d K V S` for
every positive key and session limit and every value limit of at least two.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

/-- At depth two store a bit test per full window. At other depths keep the values. -/
def rangeChecker (d : ℕ) : OnlineChecker ℕ ℕ :=
  if d = 2 then Pair.pairChecker else checker ℕ ℕ d

/-- For `2 ≤ V`, the value bound uses tags at depth two and letters at greater depths.
At depth `min d V`, take its maximum with `fewBits` for `S ≤ K` or `jointBits` for `K < S`.
The latter includes the session bound. -/
def lowerBits (d K V S : ℕ) :=
  if d = 2 then Pair.lowerBits K V S else frontLower d K V S

/-- For every `d ≥ 2`, the selected checker is correct for SI on `Admissible.updateStale d`.
For `1 ≤ S`, `1 ≤ K` and `2 ≤ V` it has a code of at most `2160 * lowerBits d K V S` bits
on `SI.Within d K V S`. Every checker correct for SI on the full promise needs at least
`lowerBits d K V S` bits on that class. -/
theorem monitors_tightBits (d : ℕ) (hd : 2 ≤ d) :
    (rangeChecker d).Monitors .si (Admissible.updateStale d) ∧
      (rangeChecker d).TightBits .si (Admissible.updateStale d)
        (fun p : SI.Within.RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1)
        (fun p => lowerBits d p.val.2.1 p.val.2.2 p.val.1) 2160 0 := by
  rcases eq_or_lt_of_le hd with rfl | h
  · simp only [rangeChecker,lowerBits,ite_true]
    refine ⟨Pair.monitors,fun p => (Pair.tightBits_pair.1 p).mono_bits ?_,Pair.tightBits_pair.2⟩
    exact Nat.mul_le_mul_right _ (show 1880 ≤ 2160 by decide)
  · simp only [rangeChecker,lowerBits,ite_eq_right h.ne']
    exact ⟨monitors_updateStale d,tightBits_all d h⟩

end IsolationMonitoring.SI.Front
