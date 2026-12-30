module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGrowth
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactLabels

/-!
# A comparison with every correct CC checker

On `All.Within d K V S`, the ordered windows suffice as labels.
`usesBits_query_window` gives an additive term of `K * min d V * Nat.clog 2 (V + 1)`
bits at all limits. The continuation can use names outside the limits.

For `d,V ≥ 2` and positive `K,S`, the labels cost at most 134 times the joint
lower bound. Thus `usesBits_query_factor` gives a factor of 135.
The comparison uses any code of any checker correct for CC on all of
`Admissible.stale d`. It counts reached states and does not bound the size
of the response tree, the time or the work space of a step.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

variable {d K V S b M : ℕ} {C : OnlineChecker ℕ ℕ}

/-- For `d,V ≥ 2` and positive `K,S`, every code of `b` bits on `All.Within d K V S`
for a checker correct for CC on all of `Admissible.stale d` satisfies
`Query.windowBits d K V ≤ 134 * b`. -/
theorem windowBits_le {C : OnlineChecker ℕ ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S)
    (hm : C.Monitors .cc (Admissible.stale d)) (hb : C.UsesBits (All.Within d K V S) b) :
    Query.windowBits d K V ≤ 134 * b :=
  (All.costs (le_min hd hv) hk hs).1.trans
    (Nat.mul_le_mul_left 134 (All.needsBits_lower hd hk hs hv C hm b hb))

/-- At any depth and name limits, suppose `C` monitors CC on all of `Admissible.stale d`.
If `C` uses `b` bits on `All.Within d K V S`, the query checker uses at most
`Query.windowBits d K V + b` bits there. -/
theorem usesBits_query_window (hm : C.Monitors .cc (Admissible.stale d))
    (hb : C.UsesBits (All.Within d K V S) b) :
    (queryChecker d).UsesBits (All.Within d K V S) (Query.windowBits d K V + b) := by
  obtain ⟨φ, hf⟩ := Query.window_labels d K V S
  refine usesBits_add_of_labels φ ?_ hm hb
  intro l r hl hr he hne
  exact by_contra fun hn =>
    hne ((run_query_eq_iff_of_window hl.1 hr.1 (hf l r hl hr he)).mpr hn)

/-- Assume `d,V ≥ 2`, positive `K,S` and a cost of ordered windows at most `M` times
`All.lowerBits d K V S`. On `All.Within d K V S`, a code of `b` bits for any checker
correct for CC on all of `Admissible.stale d` gives `(M + 1) * b` bits for the query checker. -/
theorem usesBits_query_window_factor (hd : 2 ≤ d) (hk : 1 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S)
    (hle : Query.windowBits d K V ≤ M * All.lowerBits d K V S)
    (hm : C.Monitors .cc (Admissible.stale d)) (hb : C.UsesBits (All.Within d K V S) b) :
    (queryChecker d).UsesBits (All.Within d K V S) ((M + 1) * b) := by
  have h := All.needsBits_lower hd hk hs hv C hm b hb
  rw [Nat.succ_mul]
  exact (usesBits_query_window hm hb).mono_bits
    (Nat.add_le_add_right (hle.trans (Nat.mul_le_mul_left M h)) b)

/-- For `d,V ≥ 2` and positive `K,S`, suppose `C` monitors CC on all of
`Admissible.stale d` and uses `b` bits on `All.Within d K V S`.
The query checker uses at most `135 * b` bits on that class. -/
theorem usesBits_query_factor (hd : 2 ≤ d) (hk : 1 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S)
    (hm : C.Monitors .cc (Admissible.stale d)) (hb : C.UsesBits (All.Within d K V S) b) :
    (queryChecker d).UsesBits (All.Within d K V S) (135 * b) :=
  usesBits_query_window_factor (M := 134) hd hk hv hs (All.costs (le_min hd hv) hk hs).1 hm hb

end IsolationMonitoring.Optimal.CC.Window
