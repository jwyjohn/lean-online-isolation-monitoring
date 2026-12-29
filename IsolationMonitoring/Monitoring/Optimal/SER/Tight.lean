module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Optimal.SER.Bits
public import Mathlib.Tactic.Linarith

/-!
# Tight bit bounds for Serializability

`tightBits` and `tightBits_noBlindOverwrite` combine the code for the port checker
with the lower bound for all correct checkers. Each input class limits the names and
the number of versions. It permits any number of arrivals.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open Admissible

theorem bits_le (n : ℕ) : 5 * n ^ 2 + 1 ≤ 24 * (n / 2) ^ 2 + 30 := by
  have h : n ≤ 2 * (n / 2) + 1 := by omega
  generalize n / 2 = m at h
  have h₁ : 5 * n ^ 2 + 1 ≤ 5 * (2 * m + 1) ^ 2 + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) _
  refine h₁.trans ?_
  rcases Nat.lt_or_ge m 3 with hm | hm
  · have hc : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> norm_num
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    nlinarith [Nat.zero_le (j ^ 2), Nat.zero_le j]

/-- On `resolvedUpdate`, the checker uses a quadratic number of bits on `SmallNL n`.
Each correct checker needs at least `(n / 2) ^ 2` bits on this class. -/
theorem tightBits :
    serChecker.TightBits .ser resolvedUpdate SmallNL (fun n => (n / 2) ^ 2) 24 30 :=
  ⟨fun n => (usesBits n).mono_bits (bits_le n),
    LowerBound.needsBits_resolvedUpdate (Level.le_ser .cc)⟩

/-- The quadratic bounds also hold for checkers on `noBlindOverwrite` and the classes
`Small n`. -/
theorem tightBits_noBlindOverwrite :
    serChecker.TightBits .ser noBlindOverwrite Small (fun n => (n / 2) ^ 2) 24 30 :=
  ⟨fun n => (usesBits_noBlindOverwrite n).mono_bits (bits_le n),
    LowerBound.needsBits_noBlindOverwrite (Level.le_ser .cc)⟩

end IsolationMonitoring.Optimal.SER
