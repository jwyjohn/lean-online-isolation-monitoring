module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Optimal.SER.Bits
public import Mathlib.Tactic.Linarith

/-!
# Tight bit bounds for Serializability

`tightBits` and `tightBits_noBlindOverwrite` combine the code for the port checker
with the lower bound for each checker correct on the full promise. Each input class
limits the names and the number of versions. For positive `n`, each class permits
any number of arrivals.

The state consists of three finite sets on acceptance and `none` on rejection.
A bound of `b` bits gives an injective code for the states that the checker reaches
on a class. Thus it reaches at most `2 ^ b` states on that class.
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

/-- On `SmallNL n`, the port checker has a code of `24 * (n / 2) ^ 2 + 30` bits.
Each checker correct on `resolvedUpdate` needs at least `(n / 2) ^ 2` bits on this class. -/
theorem tightBits :
    serChecker.TightBits .ser resolvedUpdate SmallNL (fun n => (n / 2) ^ 2) 24 30 :=
  ⟨fun n => (usesBits n).mono_bits (bits_le n),
    LowerBound.needsBits_resolvedUpdate (Level.le_ser .cc)⟩

/-- On `Small n`, the port checker has a code of `24 * (n / 2) ^ 2 + 30` bits.
Each checker correct on `noBlindOverwrite` needs at least `(n / 2) ^ 2` bits on this class. -/
theorem tightBits_noBlindOverwrite :
    serChecker.TightBits .ser noBlindOverwrite Small (fun n => (n / 2) ^ 2) 24 30 :=
  ⟨fun n => (usesBits_noBlindOverwrite n).mono_bits (bits_le n),
    LowerBound.needsBits_noBlindOverwrite (Level.le_ser .cc)⟩

end IsolationMonitoring.Optimal.SER
