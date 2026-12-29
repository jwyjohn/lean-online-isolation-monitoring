module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowBits
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontTight

/-!
# Bit bounds for the SER window checker with limits on keys and sessions

Fix `d`, `M` and `V`. The bounds count bits for codes of states on `SI.Within d K V S`.
Each lower bound applies to every SER checker correct on `Admissible.updateStale d`.
The session limit `S` and the key limit `K` vary together. A fixed limit `M` bounds `K`.
The additive term is `extraBits d M V` in all three comparisons.

* `tightBits_keys` gives factor two when `d ≤ 3`, `d ≤ V` and `K ≤ S`.
* `tightBits_rounds` gives factor two when `d ≤ V` and `(K - 1) * (S - 1) ≤ K * (d / 2)`.
  For `K ≥ 2`, this also gives `S ≤ 1 + (K * (d / 2)) / (K - 1)`.
* `tightBits_subsets` gives factor `Nat.clog 2 d` when `2 ≤ d`, `2 ≤ V` and `K ≤ S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open SI.Front (Limits)

private theorem extraBits_mono {K M : ℕ} (d V : ℕ) (h : K ≤ M) :
    extraBits d K V ≤ extraBits d M V := by
  have hk := Nat.mul_le_mul_right d h
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hk)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_left (Nat.add_le_add hk h) 1) h))) 1

private theorem keys_bound {K M : ℕ} (d V S : ℕ) (hk : K ≤ M) :
    (checker d).UsesBits (SI.Within d K V S)
      (2 * (K * ((S - 1) * Nat.log 2 d)) + extraBits d M V) := by
  apply (usesBits d K V S).mono_bits
  rw [← Nat.mul_assoc 2]
  exact (bits_le d K V S).trans (Nat.add_le_add_left (extraBits_mono d V hk) _)

/-- Assume `d ≤ 3` and `d ≤ V`. For `K ≤ S` and `K ≤ M`, the lower bound for SER is
`K * ((S - 1) * Nat.log 2 d)` bits on `SI.Within d K V S`. The window checker uses at most
twice this bound plus `extraBits d M V` bits. -/
theorem tightBits_keys (d M V : ℕ) (hd : d ≤ 3) (hv : d ≤ V) :
    (checker d).TightBits .ser (Admissible.updateStale d)
      (fun p : Limits M => SI.Within d p.val.2 V p.val.1)
      (fun p => p.val.2 * ((p.val.1 - 1) * Nat.log 2 d)) 2 (extraBits d M V) :=
  ⟨fun p => keys_bound d V _ p.property.2,
    fun p => LowerBound.needsBits_updateStale_keys (Level.le_ser .cc) hd p.property.1 hv⟩

/-- Assume `d ≤ V`, `K ≤ M` and `(K - 1) * (S - 1) ≤ K * (d / 2)`.
The lower bound for SER is `K * ((S - 1) * Nat.log 2 d)` bits on `SI.Within d K V S`.
The window checker uses at most twice this bound plus `extraBits d M V` bits. -/
theorem tightBits_rounds (d M V : ℕ) (hv : d ≤ V) :
    (checker d).TightBits .ser (Admissible.updateStale d)
      (fun p : {p : ℕ × ℕ // (p.2 - 1) * (p.1 - 1) ≤ p.2 * (d / 2) ∧ p.2 ≤ M} =>
        SI.Within d p.val.2 V p.val.1)
      (fun p => p.val.2 * ((p.val.1 - 1) * Nat.log 2 d)) 2 (extraBits d M V) :=
  ⟨fun p => keys_bound d V _ p.property.2,
    fun p => LowerBound.needsBits_keys (Level.le_ser .cc) hv p.property.1⟩

private theorem subsets_bound {K M : ℕ} (d V S : ℕ) (hk : K ≤ M) :
    (checker d).UsesBits (SI.Within d K V S)
      (Nat.clog 2 d * (K * (S - 1)) + extraBits d M V) := by
  apply (usesBits d K V S).mono_bits
  refine le_trans ?_ (Nat.add_le_add_left (extraBits_mono d V hk) _)
  calc
    _ ≤ bits d K V (S - 1 + 1) := by
      have hs : S ≤ S - 1 + 1 := by omega
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hs _))) _) _
    _ = _ := by unfold extraBits bits; ring

/-- Assume `2 ≤ d` and `2 ≤ V`. For `K ≤ S` and `K ≤ M`, the lower bound for SER is
`K * (S - 1)` bits on `SI.Within d K V S`. The window checker uses at most `Nat.clog 2 d`
times this bound plus `extraBits d M V` bits. -/
theorem tightBits_subsets (d M V : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V) :
    (checker d).TightBits .ser (Admissible.updateStale d)
      (fun p : Limits M => SI.Within d p.val.2 V p.val.1)
      (fun p => p.val.2 * (p.val.1 - 1)) (Nat.clog 2 d) (extraBits d M V) :=
  ⟨fun p => subsets_bound d V _ p.property.2,
    fun p => LowerBound.needsBits_subsets (Level.le_ser .cc) hd p.property.1 hv⟩

end IsolationMonitoring.Optimal.SER.Window
