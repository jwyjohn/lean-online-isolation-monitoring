module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowCompact
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowLower

/-!
# Tight bit bounds for CC in keys, sessions and window size

The value limit equals the window size. Each key has at most that many versions.
The compact code and the subset lower bound give a factor of 33 and one extra bit.
`tightBits_keys` applies to the original window checker for every triple in the range.
`tightBits_triples` uses a single checker for all these triples. On each measured class,
`run_retaining` gives equality with the states of the corresponding window checker.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

/-- For `K ≥ 2` and `S ≥ 2 * d`, the subset count in bits lies between
one sixth and one half of `K * d * S`. -/
theorem subset_scale (K d S : ℕ) (hk : 2 ≤ K) (hs : 2 * d ≤ S) :
    K * d * S ≤ 6 * (d * (K / 2) * (S - d)) ∧
      2 * (d * (K / 2) * (S - d)) ≤ K * d * S := by
  constructor
  · calc
      _ ≤ 3 * (K / 2) * d * (2 * (S - d)) := Nat.mul_le_mul
        (Nat.mul_le_mul_right d (by omega)) (by omega)
      _ = _ := by ring
  · calc
      _ = 2 * (K / 2) * d * (S - d) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right d (by omega)) (Nat.sub_le _ _)

private theorem compact_le {K d S : ℕ} (hk : 2 ≤ K) (hs : 2 * d ≤ S)
    (hw : K / 2 * d ≤ S) :
    compactBits d K d S ≤ 33 * (d * (K / 2) * (S - d)) + 1 := by
  have hv : Nat.clog 2 (d + 1) ≤ d := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have bound (n : ℕ) (hr : Nat.clog 2 (d + 1) + (S + 2 * (K * d)) ≤ n * (S - d))
      (hc : n * K ≤ 33 * (K / 2)) :
      compactBits d K d S ≤ 33 * (d * (K / 2) * (S - d)) + 1 := by
    unfold compactBits
    apply Nat.add_le_add_right
    calc
      _ = (Nat.clog 2 (d + 1) + (S + 2 * (K * d))) * (K * d) := by ring
      _ ≤ n * (S - d) * (K * d) := Nat.mul_le_mul_right _ hr
      _ = n * K * (d * (S - d)) := by ring
      _ ≤ 33 * (K / 2) * (d * (S - d)) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  by_cases h : K ≤ 3
  · have := Nat.mul_le_mul_right d h
    exact bound 9 (by omega) (by omega)
  · have he := Nat.mul_le_mul_right d (show K ≤ 2 * (K / 2) + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at he
    exact bound 13 (by omega) (by omega)

/-- The bounds are tight in the key limit `K`, window size `d` and session limit `S`
together. Assume `K ≥ 2`, `d ≥ 2`, `2 * d ≤ S` and `(K / 2) * d ≤ S`.
On `Admissible.stale d` with `NamesBelow S K d`, the window checker uses at most
33 times the lower bound plus one bit. These constants do not depend on the triple.
The lower bound covers every checker correct for CC on all of `Admissible.stale d`. -/
theorem tightBits_keys (K d S : ℕ) (hk : 2 ≤ K) (hd : 2 ≤ d)
    (hs : 2 * d ≤ S) (hw : K / 2 * d ≤ S) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K d l)
      (33 * (d * (K / 2) * (S - d)) + 1) ∧
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K d l) (d * (K / 2) * (S - d)) :=
  ⟨(usesBits_compact d K S).mono_bits (compact_le hk hs hw),
    needsBits_subsets d K d S hd le_rfl hw⟩

/-- For fixed `d ≥ 2`, compare the window checker with each checker correct for CC
on `Admissible.stale d`. The classes bound the values by `d`. The factor 33 and
the additional bit work for all key and session limits in the stated range. -/
theorem tightBits_keys_fixed (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 * d ≤ p.2 ∧ p.1 / 2 * d ≤ p.2}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2 p.val.1 d l)
      (fun p => d * (p.val.1 / 2) * (p.val.2 - d)) 33 1 :=
  ⟨fun p => (tightBits_keys _ d _ p.property.1 hd p.property.2.1 p.property.2.2).1,
    fun p => (tightBits_keys _ d _ p.property.1 hd p.property.2.1 p.property.2.2).2⟩

/-- The range of triples for the uniform comparison. The value limit is `d`. -/
structure Limits where
  /-- The window size. -/
  d : ℕ
  /-- The key limit. -/
  K : ℕ
  /-- The session limit. -/
  S : ℕ
  /-- The probe needs two different values. -/
  hd : 2 ≤ d
  /-- There is at least one pair of keys. -/
  hk : 2 ≤ K
  /-- At least half the sessions can read each pair. -/
  hs : 2 * d ≤ S
  /-- Each writer has a session. -/
  hw : K / 2 * d ≤ S

/-- On each triple in `Limits`, the states of `retainingChecker` coincide with
those of `windowChecker d` on the stated class. The lower bound here covers each
checker correct for CC on all writer-first inputs. The factor 33 and the extra
bit are independent of the triple. `tightBits_keys` gives the lower bound also
for checkers that require `Admissible.stale d`. -/
theorem tightBits_triples :
    retainingChecker.TightBits .cc Admissible.writerFirst
      (fun (p : Limits) l => Admissible.stale p.d l ∧ NamesBelow p.S p.K p.d l)
      (fun p => p.d * (p.K / 2) * (p.S - p.d)) 33 1 := by
  constructor
  · intro p
    obtain ⟨enc, he⟩ := (tightBits_keys _ _ _ p.hk p.hd p.hs p.hw).1
    refine ⟨enc, fun l l' h h' => ?_⟩
    rw [run_retaining p.hd h.1 h.2, run_retaining p.hd h'.1 h'.2]
    exact he l l' h h'
  · intro p C hm
    exact (tightBits_keys _ _ _ p.hk p.hd p.hs p.hw).2 C (hm.mono fun _ h => h.1)

end IsolationMonitoring.Optimal.CC.Window
