module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowValueCode
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowValueTags

/-!
# CC bounds from the window size to the number of source versions

Assume `3 ≤ K`, `2 ≤ d ≤ V ≤ (K / 3) * (d - 1)` and `2 * valueWriters d K V ≤ S`.
The compact code at depth `V` gives the upper bound in `tightBits_between`.
The lower bound has one independent choice for each value, target key and
available reader index. The factor is 66.

`valueTags_scale` compares the tag count with `K * min V (K * d) * S`.
For larger value limits the direct window code bounds the table size.
`usesBits_valueTags` separates this cost from the cost of the names.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

variable {d K V S : ℕ}

/-- For `d ≥ 2` and `K ≥ 3`, ten times the source count bounds `K * d`. -/
theorem depth_le_sources (hd : 2 ≤ d) (hk : 3 ≤ K) :
    K * d ≤ 10 * (K / 3 * (d - 1)) := by
  calc
    _ ≤ 5 * (K / 3) * (2 * (d - 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- For `K ≥ 3` and `2 ≤ d ≤ V`, the tag count is positive if the session
limit is at least twice the number of reserved writer indices. -/
theorem valueTags_pos (hd : 2 ≤ d) (hk : 3 ≤ K) (hv : d ≤ V)
    (hs : 2 * valueWriters d K V ≤ S) : 0 < valueTags d K V S := by
  have hm : 0 < K / 3 := by omega
  have ha := Nat.mul_pos hm (show 0 < d - 1 by omega)
  have hc : 0 < active d K V := lt_min (by omega) ha
  unfold valueTags
  unfold valueWriters Tags.reserve at hs ⊢
  exact Nat.mul_pos (Nat.mul_pos hc hm) (by omega)

/-- For `K ≥ 3`, `d ≥ 2` and at least twice the reserved writer count in session
indices, the tag count lies between one hundredth and one third of
`K * min V (K * d) * S`. -/
theorem valueTags_scale (d K V S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K)
    (hs : 2 * valueWriters d K V ≤ S) :
    K * min V (K * d) * S ≤ 100 * valueTags d K V S ∧
      3 * valueTags d K V S ≤ K * min V (K * d) * S := by
  have hx := depth_le_sources hd hk
  have hy : K / 3 * (d - 1) ≤ K * d := Nat.mul_le_mul (by omega) (by omega)
  unfold valueTags active
  constructor
  · calc
      _ ≤ 5 * (K / 3) * (10 * min V (K / 3 * (d - 1))) *
          (2 * (S - valueWriters d K V)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = _ := by ring
  · calc
      _ = 3 * (K / 3) * min V (K / 3 * (d - 1)) * (S - valueWriters d K V) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.sub_le _ _)

private theorem compact_le (hk : 3 ≤ K) (ha : V ≤ K / 3 * (d - 1))
    (hs : 2 * valueWriters d K V ≤ S) :
    compactBits V K V S ≤ 65 * valueTags d K V S + 1 := by
  have he : active d K V = V := min_eq_left ha
  let p := S - valueWriters d K V
  have hp : V * (K / 3) ≤ p := by
    unfold p valueWriters Tags.reserve at *
    rw [he] at hs ⊢
    omega
  have hk' : K * V ≤ 5 * (V * (K / 3)) := by
    calc
      _ ≤ 5 * (K / 3) * V := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hv : Nat.clog 2 (V + 1) ≤ p :=
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self).trans (ha.trans (by
      unfold p valueWriters Tags.reserve at *
      omega))
  have hrow : S + 2 * (K * V) ≤ 12 * p := by unfold p at *; omega
  unfold compactBits valueTags
  rw [he]
  apply Nat.add_le_add_right
  calc
    _ ≤ 5 * (V * (K / 3)) * p + 12 * p * (5 * (V * (K / 3))) :=
      Nat.add_le_add (Nat.mul_le_mul hk' hv) (Nat.mul_le_mul hrow hk')
    _ = 65 * (V * (K / 3) * p) := by ring

/-- For `K ≥ 3`, `2 ≤ d ≤ V ≤ (K / 3) * (d - 1)` and `S ≥ 2 * valueWriters d K V`,
the window checker uses at most 66 times the lower bound on admissible inputs
with `NamesBelow S K V`. Each checker correct for CC on all of `Admissible.stale d`
must meet that lower bound. The factor is independent of all four parameters. -/
theorem tightBits_between (d K V S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K) (hv : d ≤ V)
    (ha : V ≤ K / 3 * (d - 1)) (hs : 2 * valueWriters d K V ≤ S) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (66 * valueTags d K V S) ∧
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (valueTags d K V S) := by
  refine ⟨(usesBits_values d K V S hv).mono_bits ?_,
    needsBits_valueTags d K V S hd hv (by omega)⟩
  have := valueTags_pos hd hk hv hs
  exact (compact_le hk ha hs).trans (by omega)

/-- For `K ≥ 3`, `2 ≤ d ≤ V` and `S ≥ 2 * valueWriters d K V`, the window checker
uses at most 421 times the tag count plus the bits for the values in the window
on inputs in `Admissible.stale d` with `NamesBelow S K V`. -/
theorem usesBits_valueTags (d K V S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K) (hv : d ≤ V)
    (hs : 2 * valueWriters d K V ≤ S) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (421 * valueTags d K V S + K * d * Nat.clog 2 (V + 1)) := by
  rcases le_total V (K / 3 * (d - 1)) with ha | ha
  · exact (tightBits_between d K V S hd hk hv ha hs).1.mono_bits (by omega)
  have he : active d K V = K / 3 * (d - 1) := min_eq_right ha
  have h := depth_le_sources hd hk
  let p := S - valueWriters d K V
  have hp : 2 * (K / 3 * (d - 1)) ≤ p := by
    have hmul := Nat.mul_le_mul_left (K / 3 * (d - 1)) (show 1 ≤ K / 3 by omega)
    rw [Nat.mul_one] at hmul
    unfold p valueWriters Tags.reserve at *
    rw [he] at hs ⊢
    omega
  have hr : S + K * d ≤ 7 * p := by unfold p at *; omega
  have hrow : (S + K * d) * rowBits d K ≤ 420 * valueTags d K V S := by
    rw [rowBits, valueTags, he]
    calc
      _ ≤ 7 * p * (10 * (K / 3 * (d - 1)) * (6 * (K / 3))) :=
        Nat.mul_le_mul hr (Nat.mul_le_mul h (by omega))
      _ = 420 * (K / 3 * (d - 1) * (K / 3) * p) := by ring
  have := valueTags_pos hd hk hv hs
  apply (usesBits_code d K V S).mono_bits
  unfold bits
  omega

end IsolationMonitoring.Optimal.CC.Window
