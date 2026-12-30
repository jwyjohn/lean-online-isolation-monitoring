module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowValueNames
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowValueRange

/-!
# CC window bounds for all value limits at least the window size

Take `K ≥ 3`, `2 ≤ d ≤ V` and `S ≥ 2 * valueWriters d K V`.
The tag count controls the table size. For very large `V`, the names of the
live versions can cost more than the table. Two rounds of writes give a lower
bound for this cost. The maximum of the two lower bounds is `valueBits`.
`valueBits_eq_tags` gives a range where the tag count alone suffices.
Fix `d ≥ 2`, `K ≥ 3` and `S ≥ 2 * tagWriters d K`. Then
`exists_needsBits_values` shows that the bit count grows without bound with
the value limit.

`tightBits_values` and `tightBits_values_fixed` have factor 521 and no additive
term. They compare the window checker with each checker correct for CC on all
of `Admissible.stale d`. The codes cover the admissible inputs with names below
`S`, `K` and `V`. The factor is independent of all four parameters.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

variable {d K V S b : ℕ} {C : OnlineChecker ℕ ℕ}

private theorem room {p t : ℕ} (hp : p < 2 ^ t) (hv : 0 < V) (ht : t = Nat.log 2 V / 5) :
    p * ((2 ^ t) ^ 4 + 1) ≤ V := by
  have h : p ≤ (2 ^ t) ^ 4 := hp.le.trans (by
    simpa using Nat.pow_le_pow_right (Nat.two_pow_pos t) (show 1 ≤ 4 by decide))
  calc
    _ = p * (2 ^ t) ^ 4 + p := by ring
    _ ≤ p * (2 ^ t) ^ 4 + (2 ^ t) ^ 4 := Nat.add_le_add_left h _
    _ = (p + 1) * (2 ^ t) ^ 4 := by ring
    _ ≤ 2 ^ t * (2 ^ t) ^ 4 := Nat.mul_le_mul_right _ hp
    _ = 2 ^ (t * 5) := by rw [pow_mul]; ring
    _ ≤ V := Nat.pow_le_of_le_log hv.ne' (by omega)

private theorem names_large (hd : 2 ≤ d) (hk : 3 ≤ K) (hv : d ≤ V)
    (hs : 4 * (K / 3 * (d - 1)) ≤ S)
    (hm : C.Monitors .cc (Admissible.stale d))
    (hb : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b)
    (ht : K * S < Nat.clog 2 (V + 1)) :
    K * d * Nat.clog 2 (V + 1) ≤ 90 * b := by
  let k := 2 * (K / 2)
  let p := d / 2
  let q := K / 2 * p
  let t := Nat.log 2 V / 5
  have hk' : k ≤ K := by unfold k; omega
  have hp : p < k * p :=
    lt_of_lt_of_le (show p < 2 * p by unfold p; omega)
      (Nat.mul_le_mul_right _ (show 2 ≤ k by unfold k; omega))
  have hn : k * p ≤ S := by
    calc
      _ ≤ 4 * (K / 3) * (d - 1) := Nat.mul_le_mul (by unfold k; omega) (by unfold p; omega)
      _ = 4 * (K / 3 * (d - 1)) := by ring
      _ ≤ S := hs
  have hlog : Nat.clog 2 (V + 1) ≤ Nat.log 2 V + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two V)
  have hs' : S ≤ 2 * t := by
    have hks := Nat.mul_le_mul_right S hk
    have ha := Nat.mul_pos (show 0 < K / 3 by omega) (show 0 < d - 1 by omega)
    unfold t
    omega
  have hB : k * p ≤ 2 ^ t := (hn.trans hs').trans (by
    cases t with
    | zero => simp
    | succ u =>
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
  have he : k * p = 2 * q := by unfold k q; ring
  have hc := ValueCount.needsBits_rounds he hB (Nat.two_pow_pos t)
    (show 2 * p ≤ d by unfold p; omega) hn (room (hp.trans_le hB) (by omega : 0 < V) rfl)
    hm (hb.mono fun _ h => ⟨h.1, h.2.mono le_rfl hk' le_rfl⟩)
  rw [← pow_mul] at hc
  have hq := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hc
  have ht' : 0 < t := by omega
  have hkd : K * d ≤ 9 * q := by
    calc
      _ ≤ 3 * (K / 2) * (3 * p) := Nat.mul_le_mul (by omega) (by unfold p; omega)
      _ = _ := by unfold q; ring
  calc
    _ ≤ 9 * q * (10 * t) := Nat.mul_le_mul hkd (by unfold t at *; omega)
    _ = 90 * (t * q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hq

private theorem names_le_tags (hd : 2 ≤ d) (hk : 3 ≤ K)
    (hs : 2 * valueWriters d K V ≤ S) (h : V ≤ K * d ∨ Nat.clog 2 (V + 1) ≤ K * S) :
    K * d * Nat.clog 2 (V + 1) ≤ 100 * valueTags d K V S := by
  apply le_trans _ (valueTags_scale d K V S hd hk hs).1
  rcases le_or_gt V (K * d) with ha | ha
  · have hds : d ≤ S := by
      have hmul : d - 1 ≤ K / 3 * (d - 1) := by
        simpa using Nat.mul_le_mul_right (d - 1) (show 1 ≤ K / 3 by omega)
      unfold valueWriters Tags.reserve at hs
      omega
    rw [min_eq_left ha]
    calc
      _ ≤ K * S * V := Nat.mul_le_mul (Nat.mul_le_mul_left _ hds)
        (Nat.clog_le_of_le_pow Nat.lt_two_pow_self)
      _ = _ := by ring
  rw [min_eq_right ha.le]
  exact (Nat.mul_le_mul_left (K * d) (h.resolve_left ha.not_ge)).trans_eq (by ring)

/-- Suppose `K ≥ 3`, `2 ≤ d ≤ V` and `S ≥ 2 * valueWriters d K V`. For each checker
correct for CC on all of `Admissible.stale d`, the cost of the window names is
at most 100 times any bit bound on admissible inputs with `NamesBelow S K V`. -/
theorem names_le_bits (hd : 2 ≤ d) (hk : 3 ≤ K) (hv : d ≤ V)
    (hs : 2 * valueWriters d K V ≤ S) (hm : C.Monitors .cc (Admissible.stale d))
    (hb : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    K * d * Nat.clog 2 (V + 1) ≤ 100 * b := by
  by_cases h : V ≤ K * d ∨ Nat.clog 2 (V + 1) ≤ K * S
  · exact (names_le_tags hd hk hs h).trans (Nat.mul_le_mul_left _
      (needsBits_valueTags d K V S hd hv (by omega) C hm b hb))
  simp only [not_or, not_le] at h
  have ha : K / 3 * (d - 1) ≤ V :=
    (Nat.mul_le_mul (show K / 3 ≤ K by omega) (Nat.sub_le d 1)).trans h.1.le
  have hw : 4 * (K / 3 * (d - 1)) ≤ S := by
    have hmul := Nat.mul_le_mul_left (K / 3 * (d - 1)) (show 1 ≤ K / 3 by omega)
    rw [Nat.mul_one] at hmul
    unfold valueWriters Tags.reserve active at hs
    rw [min_eq_right ha] at hs
    omega
  exact (names_large hd hk hv hw hm hb h.2).trans (by omega)

/-- The larger of the tag count and one hundredth of the name cost, rounded up. -/
def valueBits (d K V S : ℕ) :=
  max (valueTags d K V S) ((K * d * Nat.clog 2 (V + 1) + 99) / 100)

/-- For `K ≥ 3`, `d ≥ 2` and `S ≥ 2 * valueWriters d K V`, `valueBits` equals
the tag count if `V ≤ K * d` or the code of one optional value fits in `K * S` bits. -/
theorem valueBits_eq_tags (hd : 2 ≤ d) (hk : 3 ≤ K) (hs : 2 * valueWriters d K V ≤ S)
    (h : V ≤ K * d ∨ Nat.clog 2 (V + 1) ≤ K * S) :
    valueBits d K V S = valueTags d K V S := by
  have := names_le_tags hd hk hs h
  exact max_eq_left (by omega)

/-- For `K ≥ 3`, `d ≥ 2` and `S ≥ 2 * tagWriters d K`, suppose all sources can
send signals and one optional value fits in `K * S` bits. Then `valueBits`
equals the tag count with all links. -/
theorem valueBits_eq_tagBits (hd : 2 ≤ d) (hk : 3 ≤ K) (hs : 2 * tagWriters d K ≤ S)
    (ha : K / 3 * (d - 1) ≤ V) (hv : Nat.clog 2 (V + 1) ≤ K * S) :
    valueBits d K V S = tagBits d K S := by
  have hw : valueWriters d K V = tagWriters d K := by
    unfold valueWriters active
    rw [min_eq_right ha]
    rfl
  rw [valueBits_eq_tags hd hk (by rwa [hw]) (.inr hv), valueTags, hw, active, min_eq_right ha]
  rfl

/-- The sum of the table cost up to a constant factor and the name cost.
The comparison in `valueBits_scale` specifies the limits on the parameters. -/
def valueRate (d K V S : ℕ) :=
  K * min V (K * d) * S + K * d * Nat.clog 2 (V + 1)

/-- For `K ≥ 3`, `d ≥ 2` and `S ≥ 2 * valueWriters d K V`, the closed formula
`valueRate` is between `valueBits` and 200 times `valueBits`. -/
theorem valueBits_scale (d K V S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K)
    (hs : 2 * valueWriters d K V ≤ S) :
    valueBits d K V S ≤ valueRate d K V S ∧ valueRate d K V S ≤ 200 * valueBits d K V S := by
  obtain ⟨hl, hu⟩ := valueTags_scale d K V S hd hk hs
  unfold valueRate valueBits
  omega

/-- For `K ≥ 3`, `2 ≤ d ≤ V` and `S ≥ 2 * valueWriters d K V`, each checker correct
for CC on all of `Admissible.stale d` needs at least `valueBits d K V S` bits on
the admissible inputs with `NamesBelow S K V`. -/
theorem needsBits_values (d K V S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K) (hv : d ≤ V)
    (hs : 2 * valueWriters d K V ≤ S) :
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (valueBits d K V S) := by
  intro C hm b hb
  have hn := names_le_bits hd hk hv hs hm hb
  exact max_le (needsBits_valueTags d K V S hd hv (by omega) C hm b hb) (by omega)

/-- For `K ≥ 3`, `2 ≤ d ≤ V` and `S ≥ 2 * valueWriters d K V`, the window checker
uses at most 521 times the lower bound on the admissible inputs with
`NamesBelow S K V`. Each checker correct for CC on all of `Admissible.stale d`
must meet that lower bound. The factor is independent of all four parameters. -/
theorem tightBits_values (d K V S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K) (hv : d ≤ V)
    (hs : 2 * valueWriters d K V ≤ S) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (521 * valueBits d K V S) ∧
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (valueBits d K V S) := by
  refine ⟨(usesBits_valueTags d K V S hd hk hv hs).mono_bits ?_,
    needsBits_values d K V S hd hk hv hs⟩
  unfold valueBits
  omega

/-- Limits with at least three keys, at least `d` values and at least twice
the reserved writer count in session indices. -/
structure ValueLimits (d : ℕ) where
  K : ℕ
  V : ℕ
  S : ℕ
  hk : 3 ≤ K
  hv : d ≤ V
  hs : 2 * valueWriters d K V ≤ S

/-- For fixed `d ≥ 2`, use all triples in `ValueLimits d`. The window checker
is tight on the admissible inputs within each triple of name limits. The
comparison covers each checker correct for CC on all of `Admissible.stale d`.
The factor 521 and the additive term zero are independent of `d`, `K`, `V` and `S`. -/
theorem tightBits_values_fixed (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : ValueLimits d) l => Admissible.stale d l ∧ NamesBelow p.S p.K p.V l)
      (fun p => valueBits d p.K p.V p.S) 521 0 :=
  ⟨fun p => (tightBits_values d p.K p.V p.S hd p.hk p.hv p.hs).1,
    fun p => (tightBits_values d p.K p.V p.S hd p.hk p.hv p.hs).2⟩

/-- Fix `K ≥ 3`, `d ≥ 2` and `S ≥ 2 * tagWriters d K`. For each bit count `b`
there is a finite value limit `V ≥ d` such that each checker correct for CC
on all of `Admissible.stale d` needs at least `b` bits on the admissible inputs
with `NamesBelow S K V`. -/
theorem exists_needsBits_values (d K S b : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K)
    (hs : 2 * tagWriters d K ≤ S) :
    ∃ V, d ≤ V ∧ NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b := by
  let V := d + 2 ^ (100 * b)
  have hv : d ≤ V := Nat.le_add_right _ _
  have hw : valueWriters d K V ≤ tagWriters d K :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _
  have hl : 100 * b < Nat.clog 2 (V + 1) :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by unfold V; omega)
  have hx : Nat.clog 2 (V + 1) ≤ K * d * Nat.clog 2 (V + 1) := by
    simpa using Nat.mul_le_mul_right (Nat.clog 2 (V + 1))
      (show 1 ≤ K * d from Nat.mul_pos (by omega) (by omega))
  refine ⟨V, hv, ?_⟩
  intro C hm n hn
  have := names_le_bits hd hk hv (by omega : 2 * valueWriters d K V ≤ S) hm hn
  omega

end IsolationMonitoring.Optimal.CC.Window
