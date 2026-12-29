module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowKeys
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowTags

/-!
# Tight bit bounds for CC when target versions can leave the window

Let `m = K / 3`. Each reader can record one choice for each of `m * (d - 1)`
sources and each of `m` target keys. With enough values and sessions, this gives
quadratic growth in the number of keys in the rate per reader.

`tightBits_tags` compares the window checker with the lower bound for all checkers
correct on `Admissible.stale d`. `tightBits_tag_triples` gives a comparison for
one fixed checker across all triples with the value limit `m * d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

variable {d K S V : ℕ}

/-- For `K ≥ 3`, `d ≥ 2` and `S ≥ 2 * tagWriters d K`, the tag count in bits
lies between one hundredth and one ninth of `K ^ 2 * d * S`. -/
theorem tagBits_scale (d K S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K)
    (hs : 2 * tagWriters d K ≤ S) :
    K ^ 2 * d * S ≤ 100 * tagBits d K S ∧ 9 * tagBits d K S ≤ K ^ 2 * d * S := by
  unfold tagBits
  constructor
  · calc
      _ ≤ (5 * (K / 3)) ^ 2 * (2 * (d - 1)) * (2 * (S - tagWriters d K)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (by omega)
      _ = _ := by ring
  · calc
      _ = (3 * (K / 3)) ^ 2 * (d - 1) * (S - tagWriters d K) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
        (Nat.sub_le _ _)) (Nat.sub_le _ _)

private theorem size_ineq (hd : 2 ≤ d) (hk : 3 ≤ K) (hs : 2 * tagWriters d K ≤ S) :
    let m := K / 3
    let p := S - tagWriters d K
    let a := m * (d - 1)
    S ≤ 2 * p ∧ 2 * a ≤ p ∧ a * m ≤ p ∧ m * d ≤ p ∧
      K * d ≤ 10 * a ∧ K + 1 ≤ 6 * m ∧ K * (m * d) ≤ 10 * a * m := by
  let m := K / 3
  let a := m * (d - 1)
  have hm : 1 ≤ m := by unfold m; omega
  have ha : a ≤ a * m := by simpa using Nat.mul_le_mul_left a hm
  have hw : tagWriters d K = a + a * m := rfl
  have hd' : m * d ≤ 2 * a := by
    have h := Nat.mul_le_mul_left m (show d ≤ 2 * (d - 1) by omega)
    exact h.trans_eq (by unfold a; ring)
  have hk' : K ≤ 5 * m := by unfold m; omega
  have hb : K * d ≤ 10 * a := by
    have h := Nat.mul_le_mul_right d hk'
    rw [Nat.mul_assoc] at h
    omega
  have hp : 2 * a ≤ S - tagWriters d K := by omega
  have hp' : a * m ≤ S - tagWriters d K := by omega
  refine ⟨by omega, hp, hp', hd'.trans hp, hb, by omega, ?_⟩
  rw [Nat.mul_comm m d, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hb

private theorem tag_le (hd : 2 ≤ d) (hk : 3 ≤ K) (hs : 2 * tagWriters d K ≤ S)
    (hv : Nat.clog 2 (V + 1) ≤ K / 3 * (S - tagWriters d K)) :
    bits d K V S ≤ 430 * tagBits d K S + 1 := by
  obtain ⟨hs', ha, _, _, hb, hk', _⟩ := size_ineq hd hk hs
  let p := S - tagWriters d K
  let m := K / 3
  let a := m * (d - 1)
  have hr : S + K * d ≤ 7 * p := by unfold p; omega
  unfold bits rowBits
  apply Nat.add_le_add_right
  calc
    _ ≤ 10 * a * (m * p) + 7 * p * (10 * a * (6 * m)) :=
      Nat.add_le_add (Nat.mul_le_mul hb hv) (Nat.mul_le_mul hr (Nat.mul_le_mul hb hk'))
    _ = 430 * (a * m * p) := by ring

/-- For `K ≥ 3`, `d ≥ 2` and `2 * tagWriters d K ≤ S`, let `m = K / 3`.
The value limit must be at least `m * (d - 1)`. The ceiling of the binary logarithm
of `V + 1` must be at most `m * (S - tagWriters d K)`. This includes `V = m * d`.
On `Admissible.stale d` with `NamesBelow S K V`, the bounds are tight in `K`, `d`
and `S` together. The factor 430 and the extra bit are constant. The lower bound
covers each checker correct for CC on all of `Admissible.stale d`. -/
theorem tightBits_tags (d K V S : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ K)
    (hs : 2 * tagWriters d K ≤ S) (hv : K / 3 * (d - 1) ≤ V)
    (hl : Nat.clog 2 (V + 1) ≤ K / 3 * (S - tagWriters d K)) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (430 * tagBits d K S + 1) ∧
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (tagBits d K S) :=
  ⟨(usesBits_code d K V S).mono_bits (tag_le hd hk hs hl),
    needsBits_tags d K V S hd hk hv (by omega)⟩

/-- The range of key, window and session limits for the tag comparison. -/
structure TagLimits where
  /-- The window size. -/
  d : ℕ
  /-- The key limit. -/
  K : ℕ
  /-- The session limit. -/
  S : ℕ
  /-- The last window position is available for the probe. -/
  hd : 2 ≤ d
  /-- Each group of keys is nonempty. -/
  hk : 3 ≤ K
  /-- At least half the session indices are available to readers. -/
  hs : 2 * tagWriters d K ≤ S

/-- For all triples in `TagLimits`, use the value limit `(K / 3) * d`. The window
checker uses at most 430 times the lower bound plus one bit. The lower bound
applies to each checker correct for CC on all of `Admissible.stale d`. -/
theorem tightBits_tags_window (p : TagLimits) :
    (windowChecker p.d).UsesBits
      (fun l => Admissible.stale p.d l ∧ NamesBelow p.S p.K (p.K / 3 * p.d) l)
      (430 * tagBits p.d p.K p.S + 1) ∧
    NeedsBits .cc (Admissible.stale p.d)
      (fun l => Admissible.stale p.d l ∧ NamesBelow p.S p.K (p.K / 3 * p.d) l)
      (tagBits p.d p.K p.S) := by
  obtain ⟨_, _, _, hv, _⟩ := size_ineq p.hd p.hk p.hs
  refine tightBits_tags _ _ _ _ p.hd p.hk p.hs (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) ?_
  have hm : 1 ≤ p.K / 3 := by have := p.hk; omega
  exact (Nat.clog_le_of_le_pow Nat.lt_two_pow_self).trans
    (hv.trans (by simpa using Nat.mul_le_mul_right (p.S - tagWriters p.d p.K) hm))

/-- For fixed `d ≥ 2`, use all pairs of limits with `K ≥ 3` and
`2 * tagWriters d K ≤ S`. The value limit is `(K / 3) * d`. The factor 430 and
one extra bit compare the window checker with all checkers correct for CC on
`Admissible.stale d`. The constants are independent of `d`, `K` and `S`. -/
theorem tightBits_tags_fixed (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ // 3 ≤ p.1 ∧ 2 * tagWriters d p.1 ≤ p.2}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2 p.val.1 (p.val.1 / 3 * d) l)
      (fun p => tagBits d p.val.1 p.val.2) 430 1 :=
  ⟨fun p => (tightBits_tags_window ⟨d, _, _, hd, p.property.1, p.property.2⟩).1,
    fun p => (tightBits_tags_window ⟨d, _, _, hd, p.property.1, p.property.2⟩).2⟩

private theorem retain_le (hd : 2 ≤ d) (hk : 3 ≤ K) (hs : 2 * tagWriters d K ≤ S) :
    compactBits (K / 3 * d) K (K / 3 * d) S ≤ 230 * tagBits d K S + 1 := by
  obtain ⟨hs', _, ha, hv, _, _, hb⟩ := size_ineq hd hk hs
  let p := S - tagWriters d K
  let a := K / 3 * (d - 1)
  let m := K / 3
  have hr : S + 2 * (K * (m * d)) ≤ 22 * p := by
    rw [Nat.mul_assoc 10] at hb
    unfold m p
    omega
  have hl := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self).trans hv
  unfold compactBits
  apply Nat.add_le_add_right
  calc
    _ ≤ 10 * a * m * p + 22 * p * (10 * a * m) :=
      Nat.add_le_add (Nat.mul_le_mul hb hl) (Nat.mul_le_mul hr hb)
    _ = 230 * (a * m * p) := by ring

/-- With `V = (K / 3) * d`, one machine that retains all versions also has tight
bounds across `TagLimits`. On the measured classes it uses at most 230 times the
lower bound plus one bit. The lower bound here covers all checkers correct for CC
on writer-first inputs. The states can include versions older than the window. -/
theorem tightBits_tag_triples :
    retainingChecker.TightBits .cc Admissible.writerFirst
      (fun (p : TagLimits) l =>
        Admissible.stale p.d l ∧ NamesBelow p.S p.K (p.K / 3 * p.d) l)
      (fun p => tagBits p.d p.K p.S) 230 1 := by
  constructor
  · intro p
    have hm : 1 ≤ p.K / 3 := by have := p.hk; omega
    have hd : p.d ≤ p.K / 3 * p.d := by simpa using Nat.mul_le_mul_right p.d hm
    have hv := p.hd.trans hd
    obtain ⟨enc, he⟩ := (usesBits_compact _ _ _).mono_bits (retain_le p.hd p.hk p.hs)
    refine ⟨enc, fun l l' h h' => ?_⟩
    rw [run_retaining hv (h.1.mono hd) h.2, run_retaining hv (h'.1.mono hd) h'.2]
    exact he l l' ⟨h.1.mono hd, h.2⟩ ⟨h'.1.mono hd, h'.2⟩
  · intro p C hm
    exact (tightBits_tags_window p).2 C (hm.mono fun _ h => h.1)

end IsolationMonitoring.Optimal.CC.Window
