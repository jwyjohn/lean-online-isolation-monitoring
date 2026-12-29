module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountCode
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountLower
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountSession

/-!
# Joint bit bounds for the SER window checker

The bounds count bits for injective codes of states reached on `SI.Within d K V S`.
The lower bounds apply to all SER checkers correct on all of `Admissible.updateStale d`.

* `tightBits_joint` gives factor 61 and no additive term for `V = d ≥ 2` and `K ≤ S`.
  The lower bound takes the maximum of the session, path and window order bounds.
* Assume `2 ≤ d`, `2 ≤ V`, `1 ≤ M` and `V - 1 ≤ M * (d - 1)`.
  For `K ≤ S`, `tightBits_ratio` gives factor `valueFactor M * 61`.
  For `1 ≤ C` and `K ≤ C * S`, `tightBits_proportional` gives factor `C ^ 2 * (valueFactor M * 61)`.
  Both additive terms are zero.
* Assume `2 ≤ d ≤ V` and `K ≤ S`. For `K ≤ M`, `tightBits_count` gives factor three
  and additive term `countExtra d M V`. If `countExtra d K V ≤ (S - 1) * sessionRate d K`,
  `tightBits_count_large` gives factor four with no additive term or fixed upper limit on `K`.
* Assume `1 ≤ c`, `8 * c ≤ K`, `8 * c ≤ Nat.log 2 d` and `countExtra d K V < S - 1`.
  Then `not_needsBits_scaled` excludes `K * ((S - 1) * Nat.log 2 d) / c` as a lower bound.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open Admissible OnlineChecker
open SI.Front (Limits sessionRate countExtra sessionBits tableBits jointBits valueFactor)

/-- Assume `2 ≤ d ≤ V` and `K ≤ S`. The lower bound on `SI.Within d K V S` is
`(S - 1) * sessionRate d K` bits for each SER checker correct on all of `updateStale d`. -/
theorem needsBits_count {d K V S : ℕ} (hd : 2 ≤ d) (hs : K ≤ S) (hv : d ≤ V) :
    NeedsBits .ser (updateStale d) (SI.Within d K V S) ((S - 1) * sessionRate d K) :=
  SI.Front.needsBits_count (Level.le_ser .cc) hd hs hv

/-- For `2 ≤ d ≤ V` and `K ≤ S`, the largest of the three bounds applies to each
SER checker correct on all of `updateStale d`. It counts bits on `SI.Within d K V S`. -/
theorem needsBits_joint (d K V S : ℕ) (hd : 2 ≤ d) (hs : K ≤ S) (hv : d ≤ V) :
    NeedsBits .ser (updateStale d) (SI.Within d K V S) (jointBits d K S) := by
  intro C hc b hb
  refine max_le (needsBits_count hd hs hv C hc b hb)
    (max_le (needsBits_paths d K V S hs hv C hc b hb) ?_)
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp
  · exact LowerBound.needsBits_windows (Level.le_ser .cc) hk (hk.trans_le hs) hv C hc b hb

/-- For `V = d ≥ 2` and all `K ≤ S`, the SER window checker uses at most 61 times
the joint lower bound on `SI.Within d K d S`. The lower bound applies to each SER
checker correct on `updateStale d`. There is no additive term. -/
theorem tightBits_joint (d : ℕ) (hd : 2 ≤ d) :
    (checker d).TightBits .ser (updateStale d)
      (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} => SI.Within d p.val.2 d p.val.1)
      (fun p => jointBits d p.val.2 p.val.1) 61 0 :=
  ⟨fun p => usesBits_of_front ((SI.Front.tightBits_joint d hd).1 p),
    fun p => needsBits_joint d _ _ _ hd p.property le_rfl⟩

/-- For `2 ≤ d ≤ V`, `K ≤ S` and `K ≤ M`, the session bound gives factor three
and additive term `countExtra d M V` on `SI.Within d K V S`. The comparison covers
all SER checkers correct on `updateStale d`. -/
theorem tightBits_count (d M V : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) :
    (checker d).TightBits .ser (updateStale d)
      (fun p : Limits M => SI.Within d p.val.2 V p.val.1)
      (fun p => (p.val.1 - 1) * sessionRate d p.val.2) 3 (countExtra d M V) :=
  ⟨fun p => usesBits_of_front ((SI.Front.tightBits_count d M V hd hv).1 p),
    fun p => needsBits_count hd p.property.1 hv⟩

/-- Assume `2 ≤ d ≤ V`, `K ≤ S` and `countExtra d K V ≤ (S - 1) * sessionRate d K`.
The factor on `SI.Within d K V S` is four. There is no additive term or fixed upper
limit on `K`. Compare with each SER checker correct on all of `updateStale d`. -/
theorem tightBits_count_large (d V : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) :
    (checker d).TightBits .ser (updateStale d)
      (fun p : {p : ℕ × ℕ // p.2 ≤ p.1 ∧ countExtra d p.2 V ≤ (p.1 - 1) * sessionRate d p.2} =>
        SI.Within d p.val.2 V p.val.1)
      (fun p => (p.val.1 - 1) * sessionRate d p.val.2) 4 0 :=
  ⟨fun p => usesBits_of_front ((SI.Front.tightBits_count_large d V hd hv).1 p),
    fun p => needsBits_count hd p.property.1 hv⟩

/-- Assume `2 ≤ d`, `2 ≤ V` and `K ≤ S`. On `SI.Within d K V S`, the lower bound
uses depth `min d V`. It applies to every SER checker correct on all of `updateStale d`. -/
theorem needsBits_values (d K V S : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V) (hs : K ≤ S) :
    NeedsBits .ser (updateStale d) (SI.Within d K V S) (jointBits (min d V) K S) := by
  intro C hc b hb
  have ha : ∀ l : List (Arrival ℕ ℕ), updateStale (min d V) l → updateStale d l :=
    fun _ h => ⟨h.1, h.2.mono (min_le_left _ _)⟩
  exact needsBits_joint _ _ _ _ (le_min hd hv) hs (min_le_right _ _) C (hc.mono ha)
    b (hb.mono fun l h => ⟨ha l h.1, h.2⟩)

/-- For `2 ≤ d`, `2 ≤ V` and any key and session limits, apply the lower bound
with depth `min d V` and key limit `min K S`. A session can access several keys.
The bound on `SI.Within d K V S` applies to each SER checker correct on all of
`updateStale d`. -/
theorem needsBits_min (d K V S : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V) :
    NeedsBits .ser (updateStale d) (SI.Within d K V S)
      (jointBits (min d V) (min K S) S) :=
  (needsBits_values _ _ _ _ hd hv (min_le_right K S)).mono
    fun _ h => ⟨h.1, h.2.mono le_rfl (min_le_left K S) le_rfl⟩

/-- For `K ≤ S`, `d,V ≥ 2` and `V - 1 ≤ M * (d - 1)` with positive `M`, the code
for SER states on `SI.Within d K V S` uses at most `valueFactor M * 61` times the
joint bound at depth `min d V`. -/
theorem usesBits_ratio (M d K V S : ℕ) (hm : 1 ≤ M) (hd : 2 ≤ d) (hv : 2 ≤ V)
    (h : V - 1 ≤ M * (d - 1)) (hs : K ≤ S) :
    (checker d).UsesBits (SI.Within d K V S)
      (valueFactor M * 61 * jointBits (min d V) K S) :=
  usesBits_of_front (SI.Front.usesBits_ratio M d K V S hm hd hv h hs)

/-- Assume `1 ≤ M`, `2 ≤ d`, `2 ≤ V` and `V - 1 ≤ M * (d - 1)`.
For `K ≤ S`, the factor on `SI.Within d K V S` is `valueFactor M * 61`.
The additive term is zero. Compare with each SER checker correct on all of
`updateStale d`. -/
theorem tightBits_ratio (M d V : ℕ) (hm : 1 ≤ M) (hd : 2 ≤ d) (hv : 2 ≤ V)
    (h : V - 1 ≤ M * (d - 1)) :
    (checker d).TightBits .ser (updateStale d)
      (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} => SI.Within d p.val.2 V p.val.1)
      (fun p => jointBits (min d V) p.val.2 p.val.1) (valueFactor M * 61) 0 :=
  ⟨fun p => usesBits_ratio M d _ V _ hm hd hv h p.property,
    fun p => needsBits_values _ _ _ _ hd hv p.property⟩

/-- Assume `1 ≤ C`, `1 ≤ M`, `2 ≤ d`, `2 ≤ V` and `V - 1 ≤ M * (d - 1)`.
For `K ≤ C * S`, the factor on `SI.Within d K V S` is `C ^ 2 * (valueFactor M * 61)`.
The additive term is zero. Compare with each SER checker correct on all of
`updateStale d`. -/
theorem tightBits_proportional (C M d V : ℕ) (hc : 1 ≤ C) (hm : 1 ≤ M)
    (hd : 2 ≤ d) (hv : 2 ≤ V) (h : V - 1 ≤ M * (d - 1)) :
    (checker d).TightBits .ser (updateStale d)
      (fun p : {p : ℕ × ℕ // p.2 ≤ C * p.1} => SI.Within d p.val.2 V p.val.1)
      (fun p => jointBits (min d V) (min p.val.2 p.val.1) p.val.1)
      (C ^ 2 * (valueFactor M * 61)) 0 :=
  ⟨fun p => usesBits_of_front ((SI.Front.tightBits_proportional C M d V hc hm hd hv h).1 p),
    fun _ => needsBits_min _ _ _ _ hd hv⟩

private theorem product_div {c d K V S : ℕ} (hc : 1 ≤ c)
    (h : (sessionBits d K + 1) * c ≤ K * Nat.log 2 d) (hs : countExtra d K V < S - 1) :
    ¬ NeedsBits .ser (updateStale d) (SI.Within d K V S)
      (K * ((S - 1) * Nat.log 2 d) / c) := by
  have hl : (S - 1) * (sessionBits d K + 1) ≤ K * ((S - 1) * Nat.log 2 d) / c := by
    rw [Nat.le_div_iff_mul_le hc, Nat.mul_assoc, Nat.mul_left_comm K]
    exact Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at hl
  have he := Nat.mul_le_mul_right (sessionBits d K) (show S ≤ S - 1 + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at he
  unfold countExtra at hs
  intro hn
  have := hn _ (monitors d) _ (usesBits_count d K V S)
  omega

/-- Assume `sessionBits d K < K * Nat.log 2 d` and `tableBits d K V + sessionBits d K < S - 1`.
The product `K * ((S - 1) * Nat.log 2 d)` gives no lower bound on `SI.Within d K V S`
for all SER checkers correct on `updateStale d`. -/
theorem not_needsBits_product (d K V S : ℕ) (h : sessionBits d K < K * Nat.log 2 d)
    (hs : tableBits d K V + sessionBits d K < S - 1) :
    ¬ NeedsBits .ser (updateStale d) (SI.Within d K V S)
      (K * ((S - 1) * Nat.log 2 d)) := by
  simpa using product_div (d := d) (K := K) (V := V) (S := S) (c := 1) le_rfl
    (by rw [Nat.mul_one]; exact h) hs

/-- Let `c` be positive. Assume `K` and `Nat.log 2 d` are at least `8 * c`, and
`countExtra d K V < S - 1`. The product divided by `c` fails as a lower bound on
`SI.Within d K V S` for SER checkers correct on `updateStale d`. -/
theorem not_needsBits_scaled {c d K V S : ℕ} (hc : 1 ≤ c) (hk : 8 * c ≤ K)
    (hd : 8 * c ≤ Nat.log 2 d) (hs : countExtra d K V < S - 1) :
    ¬ NeedsBits .ser (updateStale d) (SI.Within d K V S)
      (K * ((S - 1) * Nat.log 2 d) / c) := by
  have hd' : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hd
      omega
    · exact h
  have hk' : 1 ≤ K := by omega
  have hb := (SI.Front.sessionBits_le d K).trans (Nat.mul_le_mul_left 3
    (SI.Front.sessionRate_bounds hd' hk').2)
  apply product_div hc _ hs
  calc
    _ ≤ 4 * (K + Nat.log 2 d) * c := Nat.mul_le_mul_right _ (by omega)
    _ ≤ K * Nat.log 2 d := by
      have h₁ := Nat.mul_le_mul_left K hd
      have h₂ := Nat.mul_le_mul_right (Nat.log 2 d) hk
      rw [Nat.mul_comm K (8*c), Nat.mul_assoc 8] at h₁
      rw [Nat.mul_assoc 8] at h₂
      rw [Nat.mul_comm _ c, Nat.mul_left_comm, Nat.mul_add c]
      omega

end IsolationMonitoring.Optimal.SER.Window
