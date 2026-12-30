module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGrowth

/-!
# The cost of the shared tables in terms of the name limits

For `2 ≤ d ≤ V` and `1 ≤ S ≤ 2*K`, take lengths `(K/S+1)*d` and `(K/S+1)*V`.
Each live cell costs two value names, one key name and at most
`126*S*Nat.clog 2 (V/d+1)` more bits. Each possible writer costs `r+2`
bits, where `r` can use the number of tests or the chain length.
`usesBits_estimate` gives a bound in terms of key names on `Within d K V S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

variable {d K V S : ℕ}

private theorem cover (a : ℕ) (hb : 1 ≤ d) : a ≤ d*(a/d+1) := by
  have := Nat.div_add_mod a d
  have := Nat.mod_lt a hb
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem session_cost {a J : ℕ} (hd : 1 ≤ d) (hs : S ≤ 2*K)
    (ha : S*a ≤ 3*K) (hj : 1 ≤ J) (hv : V ≤ d*2^J) :
    S*(2*S)*Nat.clog 2 (a*V+1) ≤ 14*(K*d*S*J) := by
  have hV : V ≤ 2^(d+J) := by
    rw [Nat.pow_add]
    exact hv.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have hl : Nat.clog 2 (a*V+1) ≤ a+(d+J) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos (d+J))
      |>.trans_le' (Nat.mul_le_mul_left a hV)
  have hp : S*Nat.clog 2 (a*V+1) ≤ 7*(K*d*J) := by
    have h₁ : K ≤ K*d := by simpa using Nat.mul_le_mul_left K hd
    have h₂ : K*d ≤ K*d*J := by simpa using Nat.mul_le_mul_left (K*d) hj
    have h₃ := Nat.mul_le_mul_right J h₁
    have h₄ : S*d ≤ 2*(K*d) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hs
    have h₅ : S*J ≤ 2*(K*J) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hs
    apply (Nat.mul_le_mul_left S hl).trans
    rw [Nat.mul_add,Nat.mul_add]
    omega
  calc
    _ = (2*S)*(S*Nat.clog 2 (a*V+1)) := by ring
    _ ≤ (2*S)*(7*(K*d*J)) := Nat.mul_le_mul_left _ hp
    _ = _ := by ring

/-- For `2 ≤ d ≤ V` and `1 ≤ S ≤ 2*K`, take `r` such that
`2*S*min ((K/S+1)*V) (S+3*(K*d)+1) ≤ V*2^r`. The window checker on
`Within d K V S` uses at most two value names and one key name per cell,
`r+2` bits per possible writer and `126*S*Nat.clog 2 (V/d+1)` more bits per cell. -/
theorem usesBits_rank {r : ℕ} (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ 2*K)
    (hr : 2*S*min ((K/S+1)*V) (S+3*(K*d)+1) ≤ V*2^r) :
    (windowChecker d).UsesBits (Within d K V S)
      (2*(K*d*Nat.clog 2 (V+1)) + K*d*Nat.clog 2 (K+1) + K*V*(r+2) +
        126*(K*d*S*Nat.clog 2 (V/d+1))) := by
  let a := K/S+1
  let A := Nat.clog 2 (K+1)
  let J := Nat.clog 2 (V/d+1)
  have ha : S*a ≤ 3*K := by
    unfold a
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le K S
    omega
  have hK : 1 ≤ K := by omega
  have hj : 1 ≤ J := Nat.clog_pos Nat.one_lt_two
    (by have := Nat.div_pos hv (by omega); omega)
  have hV : V ≤ d*2^J := (cover V (by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two _))
  have hpos : 0 < a*d := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hpos' : 0 < a*V := hpos.trans_le (Nat.mul_le_mul_left a hv)
  have fit (n) : K*n ≤ S*(a*n) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (cover K hs)
  have hsix : 2*S*a+1 ≤ 2^(A+3) := by
    rw [Nat.pow_add,Nat.mul_assoc]
    have h : K+1 ≤ 2^A := Nat.le_pow_clog Nat.one_lt_two _
    omega
  have bound (n) : 2*S*(a*n) ≤ n*2^(A+3) := by
    rw [← Nat.mul_assoc,Nat.mul_comm n]
    exact Nat.mul_le_mul_right n (by omega)
  have rat : a*V ≤ a*d*2^J := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hV
  apply (usesBits_shared d K V S (a*d) (a*V) J r hpos (fit d)
    hpos' (fit V) rat hr).mono_bits
  have aux : 2*S*(a*d)+1 ≤ (V+1)*2^(A+3) := by
    have h := (bound d).trans (Nat.mul_le_mul_right _ hv)
    rw [Nat.add_mul V 1,Nat.one_mul]
    have := Nat.two_pow_pos (A+3)
    omega
  have layout : K*d*Nat.clog 2 (2*S*(a*d)+1) ≤
      K*d*Nat.clog 2 (V+1) + K*d*A + 3*(K*d) := by
    have hl : Nat.clog 2 (2*S*(a*d)+1) ≤ Nat.clog 2 (V+1) + (A+3) := by
      apply Nat.clog_le_of_le_pow
      rw [Nat.pow_add]
      exact aux.trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two _))
    have ht := Nat.mul_le_mul_left (K*d) hl
    rw [Nat.mul_add,Nat.mul_add] at ht
    omega
  have tables : 3*(2*S)*(2*S)*(a*d)*(J+2) ≤ 108*(K*d*S*J) := by
    calc
      _ = 12*S*d*(S*a)*(J+2) := by ring
      _ ≤ 12*S*d*(3*K)*(3*J) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (by omega)
      _ = _ := by ring
  have sess := session_cost (by omega) hk ha hj hV
  have pos : 1 ≤ K*d := Nat.mul_le_mul hK (show 1 ≤ d by omega)
  have h₁ : K*d ≤ K*d*S := by simpa using Nat.mul_le_mul_left (K*d) hs
  have h₂ : K*d*S ≤ K*d*S*J := by simpa using Nat.mul_le_mul_left (K*d*S) hj
  unfold sharedBits
  unfold A J at *
  omega

/-- For `2 ≤ d ≤ V` and `1 ≤ S ≤ 2*K`, the window checker on `Within d K V S`
uses at most two value names per cell, seven key names per key and value pair
and `126*S*Nat.clog 2 (V/d+1)` bits per cell for the remaining data. -/
theorem usesBits_estimate (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ 2*K) :
    (windowChecker d).UsesBits (Within d K V S)
      (2*(K*d*Nat.clog 2 (V+1)) + 7*(K*V*Nat.clog 2 (K+1)) +
        126*(K*d*S*Nat.clog 2 (V/d+1))) := by
  let A := Nat.clog 2 (K+1)
  have hA : 1 ≤ A := Nat.clog_pos Nat.one_lt_two (by omega)
  have ha : 2*S*(K/S+1) ≤ 2^(A+3) := by
    have h : K+1 ≤ 2^A := Nat.le_pow_clog Nat.one_lt_two _
    rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.pow_add]
    have := Nat.mul_div_le K S
    omega
  have hr : 2*S*((K/S+1)*V) ≤ V*2^(A+3) := by
    rw [← Nat.mul_assoc,Nat.mul_comm V]
    exact Nat.mul_le_mul_right V ha
  apply (usesBits_rank hd hv hs hk ((Nat.mul_le_mul_left _ (min_le_left _ _)).trans hr)).mono_bits
  have word : K*V*(A+3+2) ≤ 6*(K*V*A) := by
    rw [Nat.mul_left_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  have := Nat.mul_le_mul_right A (Nat.mul_le_mul_left K hv)
  unfold A at *
  omega

end IsolationMonitoring.Optimal.CC.Window.All
