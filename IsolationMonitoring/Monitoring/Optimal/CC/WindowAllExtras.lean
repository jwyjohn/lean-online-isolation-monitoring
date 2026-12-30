module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllCompare
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOneCode

/-!
# Small key limits and long value names

For `2 ≤ d ≤ V` and positive `K,S`, the value term suffices if a name costs
at least `K*S` bits. For `K ≥ 2` the repeated rounds and subsets give a
constant factor for all session limits when `K ≤ 32` or `V ≤ 32*d`.
For one key, `usesBits_single` covers small depths and a range with many sessions.
The codes apply on `Within d K V S` and use the same joint lower bound.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open Few

variable {d K V S : ℕ}

/-- For `2 ≤ d ≤ V`, positive `K,S` and `K*S ≤ Nat.clog 2 (V+1)`, the window
checker uses at most `6000*lowerAt d K V S` bits on `Within d K V S`. -/
theorem usesBits_long (hd : 2 ≤ d) (hv : d ≤ V) (hk : 1 ≤ K) (hs : 1 ≤ S)
    (h : K*S ≤ Nat.clog 2 (V+1)) :
    (windowChecker d).UsesBits (Within d K V S) (6000*lowerAt d K V S) := by
  let A := Nat.clog 2 (V+1)
  have hS : S ≤ A := (show S ≤ K*S by simpa using Nat.mul_le_mul_right S hk).trans h
  have hK : K ≤ A := (show K ≤ K*S by simpa using Nat.mul_le_mul_left K hs).trans h
  have hpos : 1 ≤ K*d*A := Nat.mul_le_mul (Nat.mul_le_mul hk (show 1 ≤ d by omega)) (hs.trans hS)
  have hn : K*d*A ≤ 134*lowerAt d K V S := (costs hd hk hs).1
  have row : S*rowBits d K ≤ 2*(K*d*A) := by
    unfold rowBits
    rw [Nat.mul_left_comm S,Nat.mul_left_comm 2]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm S K]
    change K*S ≤ A at h
    omega
  rcases le_total (K*d) S with he | he
  · apply (usesBits_code d K V S).mono_bits
    have ht := Nat.mul_le_mul_right (rowBits d K) he
    rw [bits,Nat.add_mul]
    unfold A at *
    omega
  let L := K*d/S+1
  have fit : K*d ≤ S*L := by
    unfold L
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod (K*d) S
    have := Nat.mod_lt (K*d) hs
    omega
  have lim : S*L ≤ 2*(K*d) := by
    unfold L
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le (K*d) S
    omega
  apply (usesBits_live d K V S L (Nat.succ_pos _) fit).mono_bits
  have ht : K*2*(2*S*(2*S)*(2*L)) ≤ 32*(K*d*A) := by
    calc
      _ = 16*(S*L)*(K*S) := by ring
      _ ≤ 16*(2*(K*d))*A := Nat.mul_le_mul (Nat.mul_le_mul_left _ lim) h
      _ = _ := by ring
  have hl : Nat.clog 2 (2*S*L+1) ≤ 4*A := by
    have hp : K+1 ≤ 2^A :=
      (Nat.lt_two_pow_self (n := K)).trans_le (Nat.pow_le_pow_right (by omega) hK)
    have hq : d+1 ≤ 2^A := (Nat.add_le_add_right hv 1).trans (Nat.le_pow_clog Nat.one_lt_two _)
    have hx := Nat.mul_le_mul hp hq
    apply le_trans _ (show (A+A)+2 ≤ 4*A by omega)
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at hx
    omega
  have he' := Nat.mul_le_mul_left (K*d) hl
  rw [Nat.mul_left_comm _ 4] at he'
  unfold rowBits at row
  unfold liveBits
  unfold A at *
  omega

/-- For `2 ≤ d` and `2 ≤ K`, let `2*d ≤ S` and `K/2*d ≤ S`.
If `K ≤ 32` or `V ≤ 32*d`, the window checker uses at most
`42000*lowerAt d K V S` bits on `Within d K V S`. -/
theorem usesBits_pairs (hd : 2 ≤ d) (hk : 2 ≤ K)
    (hs : 2*d ≤ S) (hw : K/2*d ≤ S) (h : K ≤ 32 ∨ V ≤ 32*d) :
    (windowChecker d).UsesBits (Within d K V S) (42000*lowerAt d K V S) := by
  have h₁ : K*d ≤ 3*(K/2*d) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₂ : S*(K*d) ≤ 6*lowerAt d K V S := by
    have hsub : subsetBits d K S ≤ lowerAt d K V S :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [subsetBits,min_eq_left ((Nat.le_div_iff_mul_le (by omega)).mpr hw)] at hsub
    calc
      _ ≤ 2*(S-d)*(3*(K/2*d)) := Nat.mul_le_mul (by omega) h₁
      _ = 6*(d*(K/2)*(S-d)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsub
  have h₃ : K*d*Nat.clog 2 (V+1) ≤ 134*lowerAt d K V S := (costs hd (by omega) (by omega)).1
  have h₄ : 1 ≤ S*(K*d) :=
    Nat.mul_le_mul (show 1 ≤ S by omega)
      (Nat.mul_le_mul (show 1 ≤ K by omega) (show 1 ≤ d by omega))
  rcases h with h | h
  · apply (usesBits_code d K V S).mono_bits
    have ht : (S+K*d)*rowBits d K ≤ 132*(S*(K*d)) := by
      unfold rowBits
      calc
        _ ≤ 4*S*(K*d*33) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
    unfold bits
    omega
  · apply (usesBits_values_all d K V S).mono_bits
    have he : K*V ≤ 32*(K*d) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ h
    have hn := Nat.mul_le_mul_right (Nat.clog 2 (V+1)) he
    rw [Nat.mul_assoc 32] at hn
    have ht : (S+2*(K*V))*(K*V) ≤ 6176*(S*(K*d)) := by
      calc
        _ ≤ 193*S*(32*(K*d)) := Nat.mul_le_mul (by omega) he
        _ = _ := by ring
    unfold compactBits
    omega

/-- For `d,K ≥ 2` and `1 ≤ S ≤ K*d`, the joint lower bound at depth `d`
pays for one bit per session and live position within factor 288. -/
theorem session_cost (hd : 2 ≤ d) (hk : 2 ≤ K) (hs : 1 ≤ S) (hu : S ≤ K*d) :
    K*d*S ≤ 288*lowerAt d K V S := by
  by_cases h : S ≤ 2*K
  · have hc := (costs (V := V) hd (by omega : 1 ≤ K) hs).2.2.1
    have ht : K*d*S ≤ 2*(K*d*min S K) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hd' : 3 ≤ d := by
    by_contra! he
    rw [show d = 2 by omega,Nat.mul_comm] at hu
    omega
  let a := K/2*((d-1)/2)
  let m := min (S/2) a
  have ha : K*d ≤ 12*a := by
    calc
      _ ≤ 3*(K/2)*(4*((d-1)/2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by unfold a; ring
  have hp : 0 < K*d := Nat.mul_pos (by omega) (by omega)
  have hm : 1 ≤ m := by unfold m; omega
  have hm' : S ≤ 12*m := by unfold m; omega
  have hw : a ≤ 2*(a/m*m) := by
    have h₁ := Nat.div_add_mod a m
    have h₂ := Nat.mod_lt a hm
    have h₃ : m ≤ m*(a/m) := by
      simpa using Nat.mul_le_mul_left m (Nat.div_pos (min_le_right (S/2) a) hm)
    rw [Nat.mul_comm (a/m)]
    omega
  have hl : bandBits d K S ≤ lowerAt d K V S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  calc
    _ ≤ 24*(a/m*m)*(12*m) := Nat.mul_le_mul (by omega) hm'
    _ = 288*(a/m*(m*m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hl

private theorem layout_cost {N : ℕ} (hs : 1 ≤ S) (hu : S ≤ K*N) :
    ∃ L, 0 < L ∧ K*N ≤ S*L ∧
      Nat.clog 2 (2*S*L+1) ≤ 2 + Nat.clog 2 (K+1) + Nat.clog 2 (N+1) ∧
      2*(2*S*(2*S)*(2*L)) ≤ 32*(K*N*S) := by
  let L := K*N/S+1
  have hf : K*N ≤ S*L ∧ S*L ≤ 2*(K*N) := by
    unfold L
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod (K*N) S
    have := Nat.mod_lt (K*N) hs
    omega
  refine ⟨L,Nat.succ_pos _,hf.1,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add,Nat.pow_add]
    refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left (2^2)
      (Nat.le_pow_clog Nat.one_lt_two _)) (Nat.le_pow_clog Nat.one_lt_two _))
    rw [Nat.mul_assoc 2,Nat.mul_assoc 4,Nat.add_mul,Nat.mul_add K]
    omega
  · calc
      _ = 16*(S*L)*S := by ring
      _ ≤ 16*(2*(K*N))*S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf.2)
      _ = _ := by ring

/-- For `2 ≤ d ≤ V`, `2 ≤ K` and `1 ≤ S`, assume `K ≤ 32` or `V ≤ 32*d`.
On `Within d K V S` the window checker uses at most `450000*lowerAt d K V S` bits. -/
theorem usesBits_bands (hd : 2 ≤ d) (hv : d ≤ V) (hk : 2 ≤ K) (hs : 1 ≤ S)
    (h : K ≤ 32 ∨ V ≤ 32*d) :
    (windowChecker d).UsesBits (Within d K V S) (450000*lowerAt d K V S) := by
  rcases le_total (K*d) S with hu | hu
  · exact (usesBits_pairs hd hk ((Nat.mul_le_mul_right _ hk).trans hu)
      ((Nat.mul_le_mul_right _ (by omega : K/2 ≤ K)).trans hu) h).mono_bits
        (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨ha,hb,_⟩ := costs (V := V) hd (by omega : 1 ≤ K) hs
  have hc := session_cost (V := V) hd hk hs hu
  have ht : K*d ≤ K*d*S := by simpa using Nat.mul_le_mul_left (K*d) hs
  rcases h with h | h
  · obtain ⟨L,hl,fit,h₁,h₂⟩ := layout_cost hs hu
    apply (usesBits_live d K V S L hl fit).mono_bits
    have he := Nat.mul_le_mul_left (K*d)
      (h₁.trans (Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.add_le_add_right hv 1)) _))
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (K*d) 2] at he
    have hm : S*(K*d*(K+1)) ≤ 33*(K*d*S) := by
      rw [← Nat.mul_assoc,Nat.mul_comm S,Nat.mul_comm 33]
      exact Nat.mul_le_mul_left _ (by omega)
    have hr := Nat.mul_le_mul h h₂
    rw [← Nat.mul_assoc K 2] at hr
    unfold liveBits
    omega
  · obtain ⟨L,hl,fit,h₁,h₂⟩ := layout_cost hs (hu.trans (Nat.mul_le_mul_left K hv))
    apply (usesBits_chains d K V S L hl fit).mono_bits
    have hv' : K*V ≤ 32*(K*d) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ h
    have he := Nat.mul_le_mul hv' h₁
    rw [Nat.mul_assoc 32,Nat.mul_add (K*d),Nat.mul_add (K*d),Nat.mul_comm (K*d) 2] at he
    have hm := Nat.mul_le_mul_right S hv'
    rw [Nat.mul_assoc 32] at hm
    rw [chainBits,Nat.mul_comm S (K*V)]
    omega

/-- Assume `2 ≤ d ≤ V` and `1 ≤ S`. Let `d ≤ 32`, or assume both
`d*V ≤ 32*(S-1)*Nat.log 2 d` and `Nat.clog 2 (V+1) ≤ 32*Nat.log 2 d`.
The window checker on `Within d 1 V S` uses at most `6000*lowerAt d 1 V S` bits. -/
theorem usesBits_single (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S)
    (h : d ≤ 32 ∨ d*V ≤ 32*(S-1)*Nat.log 2 d ∧ Nat.clog 2 (V+1) ≤ 32*Nat.log 2 d) :
    (windowChecker d).UsesBits (Within d 1 V S) (6000*lowerAt d 1 V S) := by
  have ha : d*Nat.clog 2 (V+1) ≤ 134*lowerAt d 1 V S := by
    simpa only [Nat.one_mul] using (costs (V := V) hd (le_refl 1) hs).1
  have hb : (S-1)*Nat.log 2 d ≤ lowerAt d 1 V S := by
    unfold lowerAt
    omega
  have hc : Nat.clog 2 (V+1) ≤ d*Nat.clog 2 (V+1) := by
    simpa using Nat.mul_le_mul_right (Nat.clog 2 (V+1)) (show 1 ≤ d by omega)
  have hp : 1 ≤ Nat.clog 2 (V+1) := Nat.clog_pos Nat.one_lt_two (by omega)
  rcases h with h | ⟨h,h'⟩
  · apply (usesBits_code d 1 V S).mono_bits
    have he : S-1 ≤ (S-1)*Nat.log 2 d := by
      simpa using Nat.mul_le_mul_left (S-1) (Nat.log_pos Nat.one_lt_two hd)
    have hm : (S+d)*(d*2) ≤ (S+d)*64 := Nat.mul_le_mul_left _ (by omega)
    simp only [bits,rowBits,Nat.one_mul,show 1+1 = 2 from rfl]
    omega
  · apply (usesBits_one d V S).mono_bits
    have hw := Nat.mul_le_mul_left (S-1) h'
    rw [Nat.mul_left_comm _ 32] at hw
    rw [Nat.mul_assoc 32] at h
    rw [oneBits,Nat.add_mul,← Nat.sub_add_cancel hs,Nat.add_mul,Nat.one_mul]
    rw [Nat.sub_add_cancel hs]
    omega

end IsolationMonitoring.Optimal.CC.Window.All
