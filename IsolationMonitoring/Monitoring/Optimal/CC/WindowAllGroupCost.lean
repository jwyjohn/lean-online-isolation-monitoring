module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGroupBits

/-!
# Pay for the shared order with prefix choices

For `12 ≤ K ≤ S`, `K*d ≤ 16*S`, `V ≤ 64*K` and `96*S < K*V`, the
groups of writers use at least a fixed fraction of the sessions.
The logarithm of the number of choices per writer pays for the
logarithm of the length of a chain of writers. The window checker
uses at most `450000*groupBits K V S` bits on `Within d K V S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

variable {d K V S : ℕ}

private theorem cover (a : ℕ) {b : ℕ} (hb : 0 < b) : a < b*(a/b+1) := by
  have := Nat.div_add_mod a b
  have := Nat.mod_lt a hb
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem count (hk : 12 ≤ K) (hs : K ≤ S) (hv : V ≤ 64*K) (ht : 96*S < K*V) :
    ∃ J, 1 ≤ J ∧ Nat.clog 2 (K*V/S+1+1) ≤ 14*J ∧ S*S*J ≤ 51*groupBits K V S := by
  let c := min (S/4) (min V (K/4))
  let a := S/(4*c)
  let b := min a (K/4)
  let q := K/4/b
  let J := Nat.log 2 (q+1)
  have hv' : 1 ≤ V := by
    by_contra! h
    rw [show V = 0 by omega,Nat.mul_zero] at ht
    omega
  have hc : 1 ≤ c ∧ 4*c ≤ S ∧ V ≤ 320*c := by unfold c; omega
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < 4*c)).mpr (by simpa using hc.2.1)
  have hb : 1 ≤ b ∧ b ≤ K/4 ∧ 4*(c*b) ≤ S := by
    refine ⟨by unfold b; omega, min_le_right _ _,?_⟩
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hb.1).mpr (by simpa using hb.2.1)
  have hj : 1 ≤ J := Nat.log_pos Nat.one_lt_two (by omega)
  have size : S ≤ 17*(c*b) := by
    rcases le_total a (K/4) with h | h
    · have he : S < 4*c*(a+1) := cover _ (by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 4] at he
      have hh : c ≤ c*a := by simpa using Nat.mul_le_mul_left c ha
      rw [show b = a from min_eq_left h]
      omega
    rw [show b = K/4 from min_eq_right h]
    by_cases e : c = V
    · have he : K*V ≤ 5*(c*(K/4)) := by
        rw [e,Nat.mul_left_comm,Nat.mul_comm V]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have he : K*V ≤ 1600*(c*(K/4)) := by
      calc
        _ ≤ 5*(K/4)*(320*c) := Nat.mul_le_mul (by omega) hc.2.2
        _ = _ := by ring
    omega
  have h₁ : K ≤ 4*(b*(q+1)) := by
    have : K/4 < b*(q+1) := cover _ hb.1
    omega
  have h₂ : K*V ≤ S*(320*(q+1)) := by
    calc
      _ ≤ 4*(b*(q+1))*(320*c) := Nat.mul_le_mul h₁ hc.2.2
      _ = 4*(c*b)*(320*(q+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb.2.2
  have h₃ : K*V/S ≤ 320*(q+1) := by
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le _ _).trans h₂) (by omega)
  refine ⟨J,hj,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    have he : q+1 < 2^(J+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
    calc
      _ ≤ 2^9*2^(J+1) := by omega
      _ ≤ _ := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 17*(c*b)*(3*(S/2))*J :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul size (by omega))
      _ = 51*(c*b*(S/2)*J) := by ring

private theorem ranks {B J : ℕ} (hb : 0 < B) (hu : B ≤ 65*S)
    (hj : 1 ≤ J) (hh : Nat.clog 2 (B+1) ≤ 14*J) (hv : K*V ≤ S*B) :
    K*V*(Nat.clog 2 (4*S)+2) ≤ 1171*(S*S*J) := by
  have r : Nat.clog 2 (4*S) ≤ 2+(14*J+S/B) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add,Nat.pow_add]
    have h : B ≤ 2^(14*J) := (Nat.le_succ B).trans
      ((Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right (by decide) hh))
    exact Nat.mul_le_mul_left 4 ((cover S hb).le.trans
      (Nat.mul_le_mul h Nat.lt_two_pow_self))
  have ht : B*(Nat.clog 2 (4*S)+2) ≤ 1171*(S*J) := by
    have he := Nat.mul_le_mul_left B (show Nat.clog 2 (4*S)+2 ≤ 18*J+S/B by omega)
    have h₁ := Nat.mul_le_mul_right J hu
    have h₂ : S ≤ S*J := by simpa using Nat.mul_le_mul_left S hj
    have := Nat.mul_div_le S B
    rw [Nat.mul_add B (18*J),Nat.mul_left_comm B 18] at he
    rw [Nat.mul_assoc] at h₁
    omega
  calc
    _ ≤ S*B*(Nat.clog 2 (4*S)+2) := Nat.mul_le_mul_right _ hv
    _ ≤ S*(1171*(S*J)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ht
    _ = _ := by ring

/-- Suppose `12 ≤ K ≤ S`, `K*d ≤ 16*S`, `V ≤ 64*K` and `96*S < K*V`.
The window checker uses at most 450000 times the group count on `Within d K V S`. -/
theorem usesBits_groups (hk : 12 ≤ K) (hs : K ≤ S) (hd : K*d ≤ 16*S)
    (hv : V ≤ 64*K) (ht : 96*S < K*V) :
    (windowChecker d).UsesBits (Within d K V S) (450000*groupBits K V S) := by
  let B := K*V/S+1
  let h := Nat.clog 2 (B+1)
  let r := Nat.clog 2 (4*S)
  have hb : 0 < B := Nat.succ_pos _
  have hw : K*V ≤ S*B := (cover _ (by omega)).le
  have hu : B ≤ 65*S := by
    have he : K*V ≤ S*(64*S) := Nat.mul_le_mul hs (by omega)
    have hh : K*V/S ≤ 64*S := Nat.le_of_mul_le_mul_left
      ((Nat.mul_div_le _ _).trans he) (by omega)
    unfold B; omega
  have fit : B ≤ 16*2^h := by
    have : B+1 ≤ 2^h := Nat.le_pow_clog Nat.one_lt_two _
    omega
  have hr : 2*S*min B (S+3*(K*d)+1) ≤ V*2^r := by
    have he : S*B ≤ 2*(K*V) := by
      have := Nat.mul_div_le (K*V) S
      unfold B
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have h₁ : 4*K ≤ 2^r :=
      (Nat.mul_le_mul_left 4 hs).trans (Nat.le_pow_clog Nat.one_lt_two _)
    calc
      _ ≤ 2*S*B := Nat.mul_le_mul_left _ (min_le_left _ _)
      _ ≤ 2*(2*(K*V)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ he
      _ = V*(4*K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₁
  obtain ⟨J,hj,hh,hc⟩ := count hk hs hv ht
  change h ≤ 14*J at hh
  have h₁ := ranks hb hu hj hh hw
  change K*V*(r+2) ≤ _ at h₁
  have h₂ : K*d*Nat.clog 2 (V+1) ≤ 1024*(S*S) := by
    have he : Nat.clog 2 (V+1) ≤ V := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    exact (Nat.mul_le_mul hd (show Nat.clog 2 (V+1) ≤ 64*S by omega)).trans
      (le_of_eq (by ring))
  have h₃ : K*d*Nat.clog 2 (2*S*16+1) ≤ 512*(S*S) := by
    exact (Nat.mul_le_mul hd (show Nat.clog 2 (2*S*16+1) ≤ 2*S*16 from
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self)).trans (le_of_eq (by ring))
  have h₄ : 3*(2*S)*(2*S)*16*(h+2) ≤ 3072*(S*S*J) :=
    (Nat.mul_le_mul_left _ (show h+2 ≤ 16*J by omega)).trans (le_of_eq (by ring))
  have h₅ : S*(2*S)*h ≤ 28*(S*S*J) :=
    (Nat.mul_le_mul_left _ hh).trans (le_of_eq (by ring))
  have h₆ : S*S ≤ S*S*J := by simpa using Nat.mul_le_mul_left (S*S) hj
  have h₇ : 1 ≤ S*S := Nat.mul_le_mul (show 1 ≤ S by omega) (show 1 ≤ S by omega)
  apply (usesBits_shared d K V S 16 B h r (by decide) (by omega) hb hw fit hr).mono_bits
  unfold sharedBits
  change _ + S*(2*S)*h + 1 ≤ _
  omega

end IsolationMonitoring.Optimal.CC.Window.All
