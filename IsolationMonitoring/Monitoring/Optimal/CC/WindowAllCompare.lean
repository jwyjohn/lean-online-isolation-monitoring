module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllEstimate

/-!
# Compare the shared code with joint writes and prefix lengths

For `2 ≤ d ≤ V`, `2 ≤ K`, `1 ≤ S ≤ 2*K` and `V ≤ 2*K*d`, the factor in
`usesBits_log` depends only on the logarithm of `V/d+1`. Several ranges have
constant factors. Joint writes suffice when `d*S ≤ V` and `V*V ≤ K*d*d`.
The reader choices also give a constant factor for `d ≤ 4`, `4 ≤ K ≤ 2*S`
and `V ≤ 2*K`. The saved rows suffice for `5 ≤ K`, `2 ≤ S ≤ 2*K` and
`V ≤ 2*d*S`. When `4 ≤ K`, `2 ≤ S` and `d*S ≤ V ≤ 2*K*d`, use ranks
and the reader prefixes for each target. For larger values with `S ≤ 2*K`,
`usesBits_scaled` has a factor linear in the bound on `V/(K*d)`.
All codes count states on `Within d K V S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open Few

variable {d K V S : ℕ}

private theorem writes (hd : 2 ≤ d) (hk : 2 ≤ K) (hv : d ≤ V) (hu : V ≤ 2*K*d) :
    ∃ b, 1 ≤ b ∧ K*V*b ≤ 36*writeBits d K V ∧ K*d ≤ 6*V*2^(b+1) := by
  let a := K/2*(d-1)
  let n := min V a
  let b := Nat.log 2 (a/n+1)
  have ha : K*d ≤ 6*a := by
    calc
      _ ≤ 3*(K/2)*(2*(d-1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by unfold a; ring
  have hp : 0 < n := lt_min (by omega) (Nat.mul_pos (by omega) (by omega))
  have hb : 1 ≤ b := Nat.log_pos Nat.one_lt_two
    (by have := Nat.div_pos (show n ≤ a from min_le_right _ _) hp; omega)
  have hn : V ≤ 12*n := by
    rw [Nat.mul_assoc] at hu
    unfold n
    omega
  refine ⟨b,hb,?_,?_⟩
  · calc
      _ ≤ 3*(K/2)*(12*n)*b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hn)
      _ = 36*(K/2*n*b) := by ring
  · have ht : a ≤ n*(a/n+1) := by
      have := Nat.div_add_mod a n
      have := Nat.mod_lt a hp
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [Nat.mul_assoc]
    exact ha.trans (Nat.mul_le_mul_left _ (ht.trans
      (Nat.mul_le_mul (min_le_left _ _) (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le)))

private theorem low (hd : 2 ≤ d) (hk : 2 ≤ K) (hv : d ≤ V) (hu : V*V ≤ K*d*d) :
    K*V*Nat.clog 2 (K+1) ≤ 360*writeBits d K V := by
  have hV := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left V hv).trans hu) (by omega)
  obtain ⟨b,hb,hw,he⟩ := writes hd hk hv (by rw [Nat.mul_assoc]; omega)
  have hp : 0 < K*d*d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have bound : K ≤ 36*(2^(b+1)*2^(b+1)) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = K*d*(K*d) := by ring
      _ ≤ 6*V*2^(b+1)*(6*V*2^(b+1)) := Nat.mul_le_mul he he
      _ = 36*(2^(b+1)*2^(b+1))*(V*V) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  have hl : Nat.clog 2 (K+1) ≤ 10*b := by
    apply le_trans _ (show (b+1)+(b+1)+6 ≤ 10*b by omega)
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add,Nat.pow_add]
    have := Nat.mul_pos (Nat.two_pow_pos (b+1)) (Nat.two_pow_pos (b+1))
    omega
  calc
    _ ≤ K*V*(10*b) := Nat.mul_le_mul_left _ hl
    _ = 10*(K*V*b) := by ring
    _ ≤ _ := by omega

private theorem high (hd : 2 ≤ d) (hu : K*d*d < V*V) :
    Nat.clog 2 (K+1) ≤ 2*Nat.clog 2 (V/d+1) := by
  have he : V ≤ d*(V/d+1) := by
    have := Nat.div_add_mod V d
    have := Nat.mod_lt V (show 0 < d by omega)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  let p := 2^Nat.clog 2 (V/d+1)
  have hb : V ≤ d*p := he.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two _))
  apply Nat.clog_le_of_le_pow
  rw [Nat.two_mul,Nat.pow_add]
  change K < p*p
  by_contra! h
  apply hu.not_ge
  calc
    _ ≤ d*p*(d*p) := Nat.mul_le_mul hb hb
    _ = p*p*d*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- Assume `2 ≤ d ≤ V`, `2 ≤ K`, `1 ≤ S ≤ 2*K` and `V ≤ 2*K*d`.
The window checker on `Within d K V S` uses at most `12000*Nat.clog 2 (V/d+1)`
times the joint lower bound at depth `d`. -/
theorem usesBits_log (hd : 2 ≤ d) (hv : d ≤ V) (hk : 2 ≤ K)
    (hs : 1 ≤ S) (hs' : S ≤ 2*K) (hu : V ≤ 2*K*d) :
    (windowChecker d).UsesBits (Within d K V S)
      (12000*Nat.clog 2 (V/d+1)*lowerAt d K V S) := by
  apply (usesBits_estimate hd hv hs hs').mono_bits
  let J := Nat.clog 2 (V/d+1)
  have hj : 1 ≤ J := Nat.clog_pos Nat.one_lt_two (by have := Nat.div_pos hv (by omega); omega)
  obtain ⟨ha,_,hc,hw,_⟩ := costs (V := V) hd (by omega : 1 ≤ K) hs
  have hl : lowerAt d K V S ≤ J*lowerAt d K V S := by
    simpa using Nat.mul_le_mul_right (lowerAt d K V S) hj
  have h₁ : K*d*S*J ≤ 72*(J*lowerAt d K V S) := by
    have ht : K*d*S ≤ 2*(K*d*min S K) := by
      rw [Nat.mul_left_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm _ J,Nat.mul_left_comm 72]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ : K*V*Nat.clog 2 (K+1) ≤ 360*(J*lowerAt d K V S) := by
    by_cases h : V*V ≤ K*d*d
    · exact (low hd hk hv h).trans (Nat.mul_le_mul_left _ (hw.trans hl))
    obtain ⟨b,hb,he,_⟩ := writes hd hk hv hu
    have ht : K*V ≤ K*V*b := by simpa using Nat.mul_le_mul_left (K*V) hb
    apply (Nat.mul_le_mul_left (K*V) (high hd (by omega : K*d*d < V*V))).trans
    change K*V*(2*J) ≤ _
    rw [Nat.mul_comm 2,Nat.mul_left_comm (K*V),Nat.mul_left_comm 360]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_assoc 12000]
  unfold J at *
  omega

/-- For `2 ≤ d`, `2 ≤ K`, `1 ≤ S`, `d*S ≤ V` and `V*V ≤ K*d*d`,
the window checker uses at most `48148*lowerAt d K V S` bits on `Within d K V S`. -/
theorem usesBits_wide (hd : 2 ≤ d) (hk : 2 ≤ K) (hs : 1 ≤ S)
    (hr : d*S ≤ V) (hu : V*V ≤ K*d*d) :
    (windowChecker d).UsesBits (Within d K V S) (48148*lowerAt d K V S) := by
  have hv : d ≤ V := (show d ≤ d*S by simpa using Nat.mul_le_mul_left d hs).trans hr
  have hV := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left V hv).trans hu) (by omega)
  have hs' := Nat.le_of_mul_le_mul_right ((Nat.mul_comm S d).le.trans (hr.trans hV)) (by omega)
  apply (usesBits_estimate hd hv hs (by omega : S ≤ 2*K)).mono_bits
  have ht : V/d ≤ K := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hV)
  have h : K*d*S*Nat.clog 2 (V/d+1) ≤ K*V*Nat.clog 2 (K+1) := by
    rw [Nat.mul_assoc K d S]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.clog_mono_right _ (by omega))
  have hl := low hd hk hv hu
  obtain ⟨ha,_,_,hw,_⟩ := costs (V := V) hd (by omega : 1 ≤ K) hs
  omega

private theorem choice_cost (hk : 4 ≤ K) (hs : K ≤ 2*S) (hv : 2 ≤ V) (hu : V ≤ 2*K) :
    K*S*Nat.clog 2 (V+1) ≤ 84*readerBits K V S := by
  let m := K/4
  let q := min V m
  let b := Nat.log 2 (q+1)
  have hm : K ≤ 7*m := by unfold m; omega
  have hq : 1 ≤ q := by unfold q m; omega
  have hb : 1 ≤ b := Nat.log_pos Nat.one_lt_two (by omega)
  have hl : Nat.clog 2 (V+1) ≤ 6*b := by
    have hp : V ≤ 14*q := by unfold q; omega
    apply le_trans _ (show (b+1)+4 ≤ 6*b by omega)
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    have ht : q+1 < 2^(b+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
    omega
  simp only [readerBits,min_eq_right (show K/4 ≤ S/2 by omega)]
  calc
    _ ≤ 7*m*(2*(S-m))*(6*b) :=
      Nat.mul_le_mul (Nat.mul_le_mul hm (by unfold m; omega)) hl
    _ = 84*(m*(S-m)*b) := by ring

/-- For `2 ≤ d ≤ 4`, `d ≤ V ≤ 2*K`, `4 ≤ K ≤ 2*S` and `S ≤ 2*K`, the window
checker uses at most `48148*lowerAt d K V S` bits on `Within d K V S`. -/
theorem usesBits_readers (hd : 2 ≤ d) (ht : d ≤ 4) (hv : d ≤ V) (hu : V ≤ 2*K)
    (hk : 4 ≤ K) (hs : K ≤ 2*S) (hs' : S ≤ 2*K) :
    (windowChecker d).UsesBits (Within d K V S) (48148*lowerAt d K V S) := by
  apply (usesBits_estimate hd hv (by omega) hs').mono_bits
  obtain ⟨ha,_,_,hw,hr⟩ := costs (V := V) hd (by omega : 1 ≤ K) (by omega : 1 ≤ S)
  have h := (choice_cost hk hs (by omega) hu).trans (Nat.mul_le_mul_left _ hr)
  have hj : Nat.clog 2 (V/d+1) ≤ Nat.clog 2 (V+1) :=
    Nat.clog_mono_right _ (Nat.add_le_add_right (Nat.div_le_self _ _) _)
  have h₁ : K*d*S*Nat.clog 2 (V/d+1) ≤ 336*lowerAt d K V S := by
    calc
      _ ≤ K*4*S*Nat.clog 2 (V+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)) hj
      _ = 4*(K*S*Nat.clog 2 (V+1)) := by ring
      _ ≤ _ := by omega
  have h₂ : K*V*Nat.clog 2 (K+1) ≤ 672*lowerAt d K V S := by
    by_cases e : V*V ≤ K*d*d
    · have := low hd (by omega) hv e
      omega
    have hA := (high hd (by omega : K*d*d < V*V)).trans (Nat.mul_le_mul_left _ hj)
    calc
      _ ≤ K*(4*S)*(2*Nat.clog 2 (V+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hA
      _ = 8*(K*S*Nat.clog 2 (V+1)) := by ring
      _ ≤ _ := by omega
  omega

private theorem rounds_cost (hd : 2 ≤ d) (hv : d ≤ V) (hk : 5 ≤ K)
    (hs : 2 ≤ S) (hs' : S ≤ 2*K) (hu : V ≤ 2*d*S) :
    K*d*S*Nat.clog 2 (V/d+1) ≤ 2880*roundBits d K V S := by
  let m := min (S/2) (K/5)
  let B := K/(5*m)
  let q := min m (V/d)
  let b := Nat.log 2 (q+1)
  have hm : 1 ≤ m := by unfold m; omega
  have hm' : 5*m ≤ K := by unfold m; omega
  have hS : S ≤ 18*m := by unfold m; omega
  have hB : 1 ≤ B := Nat.div_pos hm' (by omega)
  have hK : K ≤ 10*B*m := by
    have h₁ := Nat.div_add_mod K (5*m)
    have h₂ := Nat.mod_lt K (show 0 < 5*m by omega)
    have h₃ : m ≤ m*B := by simpa using Nat.mul_le_mul_left m hB
    rw [Nat.mul_assoc] at h₁
    rw [Nat.mul_assoc,Nat.mul_comm B]
    unfold B at *
    omega
  have hq : 1 ≤ q := le_min hm (Nat.div_pos hv (by omega))
  have hb : 1 ≤ b := Nat.log_pos Nat.one_lt_two (by omega)
  have hl : Nat.clog 2 (V/d+1) ≤ 8*b := by
    have ht : V/d ≤ 2*S := Nat.div_le_of_le_mul (by rw [← Nat.mul_assoc,Nat.mul_comm d]; exact hu)
    have hp : V/d ≤ 36*q := by unfold q; omega
    apply le_trans _ (show (b+1)+6 ≤ 8*b by omega)
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    have he : q+1 < 2^(b+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
    omega
  calc
    _ ≤ 10*B*m*(2*(d-1))*(18*m)*(8*b) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK (by omega)) hS) hl
    _ = 2880*(B*(d-1)*(m*m)*b) := by ring

/-- Assume `2 ≤ d ≤ V`, `5 ≤ K`, `2 ≤ S ≤ 2*K` and `V ≤ 2*d*S`. On
`Within d K V S`, the window checker uses at most `450000*lowerAt d K V S` bits. -/
theorem usesBits_rounds (hd : 2 ≤ d) (hv : d ≤ V) (hk : 5 ≤ K)
    (hs : 2 ≤ S) (hs' : S ≤ 2*K) (hu : V ≤ 2*d*S) :
    (windowChecker d).UsesBits (Within d K V S) (450000*lowerAt d K V S) := by
  apply (usesBits_estimate hd hv (by omega) hs').mono_bits
  obtain ⟨ha,_,_,hw,_⟩ := costs (V := V) hd (by omega : 1 ≤ K) (by omega : 1 ≤ S)
  have hr : roundBits d K V S ≤ lowerAt d K V S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have h₁ := (rounds_cost hd hv hk hs hs' hu).trans (Nat.mul_le_mul_left _ hr)
  have h₂ : K*V*Nat.clog 2 (K+1) ≤ 11520*lowerAt d K V S := by
    by_cases e : V*V ≤ K*d*d
    · have := low hd (by omega) hv e
      omega
    calc
      _ ≤ K*(2*d*S)*(2*Nat.clog 2 (V/d+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (high hd (by omega))
      _ = 4*(K*d*S*Nat.clog 2 (V/d+1)) := by ring
      _ ≤ _ := by omega
  omega

private theorem target_cost {M : ℕ} (hmul : 1 ≤ M) (hd : 2 ≤ d) (hk : 4 ≤ K) (hs : 2 ≤ S)
    (hs' : S ≤ 2*K) (hl : d*S ≤ V) (hu : V ≤ M*K*d) :
    ∃ c, 1 ≤ c ∧ S ≤ 14*2^(c+1) ∧ K*V*c ≤ 128*(M*targetBits d K V S) := by
  let m := min (S/2) (K/4)
  let B := K/4/m
  let c := Nat.log 2 (m+1)
  have hm : 1 ≤ m := by unfold m; omega
  have hS : S ≤ 14*m := by unfold m; omega
  have hc : 1 ≤ c := Nat.log_pos Nat.one_lt_two (by omega)
  have hm' : m ≤ 2^(c+1) := (Nat.le_succ _).trans
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (m+1)).le
  have hK : K ≤ 8*(B*m) := by
    have h₁ := Nat.div_add_mod (K/4) m
    have h₂ := Nat.mod_lt (K/4) hm
    have h₃ : m ≤ m*B := by
      simpa using Nat.mul_le_mul_left m (Nat.div_pos (min_le_right (S/2) (K/4)) hm)
    rw [Nat.mul_comm B]
    unfold B at *
    omega
  have hV : V ≤ 16*M*(min (V/m) (B*(d-1))*m) := by
    rcases le_total (V/m) (B*(d-1)) with e | e
    · rw [min_eq_left e,Nat.mul_comm (V/m)]
      have h₀ : S ≤ d*S := by simpa using Nat.mul_le_mul_right S (show 1 ≤ d by omega)
      have h₁ := Nat.div_add_mod V m
      have h₂ := Nat.mod_lt V hm
      have h₃ : m ≤ m*(V/m) := by
        have hmV : m ≤ V := (show m ≤ S by unfold m; omega).trans (h₀.trans hl)
        simpa using Nat.mul_le_mul_left m (Nat.div_pos hmV hm)
      exact le_trans (by omega : V ≤ 2*(m*(V/m))) (Nat.mul_le_mul_right _ (by omega))
    · rw [min_eq_right e]
      calc
        _ ≤ M*(8*(B*m))*(2*(d-1)) :=
          hu.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) (by omega))
        _ = _ := by ring
  refine ⟨c,hc,hS.trans (Nat.mul_le_mul_left _ hm'),?_⟩
  calc
    _ ≤ 8*(B*m)*(16*M*(min (V/m) (B*(d-1))*m))*c :=
      Nat.mul_le_mul_right c (Nat.mul_le_mul hK hV)
    _ = 128*(M*(min (V/m) (B*(d-1))*(m*(B*m))*c)) := by ring

private theorem ratio {c : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ S) (hl : d*S ≤ V)
    (hc : 1 ≤ c) (hp : S ≤ 14*2^(c+1)) :
    K*d*S*Nat.clog 2 (V/d+1) ≤ 7*(K*V*c) := by
  let a := V/(d*S)
  have h₁ : V/d < S*(a+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.mul_comm _ d,← Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod V (d*S)
    have := Nat.mod_lt V (Nat.mul_pos (show 0 < d by omega) (show 0 < S by omega))
    unfold a
    omega
  have h₂ : Nat.clog 2 (V/d+1) ≤ 6*c+a := by
    have he : S ≤ 2^(6*c) := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < 2)
        (show 4+(c+1) ≤ 6*c by omega))
      rw [Nat.pow_add]
      omega
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    exact Nat.le_trans h₁ (Nat.mul_le_mul he (show a+1 ≤ 2^a from Nat.lt_two_pow_self))
  have h₃ : d*S*a ≤ V := Nat.mul_div_le _ _
  calc
    _ ≤ K*d*S*(6*c+a) := Nat.mul_le_mul_left _ h₂
    _ = 6*(K*(d*S)*c)+K*(d*S*a) := by ring
    _ ≤ 6*(K*V*c)+K*V := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)))
      (Nat.mul_le_mul_left _ h₃)
    _ ≤ _ := by
      have : K*V ≤ K*V*c := by simpa using Nat.mul_le_mul_left (K*V) hc
      omega

/-- For `2 ≤ d`, `4 ≤ K`, `2 ≤ S` and `d*S ≤ V ≤ 2*K*d`, the window
checker uses at most `450000*lowerAt d K V S` bits on `Within d K V S`. -/
theorem usesBits_targets (hd : 2 ≤ d) (hk : 4 ≤ K) (hs : 2 ≤ S)
    (hl : d*S ≤ V) (hu : V ≤ 2*K*d) :
    (windowChecker d).UsesBits (Within d K V S) (450000*lowerAt d K V S) := by
  have hs' : S ≤ 2*K := Nat.le_of_mul_le_mul_right
    (by rw [Nat.mul_comm S]; exact hl.trans hu) (by omega : 0 < d)
  have hv : d ≤ V := (show d ≤ d*S by
    simpa using Nat.mul_le_mul_left d (show 1 ≤ S by omega)).trans hl
  obtain ⟨b,hb,hw,he⟩ := writes hd (by omega) hv hu
  obtain ⟨c,hc,hp,ht⟩ := target_cost (by decide : 1 ≤ 2) hd hk hs hs' hl hu
  have hr : 2*S*min ((K/S+1)*V) (S+3*(K*d)+1) ≤ V*2^(c+b+12) := by
    have hm : S ≤ K*d := hs'.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hd)
    calc
      _ ≤ 2*(14*2^(c+1))*(5*(6*V*2^(b+1))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (by omega)
      _ = 3360*(V*2^(c+b)) := by rw [Nat.pow_add,Nat.pow_succ,Nat.pow_succ]; ring
      _ ≤ _ := by rw [Nat.pow_add _ _ 12,← Nat.mul_assoc V]; omega
  have hr' := ratio (K := K) hd hs hl hc hp
  have hT : targetBits d K V S ≤ lowerAt d K V S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  obtain ⟨h₁,h₂,_,h₃,_⟩ := costs (V := V) hd (by omega : 1 ≤ K) (by omega : 1 ≤ S)
  have h₄ : K*V ≤ K*V*b := by simpa using Nat.mul_le_mul_left (K*V) hb
  apply (usesBits_rank hd hv (by omega) hs' hr).mono_bits
  rw [Nat.mul_add (K*V),Nat.mul_add (K*V),Nat.mul_add (K*V)]
  omega

/-- Let `2 ≤ d`, `4 ≤ K`, `2 ≤ S ≤ 2*K` and `1 ≤ M`. If `d*S ≤ V` and
`K*d ≤ V ≤ M*K*d`, the window checker uses at most `115000*M` times the joint
lower bound at depth `d` on `Within d K V S`. -/
theorem usesBits_scaled {M : ℕ} (hm : 1 ≤ M) (hd : 2 ≤ d) (hk : 4 ≤ K) (hs : 2 ≤ S)
    (hs' : S ≤ 2*K) (hl : d*S ≤ V) (hv : K*d ≤ V) (hu : V ≤ M*K*d) :
    (windowChecker d).UsesBits (Within d K V S) (115000*M*lowerAt d K V S) := by
  obtain ⟨c,hc,hp,ht⟩ := target_cost hm hd hk hs hs' hl hu
  have hr : 2*S*min ((K/S+1)*V) (S+3*(K*d)+1) ≤ V*2^(c+9) := by
    have h : S ≤ K*d := hs'.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hd)
    calc
      _ ≤ 2*(14*2^(c+1))*(5*V) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (by omega)
      _ = 280*(V*2^c) := by rw [Nat.pow_succ]; ring
      _ ≤ _ := by rw [Nat.pow_add _ _ 9,← Nat.mul_assoc V]; omega
  have hr' := ratio (K := K) hd hs hl hc hp
  have hT : targetBits d K V S ≤ lowerAt d K V S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hw := ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M hT))
  obtain ⟨h₁,h₂,_⟩ := costs (V := V) hd (by omega : 1 ≤ K) (by omega : 1 ≤ S)
  have h₃ : lowerAt d K V S ≤ M*lowerAt d K V S := by
    simpa using Nat.mul_le_mul_right (lowerAt d K V S) hm
  have h₄ : K*V ≤ K*V*c := by simpa using Nat.mul_le_mul_left (K*V) hc
  have hdv : d ≤ V := (show d ≤ d*S by
    simpa using Nat.mul_le_mul_left d (show 1 ≤ S by omega)).trans hl
  apply (usesBits_rank hd hdv (by omega) hs' hr).mono_bits
  rw [Nat.mul_add (K*V),Nat.mul_add (K*V),Nat.mul_assoc 115000]
  omega

end IsolationMonitoring.Optimal.CC.Window.All
