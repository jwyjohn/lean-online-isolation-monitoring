module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeFew
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeLetters

/-!
# The cost of value names at depth at least three

Use `q = (d-1)/2` rows on each side of the common row. The two codes give a lower
bound on the bits per table. The cost of the projections and the separate alphabets
is at most a constant times the lower bound for one session.

For `3 ≤ d ≤ V` and a positive session limit, `needsBits_letters` gives a lower bound
proportional to the window code. It applies to each checker correct for SI on all of
`Admissible.updateStale d`. The states counted are those on `SI.Within d K V S`.
The test needs an old value, zero and a new value in the same window. At depth
two, `Pair.usesBits` gives a smaller bound than `letterBits` for fixed positive
key and session limits and sufficiently large value limits.

`tightBits_range` combines the value bound with the chain code for `3 ≤ d`,
`1 ≤ S ≤ K` and every `V ≥ 2`. It uses the smaller depth when `V < d`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

variable {d K S V a q b : ℕ} {I : Level}

private theorem log_card (h : (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b) :
    K*q * Nat.log 2 (a+1) ≤ 2*b + K*q * Nat.clog 2 (K*q+1) := by
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  rw [Nat.mul_comm (K*q),Nat.pow_mul,Nat.pow_add,Nat.mul_comm 2 b,Nat.pow_mul 2 b,Nat.pow_two,
    Nat.mul_comm (K*q),Nat.pow_mul 2 (Nat.clog 2 (K*q+1))]
  refine (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero a)) _).trans
    (h.trans ?_)
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _)

private theorem alphabet (hd : 3 ≤ d) (hv : d ≤ V) :
    ∃ q a, 2*q+1 ≤ d ∧ d ≤ 4*q ∧ q*(a+2) < V ∧
      Nat.clog 2 (V+1) ≤ Nat.clog 2 (d+1) + (Nat.log 2 (a+1)+1) := by
  let q := (d-1)/2
  let a := (V-1)/q-2
  have hq : 0 < q := by unfold q; omega
  have h₁ : 2*q+1 ≤ d := by unfold q; omega
  have h₂ : 2 ≤ (V-1)/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have he : a+2 = (V-1)/q := by unfold a; omega
  have hn : q*(a+2) < V := by
    rw [he,Nat.mul_comm]
    have := Nat.div_mul_le_self (V-1) q
    omega
  refine ⟨q,a,h₁,by unfold q; omega,hn,?_⟩
  have hb : V+1 ≤ (d+1)*(a+2) := by
    have h₃ := Nat.div_add_mod (V-1) q
    have h₄ := Nat.mod_lt (V-1) hq
    have h₅ := Nat.mul_le_mul_right (a+2) (show 2*q+1 ≤ d+1 by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,he] at h₅
    have h₆ := Nat.mul_le_mul_left q h₂
    rw [he]
    omega
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact hb.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (a+1)))

/-- For `3 ≤ d ≤ V` and `1 ≤ S`, the lag test and the lower bound for one session
bound the window term by 353 times the code length on `SI.Within d K V S`.
The checker must be correct for `I` on all of `Admissible.updateStale d`. -/
theorem window_le_bits_of (lag : Rows.LagTest I d)
    (few : 1 ≤ K → NeedsBits I (Admissible.updateStale d) (SI.Within d K V 1) (fewBits d K 1))
    (hd : 3 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S)
    (C : OnlineChecker ℕ ℕ) (hc : C.Monitors I (Admissible.updateStale d))
    (hh : C.UsesBits (SI.Within d K V S) b) :
    K*d * Nat.clog 2 (V+1) ≤ 353*b := by
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp
  have hd' : 2 ≤ d := by omega
  have hw := few hk C hc b
    (hh.mono fun _ h => ⟨h.1,h.2.mono hs le_rfl le_rfl⟩)
  have cost := (few_cost hd' le_rfl hk).trans (Nat.mul_le_mul_left 69 hw)
  obtain ⟨q,a,hq,h₄,ha,he⟩ := alphabet hd hv
  have log := log_card (Rows.bound lag C hc hh ha hq hs)
  have hkd := Nat.mul_le_mul_left K (show q ≤ d by omega)
  have h₁ : Nat.clog 2 (K*q+1) ≤ Nat.clog 2 (d+1) + Nat.clog 2 (K+1) + 1 := by
    apply Nat.le_succ_of_le
    apply clog_factor
    rw [Nat.mul_comm (d+1),Nat.add_mul,Nat.mul_add K]
    omega
  have h₂ := (Nat.mul_le_mul hkd h₁).trans cost
  have h₃ := Nat.mul_le_mul_left K h₄
  rw [Nat.mul_left_comm K 4] at h₃
  have h₅ := Nat.mul_le_mul_right (Nat.log 2 (a+1)) h₃
  rw [Nat.mul_assoc 4] at h₅
  have h₆ := Nat.mul_le_mul_left (K*d) he
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h₆
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at cost
  omega

/-- For any code of the states of a correct SI checker on `SI.Within d K V S`,
the window term is at most 353 times its bit count when `3 ≤ d ≤ V` and `1 ≤ S`.
The checker must be correct on all of `Admissible.updateStale d`. -/
theorem window_le_bits (hd : 3 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S)
    (C : OnlineChecker ℕ ℕ) (hc : C.Monitors .si (Admissible.updateStale d))
    (hh : C.UsesBits (SI.Within d K V S) b) :
    K*d * Nat.clog 2 (V+1) ≤ 353*b :=
  window_le_bits_of (fun h sat => lag_probe h (sat.mono (Level.le_ser .si)))
    (needsBits_few d K V 1 (by omega) hv le_rfl) hd hv hs C hc hh

/-- A lower bound from the names of the values in windows of size `d`. -/
def letterBits (d K V : ℕ) := (K*d * Nat.clog 2 (V+1) + 352) / 353

/-- With `3 ≤ d ≤ V` and at least one session, each checker correct for SI on
`Admissible.updateStale d` needs at least `letterBits d K V` bits on `SI.Within d K V S`.
Three positions permit a test of the order of two values relative to zero. -/
theorem needsBits_letters (d K V S : ℕ) (hd : 3 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S) (letterBits d K V) := by
  intro C hc b hh
  have := window_le_bits hd hv hs C hc hh
  unfold letterBits
  omega

/-- Lower bounds from the names and the four families for few sessions. -/
def rangeBits (d K V S : ℕ) :=
  max (letterBits (min d V) K V) (fewBits (min d V) K S)

/-- For `2 ≤ V` and `1 ≤ S ≤ K`, the bounds from few sessions and from letters
imply the combined bound. The letter bound is necessary only when `d ≤ V`. -/
theorem rangeBits_le (hv : 2 ≤ V) (hs : 1 ≤ S) (hk : S ≤ K)
    (hf : fewBits (min d V) K S ≤ b) (hl : d ≤ V → letterBits d K V ≤ b) :
    rangeBits d K V S ≤ b := by
  refine max_le ?_ hf
  rcases le_total d V with h | h
  · rw [min_eq_left h]
    exact hl h
  · rw [min_eq_right h] at hf ⊢
    have hu := (few_cost hv hs hk).trans (Nat.mul_le_mul_left 69 hf)
    rw [Nat.mul_add,Nat.mul_add] at hu
    unfold letterBits
    omega

/-- At depth at least three, let the session limit be positive and at most the key
limit. Allow every value limit of at least two. On `SI.Within d K V S` the SI front
checker has a code within factor 2160 of the lower bound for all checkers correct
for SI on `Admissible.updateStale d`. -/
theorem tightBits_range (d : ℕ) (hd : 3 ≤ d) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ 2 ≤ p.2.2} =>
        SI.Within d p.val.2.1 p.val.2.2 p.val.1)
      (fun p => rangeBits d p.val.2.1 p.val.2.2 p.val.1) 2160 0 := by
  have hd' : 2 ≤ d := by omega
  constructor
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩
    apply (usesBits_few_min d K V S hd' hv hs hk).mono_bits
    change _ ≤ 2160 * rangeBits d K V S + 0
    unfold rangeBits letterBits
    omega
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩ C hc b hh
    exact rangeBits_le hv hs hk (needsBits_few_min d K V S hd' hv hs hk C hc b hh)
      (fun h => needsBits_letters d K V S hd h hs C hc b hh)

end IsolationMonitoring.SI.Front
