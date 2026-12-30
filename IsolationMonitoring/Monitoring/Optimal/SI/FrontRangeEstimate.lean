module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeBlocks
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeCode
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeGroups
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountValues

/-!
# Bounds when there are at least as many keys as sessions

Take the largest of the lower bounds for window orders, times within a block,
paths within blocks and groups of readers. For `2 ≤ d ≤ V` and `1 ≤ S ≤ K`, each
checker correct for SI on `Admissible.updateStale d` needs at least this many bits
on `SI.Within d K V S`.

`usesBits_few` bounds the code of the states of the front checker for every
`V` when `2 ≤ d` and `1 ≤ S ≤ K`. It counts the value names in the windows
separately. The other data use at most `1807 * fewBits d K S` bits.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

variable {d K S V : ℕ}

/-- The maximum of four lower bounds when the session limit is small. -/
def fewBits (d K S : ℕ) : ℕ :=
  max (K * Nat.log 2 (Nat.factorial d))
    (max ((d-1)*(K/2)*Nat.log 2 (K/2+1))
      (max ((K/S)*(d-1)*(S/2)^2) (S*(K/2)*Nat.log 2 (K/(2*S)+1))))

/-- For `2 ≤ d ≤ V` and `1 ≤ S ≤ K`, every checker correct for SI on
`Admissible.updateStale d` needs at least `fewBits d K S` bits on `SI.Within d K V S`. -/
theorem needsBits_few (d K V S : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S) (fewBits d K S) := by
  intro C hc b hb
  have hi : Level.cc ≤ .si := by decide
  have hp : K/S*(2*(S/2)) ≤ K :=
    (Nat.mul_le_mul_left _ (show 2*(S/2) ≤ S by omega)).trans (Nat.div_mul_le_self K S)
  have hg : K/(2*S)*S + K/2 ≤ K := by
    have := Nat.div_mul_le_self K (2*S)
    rw [Nat.mul_left_comm] at this
    omega
  exact max_le (Optimal.LowerBound.needsBits_windows hi (hs.trans hk) hs hv C hc b hb)
    (max_le (needsBits_times d (K/2) K V S (by omega) hs hv C hc b hb)
      (max_le (needsBits_blocks d (K/S) (S/2) K V S hp (by omega) hv C hc b hb)
        (needsBits_groups d (K/(2*S)) (K/2) K V S hd hg hs hv C hc b hb)))

private theorem half_log (n : ℕ) :
    Nat.clog 2 (n+1) ≤ Nat.log 2 (n/2+1) + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_succ]
  have := Nat.lt_pow_succ_log_self Nat.one_lt_two (n/2+1)
  omega

private theorem window_cost (hd : 2 ≤ d) :
    d * Nat.clog 2 (d+1) ≤ 9 * Nat.log 2 (Nat.factorial d) := by
  let t := d/2
  have hp : t * Nat.log 2 (t+1) ≤ Nat.log 2 (Nat.factorial d) := by
    apply Nat.le_log_of_pow_le Nat.one_lt_two
    rw [Nat.mul_comm t, Nat.pow_mul]
    have hh := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)) t
    have hm := Nat.mul_le_mul_right ((t+1)^t) (Nat.factorial_pos t)
    rw [Nat.one_mul] at hm
    exact hh.trans (hm.trans (Nat.factorial_mul_pow_le_factorial.trans
      (Nat.factorial_le (by unfold t; omega))))
  have hl : Nat.clog 2 (d+1) ≤ 3 * Nat.log 2 (t+1) := by
    have := Nat.log_pos Nat.one_lt_two (show 2 ≤ t+1 by unfold t; omega)
    have hh := half_log d
    unfold t at *
    omega
  calc
    _ ≤ 3*t * (3 * Nat.log 2 (t+1)) := Nat.mul_le_mul (by unfold t; omega) hl
    _ = 9 * (t * Nat.log 2 (t+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 9 hp

/-- Assume `2 ≤ d` and `1 ≤ S ≤ K`. The total cost of the depth, key and session
limits for all `K*d` window cells is at most `69 * fewBits d K S`. -/
theorem few_cost (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K) :
    K*d * (Nat.clog 2 (d+1) + Nat.clog 2 (K+1) + S) ≤ 69 * fewBits d K S := by
  have hw : K * Nat.log 2 (Nat.factorial d) ≤ fewBits d K S := le_max_left _ _
  have ht : (d-1)*(K/2)*Nat.log 2 (K/2+1) ≤ fewBits d K S :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : K/S*(d-1)*(S/2)^2 ≤ fewBits d K S :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have ha : K*d * Nat.clog 2 (d+1) ≤ 9 * fewBits d K S := by
    rw [Nat.mul_assoc]
    have := Nat.mul_le_mul_left K (window_cost hd)
    rw [Nat.mul_left_comm K 9] at this
    exact this.trans (Nat.mul_le_mul_left 9 hw)
  have hn : K*d ≤ 9 * fewBits d K S := by
    have := Nat.mul_le_mul_left (K*d) (show 1 ≤ Nat.clog 2 (d+1) from
      Nat.clog_pos Nat.one_lt_two (by omega))
    rw [Nat.mul_one] at this
    exact this.trans ha
  have hc : K*d * Nat.clog 2 (K+1) ≤ 24 * fewBits d K S := by
    have h₁ := Nat.mul_le_mul_left (K*d) (half_log K)
    rw [Nat.mul_add] at h₁
    by_cases h : K = 1
    · subst K
      rw [show Nat.clog 2 (1+1) = 1 by decide,Nat.mul_one]
      omega
    have h₂ : K*d ≤ 6*((d-1)*(K/2)) := by
      have h' := Nat.mul_le_mul (show K ≤ 3*(K/2) by omega) (show d ≤ 2*(d-1) by omega)
      exact h'.trans (le_of_eq (by ring))
    have h₃ := Nat.mul_le_mul_right (Nat.log 2 (K/2+1)) h₂
    rw [Nat.mul_assoc 6] at h₃
    omega
  have hp : K*d*S ≤ 36 * fewBits d K S := by
    by_cases h : S = 1
    · subst S
      rw [Nat.mul_one]
      omega
    have ha' : K ≤ 2*(K/S)*S := by
      have := Nat.div_add_mod K S
      have := Nat.mod_lt K hs
      rw [Nat.mul_assoc,Nat.mul_comm (K/S)]
      have he := Nat.mul_le_mul_left S (show 1 ≤ K/S from (Nat.le_div_iff_mul_le hs).mpr
        (by simpa using hk))
      rw [Nat.mul_one] at he
      omega
    have h₂ : S ≤ 3*(S/2) := by omega
    calc
      _ ≤ (2*(K/S)*(3*(S/2))) * (2*(d-1)) * (3*(S/2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (ha'.trans (Nat.mul_le_mul_left _ h₂)) (by omega)) h₂
      _ = 36 * (K/S*(d-1)*(S/2)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 36 hb
  rw [Nat.mul_add,Nat.mul_add]
  omega

/-- The chain length used for `1 ≤ S ≤ K`. -/
def chainLength (d K S : ℕ) := (K/S+1)*d

/-- With `1 ≤ S ≤ K`, the total length of `S` chains is between one and two
times the number of cells. -/
theorem length_bounds (d : ℕ) (hs : 1 ≤ S) (hk : S ≤ K) :
    K*d ≤ S * chainLength d K S ∧ S * chainLength d K S ≤ 2*(K*d) := by
  have he := Nat.div_add_mod K S
  have := Nat.mod_lt K hs
  unfold chainLength
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ (by rw [Nat.mul_add,Nat.mul_one]; omega),
    Nat.mul_le_mul_right _ (by rw [Nat.mul_add,Nat.mul_one]; omega)⟩

private theorem log_prod {x a b : ℕ} (h : x ≤ a*b) :
    Nat.clog 2 x ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact h.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
    (Nat.le_pow_clog Nat.one_lt_two _))

private theorem groups_cost (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K) :
    2*S*(S+K) * Nat.clog 2 (chainLength d K S + 1) ≤
      8*(K*d*S) + 12*fewBits d K S := by
  have hg : S*(K/2)*Nat.log 2 (K/(2*S)+1) ≤ fewBits d K S :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h₁ : Nat.clog 2 (chainLength d K S + 1) ≤ Nat.log 2 (K/(2*S)+1) + 2*d := by
    have h₂ := half_log (K/S)
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm S 2] at h₂
    have h₃ : Nat.clog 2 (d+1) ≤ d := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    have h₄ : chainLength d K S + 1 ≤ (K/S+1)*(d+1) := by
      unfold chainLength
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add_left (Nat.succ_pos _) _
    have := log_prod h₄
    omega
  have h₂ : 2*S*(S+K) ≤ 4*S*K := by
    exact (Nat.mul_le_mul_left (2*S) (show S+K ≤ 2*K by omega)).trans (le_of_eq (by ring))
  have h₃ : 4*S*K * Nat.log 2 (K/(2*S)+1) ≤ 12 * fewBits d K S := by
    by_cases h : K = 1
    · have : K/(2*S) = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    calc
      _ ≤ 4*S*(3*(K/2)) * Nat.log 2 (K/(2*S)+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 12 * (S*(K/2)*Nat.log 2 (K/(2*S)+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 12 hg
  have h₄ := Nat.mul_le_mul h₂ h₁
  rw [Nat.mul_add (4*S*K),show 4*S*K*(2*d) = 8*(K*d*S) by ring] at h₄
  omega

/-- At depth at least two, with `1 ≤ S ≤ K`, the layout and all the path data
cost at most a constant times `fewBits`. The bound leaves the window cost explicit. -/
theorem chain_estimate (V : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K) :
    chainBits d K V S (chainLength d K S) ≤
      K*d * Nat.clog 2 (V+1) + 1807 * fewBits d K S := by
  let L := chainLength d K S
  have hu : S * L ≤ 2*(K*d) := (length_bounds d hs hk).2
  have he := few_cost hd hs hk
  rw [Nat.mul_add,Nat.mul_add] at he
  have hn : K*d ≤ K*d*S := by simpa using Nat.mul_le_mul_left (K*d) hs
  have hp : 1 ≤ K*d := Nat.mul_le_mul (hs.trans hk) (show 1 ≤ d by omega)
  have h₁ : 2*S*(2*S)*(2*L) ≤ 16*(K*d*S) := by
    calc
      _ = 8*S*(S*L) := by ring
      _ ≤ 8*S*(2*(K*d)) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  have h₂ : K*d * Nat.clog 2 (2*S*L+1) ≤ 138 * fewBits d K S := by
    have h₃ : 2*S*L+1 ≤ 4*((K+1)*(d+1)) := by
      rw [Nat.mul_assoc 2,Nat.add_mul,Nat.mul_add K]
      omega
    have h₄ := log_prod h₃
    rw [show Nat.clog 2 4 = 2 by decide] at h₄
    have h₅ := log_prod (le_refl ((K+1)*(d+1)))
    have h₆ := Nat.mul_le_mul_left (K*d) (h₄.trans (Nat.add_le_add_left h₅ _))
    rw [Nat.mul_add,Nat.mul_add] at h₆
    omega
  have h₃ := groups_cost hd hs hk
  change chainBits d K V S L ≤ _
  change 2*S*(S+K) * Nat.clog 2 (L+1) ≤ _ at h₃
  unfold chainBits
  omega

/-- For `1 ≤ S ≤ K`, `2 ≤ d` and every `V`, the states of the SI front checker
on `SI.Within d K V S` have an injective code. It uses `K*d * Nat.clog 2 (V+1)`
bits for the windows and at most `1807 * fewBits d K S` bits for the other data. -/
theorem usesBits_few (d K V S : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S)
      (K*d * Nat.clog 2 (V+1) + 1807 * fewBits d K S) :=
  (usesBits_chains d K V S (chainLength d K S)
    (Nat.mul_pos (Nat.succ_pos _) (by omega)) (length_bounds d hs hk).1).mono_bits
      (chain_estimate V hd hs hk)

end IsolationMonitoring.SI.Front
