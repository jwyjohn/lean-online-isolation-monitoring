module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewCode
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewProbes
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeEstimate

/-!
# Bit bounds for the CC window checker with few sessions

Use the largest of three lower bounds. They count the orders of versions, the times
of writes and the paths in blocks of keys. For `1 ≤ S ≤ K` and `2 ≤ d ≤ V`, these
bounds pay for the bits of a position, a key and one bit per session at each cell.

`tightBits_few` compares the original checker with every checker correct for CC
on all of `Admissible.stale d` when `V = d`. The factor is 1332.
`tightBits_ratio` permits `1 ≤ M` and `d ≤ V ≤ M*d`. Its factor is
`M * (1332 + 18 * Nat.clog 2 M)`. Both results have additive term zero.
They count states on the admissible inputs with `NamesBelow S K V`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open OnlineChecker

variable {d K V S M : ℕ}

/-- The largest of the counts in bits for version orders, write times and block paths. -/
def fewBits (d K S : ℕ) : ℕ :=
  max (K * Nat.log 2 (Nat.factorial d))
    (max ((d-1)*(K/2)*Nat.log 2 (K/2+1)) ((K/S)*(d-1)*(S/2)^2))

/-- Assume `d ≤ V` and `1 ≤ S ≤ K`. Each checker correct for CC on
all of `Admissible.stale d` needs `fewBits d K S` bits on the inputs there
with `NamesBelow S K V`. Orders and times use session 0 and probes in session 1.
Blocks use sessions below `2*(S/2)` and probes in session `2*(S/2)`. -/
theorem needsBits_few (d K V S : ℕ) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (fewBits d K S) := by
  intro C hc b hb
  have hp : K/S*(2*(S/2)) ≤ K :=
    (Nat.mul_le_mul_left _ (show 2*(S/2) ≤ S by omega)).trans (Nat.div_mul_le_self K S)
  refine max_le ?_ (max_le (needsBits_times d (K/2) K V S (by omega) hs hv C hc b hb)
    (needsBits_blocks d (K/S) (S/2) K V S hp (by omega) hv C hc b hb))
  have ha : ∀ l : List (Arrival ℕ ℕ), Admissible.updateStale d l → Admissible.stale d l :=
    fun _ h => ⟨h.1.1,h.2⟩
  exact LowerBound.needsBits_windows (le_refl Level.cc) (hs.trans hk) hs hv C (hc.mono ha)
    b (hb.mono fun l h => ⟨ha l h.1,h.2⟩)

private theorem half_log {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n+1) ≤ 3 * Nat.log 2 (n/2+1) := by
  have h : Nat.clog 2 (n+1) ≤ Nat.log 2 (n/2+1) + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_succ]
    have := Nat.lt_pow_succ_log_self Nat.one_lt_two (n/2+1)
    omega
  have := Nat.log_pos Nat.one_lt_two (show 2 ≤ n/2+1 by omega)
  omega

private theorem window_cost (hd : 2 ≤ d) :
    d * Nat.clog 2 (d+1) ≤ 9 * Nat.log 2 (Nat.factorial d) := by
  let t := d/2
  have hp : t * Nat.log 2 (t+1) ≤ Nat.log 2 (Nat.factorial d) := by
    apply Nat.le_log_of_pow_le Nat.one_lt_two
    rw [Nat.mul_comm t,Nat.pow_mul]
    have hh := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)) t
    have hm := Nat.mul_le_mul_right ((t+1)^t) (Nat.factorial_pos t)
    rw [Nat.one_mul] at hm
    exact hh.trans (hm.trans (Nat.factorial_mul_pow_le_factorial.trans
      (Nat.factorial_le (by unfold t; omega))))
  calc
    _ ≤ 3*t * (3 * Nat.log 2 (t+1)) := Nat.mul_le_mul (by unfold t; omega) (half_log hd)
    _ = 9 * (t * Nat.log 2 (t+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 9 hp

/-- For `2 ≤ d` and `1 ≤ S ≤ K`, the costs of a lag, a key and one bit per session
at each cell are at most 9, 18 and 36 times `fewBits d K S`, respectively. -/
theorem few_cost (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K) :
    K*d * Nat.clog 2 (d+1) ≤ 9 * fewBits d K S ∧
    K*d * Nat.clog 2 (K+1) ≤ 18 * fewBits d K S ∧
    K*d*S ≤ 36 * fewBits d K S := by
  have hw : K * Nat.log 2 (Nat.factorial d) ≤ fewBits d K S := le_max_left _ _
  have ht : (d-1)*(K/2)*Nat.log 2 (K/2+1) ≤ fewBits d K S :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : K/S*(d-1)*(S/2)^2 ≤ fewBits d K S :=
    le_trans (le_max_right _ _) (le_max_right _ _)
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
  refine ⟨ha,?_,?_⟩
  · by_cases h : K = 1
    · subst K
      rw [show Nat.clog 2 (1+1) = 1 by decide,Nat.mul_one]
      omega
    calc
      _ ≤ 3*(K/2) * (2*(d-1)) * (3 * Nat.log 2 (K/2+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (half_log (by omega))
      _ = 18 * ((d-1)*(K/2)*Nat.log 2 (K/2+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 18 ht
  · by_cases h : S = 1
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

private theorem log_prod {x a b : ℕ} (h : x ≤ a*b) :
    Nat.clog 2 x ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact h.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
    (Nat.le_pow_clog Nat.one_lt_two _))

/-- For `1 ≤ d ≤ V` and `1 ≤ S ≤ K`, a code for the original window checker on
`Admissible.stale d` with `NamesBelow S K V` costs at most `K*V` times the sum of
two value costs, one key cost and `36*S` bits. -/
theorem usesBits_few (d K V S : ℕ) (hd : 1 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (K*V * (2 * Nat.clog 2 (V+1) + Nat.clog 2 (K+1) + 36*S)) := by
  let L := SI.Front.chainLength V K S
  obtain ⟨hl,hu⟩ := SI.Front.length_bounds V hs hk
  have hn : 1 ≤ K*V := Nat.mul_le_mul (hs.trans hk) (hd.trans hv)
  have hL : 0 < L := Nat.mul_pos (Nat.succ_pos _) (hd.trans hv)
  apply (usesBits_chains d K V S L hL hl).mono_bits
  have hp : 2*S*(2*S)*(2*L) ≤ 16*(K*V*S) := by
    calc
      _ = 8*S*(S*L) := by ring
      _ ≤ 8*S*(2*(K*V)) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  have h₁ : 2*S*L+1 ≤ 4*((K+1)*(V+1)) := by
    change S*L ≤ 2*(K*V) at hu
    rw [Nat.mul_assoc 2,Nat.add_mul,Nat.mul_add K]
    omega
  have h₂ := log_prod h₁
  rw [show Nat.clog 2 4 = 2 by decide] at h₂
  have h₃ := log_prod (le_refl ((K+1)*(V+1)))
  have h₄ := Nat.mul_le_mul_left (K*V) (h₂.trans (Nat.add_le_add_left h₃ _))
  have h₅ := Nat.mul_le_mul_right (Nat.clog 2 (V+1)) (Nat.mul_le_mul_left K hv)
  have h₆ : K*V ≤ K*V*S := by simpa using Nat.mul_le_mul_left (K*V) hs
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm _ 2] at h₄
  unfold chainBits
  rw [Nat.mul_comm S (K*V),Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (K*V) 2,
    Nat.mul_left_comm (K*V) 36]
  omega

private theorem scaled (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K)
    (hm : 1 ≤ M) (hV : V ≤ M*d) :
    K*V * (2 * Nat.clog 2 (V+1) + Nat.clog 2 (K+1) + 36*S) ≤
      M * (1332 + 18 * Nat.clog 2 M) * fewBits d K S := by
  obtain ⟨ha,hb,hc⟩ := few_cost hd hs hk
  have hn : K*d ≤ 9 * fewBits d K S := by
    have := Nat.mul_le_mul_left (K*d) (show 1 ≤ Nat.clog 2 (d+1) from
      Nat.clog_pos Nat.one_lt_two (by omega))
    rw [Nat.mul_one] at this
    exact this.trans ha
  have hlog := log_prod (show V+1 ≤ M*(d+1) by rw [Nat.mul_succ]; omega)
  have hv := Nat.mul_le_mul_left K hV
  rw [Nat.mul_left_comm] at hv
  refine (Nat.mul_le_mul hv (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 hlog) _) _)).trans ?_
  rw [Nat.mul_assoc M,Nat.mul_assoc M]
  apply Nat.mul_le_mul_left
  have hm' := Nat.mul_le_mul_left (Nat.clog 2 M) hn
  rw [Nat.mul_left_comm _ 9] at hm'
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (K*d) 2,Nat.mul_left_comm (K*d) 36,
    Nat.mul_add,Nat.mul_comm (K*d) (Nat.clog 2 M),Nat.add_mul,Nat.mul_assoc 18]
  omega

/-- Fix `d ≥ 2`. For `1 ≤ S ≤ K` and `V = d`, the window checker uses at most
1332 times `fewBits d K S` on `Admissible.stale d` with `NamesBelow S K d`.
Each checker correct for CC on all of `Admissible.stale d` needs at least that
lower bound. The additive term is zero. -/
theorem tightBits_few (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2 p.val.1 d l)
      (fun p => fewBits d p.val.1 p.val.2) 1332 0 := by
  refine ⟨fun p => ?_,fun p => needsBits_few _ _ _ _ le_rfl p.property.1 p.property.2⟩
  apply (usesBits_few d _ d _ (by omega) le_rfl p.property.1 p.property.2).mono_bits
  simpa using scaled hd p.property.1 p.property.2 (le_refl 1) (Nat.one_mul d).ge

/-- Fix `d ≥ 2` and `M ≥ 1`. For `1 ≤ S ≤ K` and `d ≤ V ≤ M*d`, compare the window
checker with every checker correct for CC on all of `Admissible.stale d`.
Count states on the inputs there with `NamesBelow S K V`. The lower bound is
`fewBits d K S`, the factor is `M * (1332 + 18 * Nat.clog 2 M)` and the additive term is zero. -/
theorem tightBits_ratio (d M : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ M) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ × ℕ // 1 ≤ p.2.2 ∧ p.2.2 ≤ p.1 ∧ d ≤ p.2.1 ∧ p.2.1 ≤ M*d}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2.2 p.val.1 p.val.2.1 l)
      (fun p => fewBits d p.val.1 p.val.2.2) (M * (1332 + 18 * Nat.clog 2 M)) 0 := by
  constructor
  · intro p
    obtain ⟨hs,hk,hv,hV⟩ := p.property
    exact (usesBits_few d _ _ _ (by omega) hv hs hk).mono_bits (scaled hd hs hk hm hV)
  · intro p
    obtain ⟨hs,hk,hv,_⟩ := p.property
    exact needsBits_few _ _ _ _ hv hs hk

end IsolationMonitoring.Optimal.CC.Window.Few
