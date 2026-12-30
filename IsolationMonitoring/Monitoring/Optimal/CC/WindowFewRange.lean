module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewLiveBits
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewSparseBits
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewWrites

/-!
# Value limits at least the depth with a bounded number of sessions

Use the largest lower bound from orders, times, blocks, value names and writes
by the same transaction. With `m = K/2` and `a = m*(d-1)`, the last family uses
`n = min V a` target values. Each target key and value has `a/n` possible writers
or no writer.

`usesBits_range` bounds the cost of the window checker by `952*S` times this
lower bound for `1 ≤ S ≤ K` and `2 ≤ d ≤ V`. For any fixed positive limit `M`
on `S`, `tightBits_range` gives factor `952*M` with no additive term.
This factor grows with `M`.
The comparison covers all checkers correct for CC on all of `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open OnlineChecker

variable {d K V S M : ℕ}

/-- A lower bound in bits for the choice of a source transaction or no write for
each target key and value. Round the binary logarithm down for each choice.
The bound is zero when the key limit permits no pair of keys. -/
def writeBits (d K V : ℕ) :=
  let a := K/2*(d-1)
  let n := min V a
  K/2*n * Nat.log 2 (a/n+1)

/-- The maximum of the lower bounds for few sessions, value names and joint writes. -/
def rangeBits (d K V S : ℕ) :=
  max (fewBits d K S) (max (nameBits d K V) (writeBits d K V))

/-- Assume `2 ≤ d ≤ V` and `1 ≤ S ≤ K`. Each checker correct for CC on all of
`Admissible.stale d` needs at least `rangeBits d K V S` bits on the inputs there
with `NamesBelow S K V`. The blocks use sessions below `2*(S/2)` and probe in
session `2*(S/2)`. The other families use session 0. Their probes use session
0 or 1, or sessions 1, 2 and 3 for joint writes. -/
theorem needsBits_range (d K V S : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (rangeBits d K V S) := by
  intro C hc b hh
  refine max_le (needsBits_few _ _ _ _ hv hs hk C hc b hh)
    (max_le (needsBits_names _ _ _ _ hd hv hs C hc b hh) ?_)
  by_cases he : K = 1
  · simp [writeBits,he]
  let a := K/2*(d-1)
  let n := min V a
  have hn : 0 < n := lt_min (by omega) (Nat.mul_pos (by omega) (by omega))
  exact needsBits_writes d K V S (K/2) (d-1) n (a/n) (by omega) (by omega)
    (by omega) hn (min_le_left _ _) (Nat.mul_div_le a n) hs C hc b hh

private theorem product (hd : 2 ≤ d) (hk : 2 ≤ K) :
    K*d ≤ 6*(K/2*(d-1)) := by
  calc
    _ ≤ 3*(K/2)*(2*(d-1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

private theorem base_cost (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K) :
    K*d * Nat.clog 2 (V+1) ≤ 134 * rangeBits d K V S ∧
    K*d ≤ 9 * rangeBits d K V S ∧
    K*d * Nat.clog 2 (d+1) ≤ 9 * rangeBits d K V S ∧
    K*d * Nat.clog 2 (K+1) ≤ 18 * rangeBits d K V S := by
  obtain ⟨ha,hb,_⟩ := few_cost hd hs hk
  have hc : K*d ≤ K*d * Nat.clog 2 (d+1) := by
    simpa using Nat.mul_le_mul_left (K*d) (show 1 ≤ Nat.clog 2 (d+1) from
      Nat.clog_pos Nat.one_lt_two (by omega))
  unfold rangeBits nameBits
  omega

private theorem dense_cost (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K)
    (hv : K/2*(d-1) ≤ V) :
    K*d * (2 * Nat.clog 2 (V+1) + 38*K*S) ≤ 952*S * rangeBits d K V S := by
  obtain ⟨ha,hb,_⟩ := base_cost (V := V) hd hs hk
  have hw : K*d*K ≤ 18 * rangeBits d K V S := by
    by_cases he : K = 1
    · rw [he] at hb ⊢
      omega
    have hp : 0 < K/2*(d-1) := Nat.mul_pos (by omega) (by omega)
    have he' : writeBits d K V = K/2*(K/2*(d-1)) := by
      simp [writeBits,min_eq_right hv,Nat.div_self hp,show Nat.log 2 (1+1) = 1 by decide]
    calc
      _ ≤ 6*(K/2*(d-1))*(3*(K/2)) := Nat.mul_le_mul (product hd (by omega)) (by omega)
      _ = 18 * writeBits d K V := by rw [he']; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm : rangeBits d K V S ≤ S * rangeBits d K V S := by
    simpa using Nat.mul_le_mul_right (rangeBits d K V S) hs
  have hp := Nat.mul_le_mul_left S hw
  rw [Nat.mul_left_comm S 18] at hp
  rw [Nat.mul_add,Nat.mul_left_comm (K*d) 2,Nat.mul_assoc 38,Nat.mul_left_comm (K*d) 38,
    ← Nat.mul_assoc (K*d) K,Nat.mul_comm (K*d*K),Nat.mul_assoc 952]
  omega

private theorem small_values (hd : 2 ≤ d) (hv : d ≤ V) (hk : 2 ≤ K)
    (ha : V ≤ K/2*(d-1)) :
    let J := Nat.log 2 (K/2*(d-1)/V+1)
    1 ≤ J ∧ 2*(K*d) ≤ V*2^(J+5) ∧ K+1 ≤ V*2^(J+4) ∧
      K*V*J ≤ 3 * writeBits d K V := by
  let a := K/2*(d-1)
  let J := Nat.log 2 (a/V+1)
  have hV : 0 < V := by omega
  have hq : 1 ≤ a/V := (Nat.le_div_iff_mul_le hV).mpr (by simpa using ha)
  have h₀ : 1 ≤ J := Nat.log_pos Nat.one_lt_two (by omega)
  have h₁ : a < V*(a/V+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod a V
    have := Nat.mod_lt a hV
    omega
  have h₂ : a < V*2^(J+1) := h₁.trans (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_pow_succ_log_self Nat.one_lt_two _) hV)
  rw [Nat.pow_succ,← Nat.mul_assoc] at h₂
  have h₃ : K*d ≤ 6*a := product hd hk
  have h₄ : K ≤ K*d := by simpa using Nat.mul_le_mul_left K (show 1 ≤ d by omega)
  refine ⟨h₀,?_,?_,?_⟩
  · change 2*(K*d) ≤ V*2^(J+5)
    rw [Nat.pow_add,← Nat.mul_assoc V]; omega
  · change K+1 ≤ V*2^(J+4)
    rw [Nat.pow_add,← Nat.mul_assoc]; omega
  · simp only [writeBits,min_eq_left ha]
    rw [← Nat.mul_assoc 3,← Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private theorem key_cost {B J : ℕ} (hs : 1 ≤ S) (hj : 1 ≤ J) (hb : S*B ≤ 2*V) :
    K * (3*(2*S)*(2*S)*B*(J+5+2) + 2*S*B*(S+1)) ≤ 200*(S*(K*V*J)) := by
  have hp : S+1 ≤ 2*S*J := by
    have := Nat.mul_le_mul_left (2*S) hj
    omega
  calc
    _ ≤ K * (3*(2*S)*(2*S)*B*(8*J) + 2*S*B*(2*S*J)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul_left _ hp))
    _ = 100*(S*(K*(S*B)*J)) := by ring
    _ ≤ 100*(S*(K*(2*V)*J)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)))
    _ = _ := by ring

private theorem within_sparse (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ K)
    (hk' : 2 ≤ K) (ha : V ≤ K/2*(d-1)) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (952*S * rangeBits d K V S) := by
  let J := Nat.log 2 (K/2*(d-1)/V+1)
  obtain ⟨hj,h₁,h₂,h₃⟩ := small_values hd hv hk' ha
  have h₄ : K*V*J ≤ 3 * rangeBits d K V S :=
    h₃.trans (Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h₅ := Nat.mul_le_mul_left S h₄
  rw [Nat.mul_left_comm S 3] at h₅
  rw [Nat.mul_assoc 952]
  by_cases hSV : S ≤ V
  · let L := SI.Front.chainLength d K S
    let B := SI.Front.chainLength 1 V S
    obtain ⟨hl,hu⟩ := SI.Front.length_bounds d hs hk
    obtain ⟨hb,he⟩ := SI.Front.length_bounds 1 hs hSV
    rw [Nat.mul_one] at hb he
    have hL : 0 < L := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hB : 0 < B := Nat.mul_pos (Nat.succ_pos _) Nat.one_pos
    have hsize : L ≤ B*2^(J+5) := by
      apply Nat.le_of_mul_le_mul_left _ hs
      rw [← Nat.mul_assoc]
      exact hu.trans (h₁.trans (Nat.mul_le_mul_right _ hb))
    apply (usesBits_sparse d K V S L B (J+5) hL hl hB hb hsize).mono_bits
    have hp : Nat.clog 2 (2*S*L+1) ≤
        2 + (Nat.clog 2 (K+1) + Nat.clog 2 (d+1)) := by
      apply Nat.clog_le_of_le_pow
      rw [Nat.pow_add,Nat.pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_left (2^2) (Nat.mul_le_mul
        (Nat.le_pow_clog Nat.one_lt_two _) (Nat.le_pow_clog Nat.one_lt_two _)))
      change S*L ≤ 2*(K*d) at hu
      rw [Nat.mul_assoc 2,Nat.add_mul,Nat.mul_add K]
      omega
    have hc := Nat.mul_le_mul_left (K*d) hp
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_two] at hc
    have hkey := key_cost (K := K) (J := J) (B := B) hs hj he
    obtain ⟨hn,hd',hlag,hkey'⟩ := base_cost (V := V) hd hs hk
    have hm : rangeBits d K V S ≤ S * rangeBits d K V S := by
      simpa using Nat.mul_le_mul_right (rangeBits d K V S) hs
    have hpos : 1 ≤ K*d := Nat.mul_le_mul (hs.trans hk) (show 1 ≤ d by omega)
    unfold sparseBits
    omega
  · apply (usesBits_few d K V S (by omega) hv hs hk).mono_bits
    have hval : Nat.clog 2 (V+1) ≤ S :=
      (Nat.clog_le_of_le_pow (show V+1 ≤ 2^V from Nat.lt_two_pow_self)).trans (by omega)
    have hp : Nat.clog 2 (K+1) ≤ S + (J+4) := by
      apply Nat.clog_le_of_le_pow
      rw [Nat.pow_add]
      exact h₂.trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans
        ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hval)))
    have hJ : J ≤ S*J := by simpa using Nat.mul_le_mul_right J hs
    have hS : S ≤ S*J := by simpa using Nat.mul_le_mul_left S hj
    calc
      _ ≤ K*V * (44*(S*J)) := Nat.mul_le_mul_left _ (by omega)
      _ = 44*(S*(K*V*J)) := by ring
      _ ≤ _ := by omega

/-- For `2 ≤ d ≤ V` and `1 ≤ S ≤ K`, the window checker uses at most `952*S`
times `rangeBits d K V S` bits on `Admissible.stale d` with `NamesBelow S K V`. -/
theorem usesBits_range (d K V S : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (952*S * rangeBits d K V S) := by
  rcases le_total (K/2*(d-1)) V with h | h
  · exact (usesBits_live_few _ _ _ _ (by omega) hv hs hk).mono_bits (dense_cost hd hs hk h)
  · have hk' : 2 ≤ K := by
      by_contra! hn
      rw [show K/2 = 0 by omega,Nat.zero_mul] at h
      omega
    exact within_sparse hd hv hs hk hk' h

/-- Fix `d ≥ 2` and `M ≥ 1`. Assume `1 ≤ S ≤ K`, `S ≤ M` and `d ≤ V`.
On `Admissible.stale d` with `NamesBelow S K V`, the window checker uses at most
`952*M` times `rangeBits d K V S`, with no additive term. Each checker correct
for CC on all of `Admissible.stale d` needs at least `rangeBits d K V S` bits there.
The condition `1 ≤ M` keeps the index type nonempty. For example, `(K,V,S) = (1,d,1)`
meets the limits. -/
theorem tightBits_range (d M : ℕ) (hd : 2 ≤ d) (_hm : 1 ≤ M) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ × ℕ // 1 ≤ p.2.2 ∧ p.2.2 ≤ p.1 ∧ p.2.2 ≤ M ∧ d ≤ p.2.1}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2.2 p.val.1 p.val.2.1 l)
      (fun p => rangeBits d p.val.1 p.val.2.1 p.val.2.2) (952*M) 0 := by
  constructor
  · intro p
    obtain ⟨hs,hk,hS,hv⟩ := p.property
    have h := Nat.mul_le_mul_left 952 hS
    exact (usesBits_range _ _ _ _ hd hv hs hk).mono_bits (Nat.mul_le_mul_right _ h)
  · intro p
    obtain ⟨hs,hk,_,hv⟩ := p.property
    exact needsBits_range _ _ _ _ hd hv hs hk

end IsolationMonitoring.Optimal.CC.Window.Few
