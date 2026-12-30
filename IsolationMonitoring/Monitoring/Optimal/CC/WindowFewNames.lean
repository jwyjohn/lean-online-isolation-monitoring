module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewBlind
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewBounds
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewLetters

/-!
# The cost of value names for CC

At depth two, use a pair of blind writes. At larger depths, put one common row
between two tables. The costs of selecting coordinates and of assigning disjoint
alphabets to rows follow from the lower bounds for version orders and write times.

`needsBits_names` applies for every positive session limit and `2 ≤ d ≤ V`.
With these conditions, `1 ≤ K` and `(S + K*d)*(K+1) ≤ Nat.clog 2 (V+1)`,
`tightBits_names` gives factor 402 and additive term zero for the window checker.
Both results count states on `Admissible.stale d` with `NamesBelow S K V`.
The comparison checkers must be correct for CC on all of `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open OnlineChecker

variable {d K V S q a b : ℕ}

private theorem log_card (h : (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b) :
    K*q * Nat.log 2 (a+1) ≤ 2*b + K*q * Nat.clog 2 (K*q+1) := by
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  rw [Nat.mul_comm (K*q),Nat.pow_mul,Nat.pow_add,Nat.mul_comm 2 b,Nat.pow_mul 2 b,Nat.pow_two,
    Nat.mul_comm (K*q),Nat.pow_mul 2 (Nat.clog 2 (K*q+1))]
  refine (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero a)) _).trans
    (h.trans ?_)
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _)

private theorem alphabet (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S)
    (C : OnlineChecker ℕ ℕ) (hc : C.Monitors .cc (Admissible.stale d))
    (hh : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    ∃ q a, q ≤ d ∧ d ≤ 4*q ∧ V+1 ≤ (d+1)*(a+2) ∧
      (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b := by
  rcases hd.eq_or_lt with rfl | hd'
  · refine ⟨1,V-2,by omega,by omega,by omega,?_⟩
    simpa using blind_card C hc hh (show V-2+2 ≤ V by omega) hs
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
  refine ⟨q,a,by omega,by unfold q; omega,?_,values_card C hc hh hn h₁ hs⟩
  have h₃ := Nat.div_add_mod (V-1) q
  have h₄ := Nat.mod_lt (V-1) hq
  have h₅ := Nat.mul_le_mul_right (a+2) (show 2*q+1 ≤ d+1 by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,he] at h₅
  have h₆ := Nat.mul_le_mul_left q h₂
  rw [he]
  omega

/-- Assume `2 ≤ d ≤ V` and `1 ≤ S`. For each checker correct for CC on all of
`Admissible.stale d`, the cost of the value names in a full window is at most
134 times the bits of any code on the inputs there with `NamesBelow S K V`. -/
theorem window_le_bits (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S)
    (C : OnlineChecker ℕ ℕ) (hc : C.Monitors .cc (Admissible.stale d))
    (hh : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    K*d * Nat.clog 2 (V+1) ≤ 134*b := by
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp
  have hw := needsBits_few d K V 1 hv le_rfl hk C hc b
    (hh.mono fun _ h => ⟨h.1,h.2.mono hs le_rfl le_rfl⟩)
  obtain ⟨ht,hu,_⟩ := few_cost hd le_rfl hk
  have h₀ : K*d ≤ K*d * Nat.clog 2 (d+1) := by
    simpa using Nat.mul_le_mul_left (K*d) (show 1 ≤ Nat.clog 2 (d+1) from
      Nat.clog_pos Nat.one_lt_two (by omega))
  obtain ⟨q,a,hq,h₄,ha,he⟩ := alphabet hd hv hs C hc hh
  have log := log_card he
  have h₁ : Nat.clog 2 (K*q+1) ≤ Nat.clog 2 (d+1) + Nat.clog 2 (K+1) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    refine le_trans ?_ (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
      (Nat.le_pow_clog Nat.one_lt_two _))
    have := Nat.mul_le_mul_left K hq
    rw [Nat.mul_comm (d+1),Nat.add_mul,Nat.mul_add K]
    omega
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left K hq) h₁
  rw [Nat.mul_add] at h₂
  have h₃ := Nat.mul_le_mul_left K h₄
  rw [Nat.mul_left_comm K 4] at h₃
  have h₅ := Nat.mul_le_mul_right (Nat.log 2 (a+1)) h₃
  rw [Nat.mul_assoc 4] at h₅
  have hV : Nat.clog 2 (V+1) ≤ Nat.clog 2 (d+1) + (Nat.log 2 (a+1)+1) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    exact ha.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
      (Nat.lt_pow_succ_log_self Nat.one_lt_two (a+1)))
  have h₆ := Nat.mul_le_mul_left (K*d) hV
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h₆
  omega

/-- The cost of the value names divided by 134, rounded up. -/
def nameBits (d K V : ℕ) := (K*d * Nat.clog 2 (V+1) + 133) / 134

/-- Assume `2 ≤ d ≤ V` and `1 ≤ S`. Each checker correct for CC on all of
`Admissible.stale d` needs at least `nameBits d K V` bits on inputs there with
`NamesBelow S K V`. Session 0 writes the rows. The probe uses session 0 at depth
two and session 1 at greater depths. -/
theorem needsBits_names (d K V S : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (nameBits d K V) := by
  intro C hc b hh
  have := window_le_bits hd hv hs C hc hh
  unfold nameBits
  omega

/-- Fix `d ≥ 2`. Let `K` and `S` be positive and `d ≤ V`. Assume
`(S + K*d)*(K+1) ≤ Nat.clog 2 (V+1)`. On `Admissible.stale d` with `NamesBelow S K V`,
the window checker uses at most 402 times `nameBits d K V`, with no additive term.
Each checker correct for CC on all of `Admissible.stale d` needs that lower bound. -/
theorem tightBits_names (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2.2 ∧ d ≤ p.2.1 ∧
          (p.2.2 + p.1*d)*(p.1+1) ≤ Nat.clog 2 (p.2.1+1)}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2.2 p.val.1 p.val.2.1 l)
      (fun p => nameBits d p.val.1 p.val.2.1) 402 0 := by
  constructor
  · intro p
    obtain ⟨hk,hs,hv,h⟩ := p.property
    let K := p.val.1
    let V := p.val.2.1
    let S := p.val.2.2
    apply (usesBits_code d K V S).mono_bits
    have he : (S + K*d) * rowBits d K ≤ K*d * Nat.clog 2 (V+1) := by
      unfold rowBits
      rw [← Nat.mul_assoc,Nat.mul_comm (S + K*d),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ h
    have hp : 0 < K*d * Nat.clog 2 (V+1) :=
      Nat.mul_pos (Nat.mul_pos hk (by omega)) (Nat.clog_pos Nat.one_lt_two (by unfold V; omega))
    change bits d K V S ≤ 402 * nameBits d K V + 0
    unfold bits nameBits
    omega
  · intro p
    exact needsBits_names _ _ _ _ hd p.property.2.2.1 p.property.2.1

end IsolationMonitoring.Optimal.CC.Window.Few
