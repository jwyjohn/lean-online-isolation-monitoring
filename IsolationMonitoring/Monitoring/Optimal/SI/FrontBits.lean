module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCode
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-!
# Space for the SI front checker

Assume no blind overwrite and arrival staleness at most `d`. The keys, values and sessions
are below `K`, `V` and `S`. For positive `S`, the number of arrivals has no bound.
The executable state stores two finite maps on acceptance and `none` on rejection.
A bound of `b` bits gives an injective code for the reached states. Thus the checker
reaches at most `2 ^ b` states on the specified input class.

* `usesBits_code` counts the cells of the two finite arrays.
  In this code, each session has one optional minimum lag per key on acceptance.
* `extraBits` is the part of the upper bound that does not depend on `S`.
* `usesBits` gives an upper bound with coefficient `2 * K` on `(S - 1) * Nat.log 2 d`.
  The count concerns codes for the reached states.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open Staleness Optimal

/-- The code has one window cell per key and lag, one optional minimum lag per role and key,
and one more case for a violation. -/
theorem card_code (d K V S : ℕ) :
    Fintype.card (Code d K V S) =
      (V + 1) ^ (K * d) * (d - 1 + 1) ^ ((S + (K * d + K)) * K) + 1 := by
  simp [Code, Index]

private theorem code_le (d K V S : ℕ) :
    Fintype.card (Code d K V S) ≤
      2 ^ (K * d * Nat.clog 2 (V + 1) + (S + (K * d + K)) * K * Nat.clog 2 d + 1) := by
  have hw : (V + 1) ^ (K * d) ≤ 2 ^ (K * d * Nat.clog 2 (V + 1)) := by
    rw [Nat.mul_comm (K * d), Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  have hd : d - 1 + 1 ≤ 2 ^ Nat.clog 2 d := by
    have := Nat.le_pow_clog Nat.one_lt_two d
    have := Nat.two_pow_pos (Nat.clog 2 d)
    omega
  have hf : (d - 1 + 1) ^ ((S + (K * d + K)) * K) ≤
      2 ^ ((S + (K * d + K)) * K * Nat.clog 2 d) := by
    rw [Nat.mul_comm ((S + (K * d + K)) * K), Nat.pow_mul 2]
    exact Nat.pow_le_pow_left hd _
  rw [card_code, Nat.pow_succ]
  have h := Nat.mul_le_mul hw hf
  rw [← Nat.pow_add] at h
  have := Nat.two_pow_pos (K * d * Nat.clog 2 (V + 1) + (S + (K * d + K)) * K * Nat.clog 2 d)
  omega

/-- Assume no blind overwrite, staleness at most `d` and bounded names.
One flag bit and the bits for two arrays suffice to encode the reached states. -/
theorem usesBits_code (d K V S : ℕ) :
    (checker ℕ ℕ d).UsesBits
      (fun l => (Admissible.noBlindOverwrite l ∧ Fresh d l) ∧ NamesBelow S K V l)
      (K * d * Nat.clog 2 (V + 1) + (S + (K * d + K)) * K * Nat.clog 2 d + 1) := by
  have hc := code_le d K V S
  rw [← Fintype.card_fin (2 ^ _)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun s => e (encode d K V S s), ?_⟩
  rintro l l' ⟨⟨ha, hf⟩, hn⟩ ⟨⟨ha', hf'⟩, hn'⟩ he
  have he' := e.injective he
  cases hs : (checker ℕ ℕ d).run l <;> cases ht : (checker ℕ ℕ d).run l' <;>
    rw [hs, ht] at he'
  · cases he'
  · cases he'
  · exact congrArg some (encode_inj (fits_run ha hf hn hs) (fits_run ha' hf' hn' ht) he')

/-- The part of the space bound that does not depend on the number of sessions. -/
def extraBits (d K V : ℕ) : ℕ :=
  1 + K * d * Nat.clog 2 (V + 1) + (K * d + K) * K * Nat.clog 2 d + 2 * K * Nat.log 2 d

private theorem clog_le_twice_log (d : ℕ) : Nat.clog 2 d ≤ 2 * Nat.log 2 d := by
  by_cases h : d ≤ 1
  · rw [Nat.clog_of_right_le_one h]
    exact Nat.zero_le _
  have := Nat.log_pos Nat.one_lt_two (show 2 ≤ d by omega)
  have := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two d).le
  omega

/-- Assume no blind overwrite, arrival staleness at most `d` and bounded names.
The code for the reached states needs at most `2 * K * ((S - 1) * Nat.log 2 d)` bits
in addition to `extraBits d K V`. -/
theorem usesBits (d K V S : ℕ) :
    (checker ℕ ℕ d).UsesBits
      (fun l => (Admissible.noBlindOverwrite l ∧ Fresh d l) ∧ NamesBelow S K V l)
      (2 * K * ((S - 1) * Nat.log 2 d) + extraBits d K V) := by
  apply (usesBits_code d K V S).mono_bits
  have h : S * K * Nat.clog 2 d ≤ (S - 1 + 1) * K * (2 * Nat.log 2 d) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right K (by omega)) (clog_le_twice_log d)
  rw [Nat.add_mul S, Nat.add_mul]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right h _) _) _) ?_
  unfold extraBits
  exact le_of_eq (by ring)

end IsolationMonitoring.SI.Front
