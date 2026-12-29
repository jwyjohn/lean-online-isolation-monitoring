module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCode
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-!
# The SER window checker and the lower bound in the number of sessions

The checker assumes no blind overwrite and arrival staleness at most `d`.
The bit bounds count states that the checker reaches on `SI.Within d K V S`.
A bound of `b` bits permits at most `2 ^ b` such states, for any number of arrivals.

* `bits` counts the bits for the windows, path minima and rejection flag.
* `usesBits` gives an injective code on the reached states.
* `tightBits` compares the upper bound with the lower bound as the session limit `S` varies.
  The factor is `2 * K` and the additive term `extraBits d K V` is independent of `S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

/-- The bit count for the two arrays and the rejection flag. -/
def bits (d K V S : ℕ) : ℕ :=
  K * d * Nat.clog 2 (V + 1) + (S + (K * d + K)) * K * Nat.clog 2 d + 1

/-- The additive term of the comparison is the bit count for one session. -/
def extraBits (d K V : ℕ) : ℕ := bits d K V 1

/-- One window cell has `V + 1` choices. Each path minimum has `d - 1 + 1` choices.
One additional code records rejection. -/
theorem card_code (d K V S : ℕ) :
    Fintype.card (Code d K V S) =
      (V + 1) ^ (K * d) * (d - 1 + 1) ^ ((S + (K * d + K)) * K) + 1 := by
  simp [Code, Index]

private theorem code_le (d K V S : ℕ) :
    Fintype.card (Code d K V S) ≤ 2 ^ bits d K V S := by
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
  rw [card_code, bits, Nat.pow_succ]
  have h := Nat.mul_le_mul hw hf
  rw [← Nat.pow_add] at h
  have := Nat.two_pow_pos (K * d * Nat.clog 2 (V + 1) + (S + (K * d + K)) * K * Nat.clog 2 d)
  omega

/-- The states reached on `SI.Within d K V S` have a code of `bits d K V S` bits.
This class requires no blind overwrite, staleness at most `d` and bounded names. -/
theorem usesBits (d K V S : ℕ) :
    (checker d).UsesBits (SI.Within d K V S) (bits d K V S) := by
  have hc := code_le d K V S
  rw [← Fintype.card_fin (2 ^ _)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨fun s => e (encode d K V S s), fun _ _ hl hl' he => encode_inj hl hl' (e.injective he)⟩

private theorem clog_le_twice_log (d : ℕ) : Nat.clog 2 d ≤ 2 * Nat.log 2 d := by
  by_cases h : d ≤ 1
  · rw [Nat.clog_of_right_le_one h]
    exact Nat.zero_le _
  have := Nat.log_pos Nat.one_lt_two (show 2 ≤ d by omega)
  have := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two d).le
  omega

/-- The bit count is at most `2 * K * ((S - 1) * Nat.log 2 d)` plus the count for
one session. The lower bound in `tightBits` assumes `1 ≤ K` and `d ≤ V`. -/
theorem bits_le (d K V S : ℕ) :
    bits d K V S ≤ 2 * K * ((S - 1) * Nat.log 2 d) + extraBits d K V := by
  have h : S * K * Nat.clog 2 d ≤
      (S - 1) * K * (2 * Nat.log 2 d) + 1 * K * Nat.clog 2 d := by
    calc
      _ ≤ (S - 1 + 1) * K * Nat.clog 2 d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K (by omega))
      _ ≤ _ := by
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (clog_le_twice_log d)) _
  rw [bits, Nat.add_mul S, Nat.add_mul]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right h _) _) _) ?_
  unfold extraBits bits
  exact le_of_eq (by ring)

/-- Fix `d`, `K ≥ 1` and `V ≥ d`. Vary only the session limit `S`.
Every checker correct for SER on `Admissible.updateStale d` needs at least
`(S - 1) * Nat.log 2 d` bits on `SI.Within d K V S`. The upper bound multiplies this
by `2 * K`, which depends only on the key limit, and adds `extraBits d K V`.
For `d ≥ 2` the bounds are tight in `S` and give linear growth.
The lower bound is zero exactly when `d ≤ 1` or `S ≤ 1`. For `d ≤ 1` the upper bound
is independent of `S`. -/
theorem tightBits (d K V : ℕ) (hk : 1 ≤ K) (hv : d ≤ V) :
    (checker d).TightBits .ser (Admissible.updateStale d) (SI.Within d K V)
      (fun S => (S - 1) * Nat.log 2 d) (2 * K) (extraBits d K V) :=
  ⟨fun S => (usesBits d K V S).mono_bits (bits_le d K V S),
    fun S => LowerBound.needsBits_updateStale (Level.le_ser .cc) d K V S hk hv⟩

end IsolationMonitoring.Optimal.SER.Window
