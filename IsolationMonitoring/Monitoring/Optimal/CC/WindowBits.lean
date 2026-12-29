module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowCode
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-!
# Bit bounds for the CC window checker

`usesBits_code` counts the positions and path marks in the code. The bound is independent
of the number of arrivals. `usesBits` uses the expression `(S - 1) * Nat.log 2 d`.
For `1 ≤ K` and `d ≤ V`, `needsBits` in `WindowOptimal` proves this lower bound.
`usesBits_of_window` transfers a code to a checker whose state is a function of
the window state on the measured class. These statements concern codes for reached states.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

/-- The bits in a row of the path table. -/
def rowBits (d K : ℕ) : ℕ := K * d * (K + 1)

/-- The window cells, all rows of the path table and one violation bit. -/
def bits (d K V S : ℕ) : ℕ :=
  K * d * Nat.clog 2 (V + 1) + (S + K * d) * rowBits d K + 1

/-- The part of the comparison bound that is independent of the session limit. -/
def extraBits (d K V : ℕ) : ℕ := bits d K V 1

/-- The input class of the bit bounds is closed under prefixes. -/
theorem within_prefix {d K V S : ℕ} {l p : List (Arrival ℕ ℕ)}
    (h : Admissible.stale d l ∧ NamesBelow S K V l) (hp : p <+: l) :
    Admissible.stale d p ∧ NamesBelow S K V p :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

/-- Each position can contain one value or be empty. There is one row per session and
one per position. The code `none` represents a violation. -/
theorem card_code (d K V S : ℕ) :
    Fintype.card (Option (Code d K V S)) =
      (V + 1) ^ (K * d) * 2 ^ ((S + K * d) * rowBits d K) + 1 := by
  simp [Code, Address, Slot, rowBits]

private theorem code_le (d K V S : ℕ) :
    Fintype.card (Option (Code d K V S)) ≤ 2 ^ bits d K V S := by
  have hv : (V + 1) ^ (K * d) ≤ 2 ^ (K * d * Nat.clog 2 (V + 1)) := by
    rw [Nat.mul_comm (K * d), Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  have h := Nat.mul_le_mul_right (2 ^ ((S + K * d) * rowBits d K)) hv
  rw [← Nat.pow_add] at h
  rw [card_code, bits, Nat.pow_succ]
  have := Nat.two_pow_pos (K * d * Nat.clog 2 (V + 1) + (S + K * d) * rowBits d K)
  omega

/-- On inputs in `Admissible.stale d` with `NamesBelow S K V`, the reached states have
a code of `bits d K V S` bits. For `S > 0`, the class permits any number of empty
transactions in session 0. -/
theorem usesBits_code (d K V S : ℕ) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (bits d K V S) := by
  have hc := code_le d K V S
  rw [← Fintype.card_fin (2 ^ _)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun o => e (Option.map (encode d K V S) o), ?_⟩
  rintro l l' ⟨hw, hn⟩ ⟨hw', hn'⟩ he
  have h := e.injective he
  cases hs : (windowChecker d).run l <;> cases ht : (windowChecker d).run l' <;>
    rw [hs, ht] at h
  · cases h
  · cases h
  · exact congrArg some (encode_inj (fits_run hw hn hs) (fits_run hw' hn' ht) (Option.some.inj h))

/-- If a checker state on `P` is a function of the window state at depth `d`,
each bit bound on the latter states also holds for the former states. -/
theorem usesBits_of_window {d b : ℕ} {P : List (Arrival ℕ ℕ) → Prop}
    {C : OnlineChecker ℕ ℕ} (f : Option State → C.State)
    (hr : ∀ l, P l → C.run l = f ((windowChecker d).run l))
    (hb : (windowChecker d).UsesBits P b) : C.UsesBits P b := by
  classical
  obtain ⟨enc, he⟩ := hb
  let repr := fun s : C.State => if h : ∃ l, P l ∧ C.run l = s then h.choose else []
  have spec (l) (hl : P l) : P (repr (C.run l)) ∧ C.run (repr (C.run l)) = C.run l := by
    unfold repr
    split
    next h => exact h.choose_spec
    next h => exact (h ⟨l, hl, rfl⟩).elim
  refine ⟨fun s => enc ((windowChecker d).run (repr s)), ?_⟩
  intro l r hl hr' h
  obtain ⟨hl', el⟩ := spec l hl
  obtain ⟨hr'', er⟩ := spec r hr'
  rw [← el, ← er, hr _ hl', hr _ hr'', he _ _ hl' hr'' h]

/-- A staleness bound of zero or one needs no bits, even with unrestricted names. -/
theorem usesBits_zero {d : ℕ} (hd : d ≤ 1) :
    (windowChecker d).UsesBits (Admissible.stale d) 0 :=
  ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun l l' _ _ _ =>
    (run_small hd l).trans (run_small hd l').symm⟩

/-- On inputs in `Admissible.stale d` with `NamesBelow S K V`, the coefficient of
`(S - 1) * Nat.log 2 d` in the upper bound is the number of bits in one path row. -/
theorem usesBits (d K V S : ℕ) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (rowBits d K * ((S - 1) * Nat.log 2 d) + extraBits d K V) := by
  by_cases hd : d ≤ 1
  · exact ((usesBits_zero hd).mono (fun _ h => h.1)).mono_bits (Nat.zero_le _)
  apply (usesBits_code d K V S).mono_bits
  have hlog := Nat.log_pos Nat.one_lt_two (show 2 ≤ d by omega)
  have h : S ≤ (S - 1) * Nat.log 2 d + 1 := by
    have := Nat.mul_le_mul_left (S - 1) hlog
    omega
  unfold extraBits bits
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right (rowBits d K) (Nat.add_le_add_right h (K * d))) _) _) ?_
  exact le_of_eq (by ring)

end IsolationMonitoring.Optimal.CC.Window
