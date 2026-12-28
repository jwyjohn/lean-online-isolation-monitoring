module

public import IsolationMonitoring.Monitoring.Bits
public import IsolationMonitoring.Monitoring.TwoKeys.Family

/-!
# A linear lower bound on the bits for the two-key family

This file proves the space lower bound for each isolation level. For each `N`, a family of
`2 ^ N` inputs is distinguishable in pairs. Each input of the family has at most `2 * (N + 1)`
operations. A correct checker needs at least `N` bits for its states on the family.

Each input with its distinguishing reader has at most two keys, at most two sessions, and at most
two operations in each transaction. Each writer arrives before its readers. The number of
transactions and the number of different values grow with `N`.

The file `Monitoring/TwoKeys/BitBounds.lean` gives the bound in bits for other sets of inputs.

## Main definitions

* `TwoKeys.bits m`: the bits of the number `m`. The writer `W_i` with `i ≥ 1` uses the bit with
  the index `i - 1`.
* `TwoKeys.family N m`: the member `m` of the family with `2 ^ N` inputs.

## Main statements

The family:

* `TwoKeys.small_family`, `TwoKeys.bounded_family`, `TwoKeys.ops_family_le`: each member of the
  family is small. It has at most `N + 2` transactions, values at most `N`, and at most
  `2 * (N + 1)` operations.
* `TwoKeys.distinguishable_of_first_ne`: two inputs `writers b N` and `writers b' N` are
  distinguishable if the bits have a first difference at a position from 1 to `N`.
* `TwoKeys.distinguishable_of_one_bit`, `TwoKeys.distinguishable_update`: a change of any one of the
  bits at the positions from 1 to `N` gives a distinguishable input.
* `TwoKeys.distinguishable_family`: the members of the family are distinguishable in pairs.
* `TwoKeys.distinguishable_of_first_ne_bounded`, `TwoKeys.distinguishable_family_bounded`: the
  extended inputs are also bounded.
* `TwoKeys.exists_family`: the family and its properties in one statement.

The space lower bound:

* `TwoKeys.spaceLowerBound_small`: the bound for each level on the small inputs.
* `TwoKeys.spaceLowerBound_writerFirst`, `TwoKeys.spaceLowerBound_prefixResolved`,
  `TwoKeys.spaceLowerBound_clean`: the bound on three larger sets of inputs.
* `TwoKeys.spaceLowerBound_weak_holds`, `TwoKeys.spaceLowerBound_strong_holds`: the two claims of
  `Targets.lean`.

The results for a correct online checker:

* `TwoKeys.le_bits_family`: let a checker be correct on a set that contains the small inputs. Then
  it needs `N` bits for its states on the family.
* `TwoKeys.usesBits_family`: each checker keeps its states on the family in `N` bits. Thus the
  bound `N` is exact.
* `TwoKeys.not_finite_small`, `TwoKeys.not_finite_clean`: a checker that is correct on the small
  inputs or on the clean inputs has infinitely many states.
* `TwoKeys.run_writers_ne`: let a checker be correct on the clean inputs. Then a change of one bit
  at a position from 1 to `N` gives a different state.
-/

@[expose] public section

namespace IsolationMonitoring.TwoKeys

open OnlineChecker

variable {I : Level} {b b' : ℕ → Bool} {N i p : ℕ}

/-! ### Distinguishable inputs -/

/--
Let the bits `b` and `b'` agree at the positions `1, .., p` and be different at the position
`p + 1 ≤ N`. Then the two inputs are distinguishable for each level on the small and bounded
inputs. The continuation is the reader `reader (p + 1) (lastY b p)`.
-/
theorem distinguishable_of_first_ne_bounded (I : Level) (h : p < N)
    (hsame : ∀ k, 1 ≤ k → k ≤ p → b k = b' k) (hne : b (p + 1) ≠ b' (p + 1)) :
    Distinguishable I (fun l => Small l ∧ Bounded N l) (writers b N) (writers b' N) := by
  have hy : lastY b p = lastY b' p := lastY_congr hsame
  refine ⟨[reader (p + 1) (lastY b p)], ⟨small_writers_reader h, bounded_writers_reader h⟩, ?_, ?_⟩
  · rw [hy]
    exact ⟨small_writers_reader h, bounded_writers_reader h⟩
  · rw [sat_writers_reader_iff I h, hy, sat_writers_reader_iff I h]
    cases hb : b (p + 1) <;> cases hb' : b' (p + 1) <;> simp_all

/--
Let the bits `b` and `b'` agree at the positions `1, .., p` and be different at the position
`p + 1 ≤ N`. Then the two inputs are distinguishable for each level on the small inputs.
-/
theorem distinguishable_of_first_ne (I : Level) (h : p < N)
    (hsame : ∀ k, 1 ≤ k → k ≤ p → b k = b' k) (hne : b (p + 1) ≠ b' (p + 1)) :
    Distinguishable I Small (writers b N) (writers b' N) :=
  Targets.distinguishable_mono (fun _ hl => hl.1)
    (distinguishable_of_first_ne_bounded I h hsame hne)

/--
**A change of any one of the `N` bits gives a distinguishable input.** Let the bits `b` and `b'` be
different at the position `i` with `1 ≤ i ≤ N`. Let them agree at all other positions from 1 to
`N`. Thus only the transaction `W_i` is different. The two inputs are distinguishable for each
level.
-/
theorem distinguishable_of_one_bit (I : Level) (h₁ : 1 ≤ i) (hN : i ≤ N) (hne : b i ≠ b' i)
    (hsame : ∀ k, 1 ≤ k → k ≤ N → k ≠ i → b k = b' k) :
    Distinguishable I Small (writers b N) (writers b' N) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  exact distinguishable_of_first_ne I hN (fun k hk hp => hsame k hk (by omega) (by omega)) hne

/-- A change of the bit at the position `i` with `1 ≤ i ≤ N` gives a distinguishable input. -/
theorem distinguishable_update (I : Level) (b : ℕ → Bool) (h₁ : 1 ≤ i) (hN : i ≤ N) :
    Distinguishable I Small (writers b N) (writers (Function.update b i (!b i)) N) :=
  distinguishable_of_one_bit I h₁ hN (by simp) fun k _ _ hk => by simp [Function.update_of_ne hk]

/-! ### The family -/

/-- The bits of the number `m`. The position `i ≥ 1` has the bit of `m` with the index `i - 1`. -/
def bits (m : ℕ) : ℕ → Bool := fun i => m.testBit (i - 1)

/-- The family with `2 ^ N` inputs. The member `m` contains the writers `W_0, .., W_N` for the
bits of `m`. -/
def family (N : ℕ) (m : Fin (2 ^ N)) : List (Arrival ℕ ℕ) := writers (bits m) N

/-- Each member of the family is small. -/
theorem small_family (N : ℕ) (m : Fin (2 ^ N)) : Small (family N m) := small_writers _ N

/-- Each member of the family has at most `N + 2` transactions and values at most `N`. -/
theorem bounded_family (N : ℕ) (m : Fin (2 ^ N)) : Bounded N (family N m) := bounded_writers _ N

/-- Each member of the family has at most `2 * (N + 1)` operations. -/
theorem ops_family_le (N : ℕ) (m : Fin (2 ^ N)) :
    (Params.ofTrace (family N m)).ops ≤ 2 * (N + 1) := ops_writers_le _ N

/-- Two different members of the family are distinguishable for each level on the small and
bounded inputs. -/
theorem distinguishable_family_bounded (I : Level) {m m' : Fin (2 ^ N)} (hne : m ≠ m') :
    Distinguishable I (fun l => Small l ∧ Bounded N l) (family N m) (family N m') := by
  obtain ⟨p, hp, hpne, hsame⟩ := exists_first_testBit_ne m.isLt m'.isLt fun h => hne (Fin.ext h)
  exact distinguishable_of_first_ne_bounded I hp (fun k _ hk => hsame (k - 1) (by omega)) hpne

/-- Two different members of the family are distinguishable for each level on the small inputs. -/
theorem distinguishable_family (I : Level) {m m' : Fin (2 ^ N)} (hne : m ≠ m') :
    Distinguishable I Small (family N m) (family N m') :=
  Targets.distinguishable_mono (fun _ hl => hl.1) (distinguishable_family_bounded I hne)

/--
For each level and each `N`, `2 ^ N` small inputs with at most `2 * (N + 1)` operations are
distinguishable in pairs. The continuations also give small inputs.
-/
theorem exists_family (I : Level) (N : ℕ) : ∃ u : Fin (2 ^ N) → List (Arrival ℕ ℕ),
    (∀ i, Small (u i) ∧ (Params.ofTrace (u i)).ops ≤ 2 * (N + 1)) ∧
      ∀ i j, i ≠ j → Distinguishable I Small (u i) (u j) :=
  ⟨family N, fun m => ⟨small_family N m, ops_family_le N m⟩, fun _ _ => distinguishable_family I⟩

/-! ### The space lower bound -/

/--
**The space lower bound on small inputs.** It holds for each level. In these inputs, each writer
arrives before its readers. The inputs have at most two keys, at most two sessions, and at most
two operations in each transaction. The constant is 2.
-/
theorem spaceLowerBound_small (I : Level) : Targets.SpaceLowerBound I Small :=
  ⟨2, fun N => ⟨family N, ops_family_le N, fun _ _ => distinguishable_family I⟩⟩

/-- The space lower bound holds for each level on the writer-first inputs. -/
theorem spaceLowerBound_writerFirst (I : Level) :
    Targets.SpaceLowerBound I Admissible.writerFirst :=
  (spaceLowerBound_small I).mono fun _ h => h.1

/-- The space lower bound holds for each level on the inputs that satisfy
`Admissible.prefixResolved`. -/
theorem spaceLowerBound_prefixResolved (I : Level) :
    Targets.SpaceLowerBound I Admissible.prefixResolved :=
  (spaceLowerBound_writerFirst I).mono fun _ h => h.prefixResolved

/-- The space lower bound holds for each level on the clean inputs. -/
theorem spaceLowerBound_clean (I : Level) : Targets.SpaceLowerBound I Targets.Clean :=
  (spaceLowerBound_small I).mono fun _ h => h.clean

/-- The claim `Targets.spaceLowerBound_weak` is true. -/
theorem spaceLowerBound_weak_holds : Targets.spaceLowerBound_weak :=
  fun I _ => spaceLowerBound_clean I

/-- The claim `Targets.spaceLowerBound_strong` is true. -/
theorem spaceLowerBound_strong_holds : Targets.spaceLowerBound_strong :=
  fun I _ => spaceLowerBound_clean I

/-! ### The results for a correct online checker -/

variable {C : OnlineChecker ℕ ℕ} {A : List (Arrival ℕ ℕ) → Prop} {n : ℕ}

/--
**A correct checker needs at least `N` bits on the family.** Let the set `A` contain the small
inputs. Let the online checker `C` be correct for a level on `A`. If `C` keeps its states on the
family in `n` bits, then `N ≤ n`.
-/
theorem le_bits_family (hA : ∀ l, Small l → A l) (hC : C.Monitors I A)
    (hn : C.UsesBits (fun l => ∃ m, l = family N m) n) : N ≤ n :=
  (hC.mono hA).le_bits_of_distinguishable (family N) (fun m => ⟨m, rfl⟩)
    (fun _ _ => distinguishable_family I) hn

/-- The bound of `le_bits_family` for a checker that is correct on the small inputs. -/
theorem le_bits_family_small (hC : C.Monitors I Small)
    (hn : C.UsesBits (fun l => ∃ m, l = family N m) n) : N ≤ n :=
  le_bits_family (fun _ h => h) hC hn

/-- The bound of `le_bits_family` for a checker that is correct on the clean inputs. -/
theorem le_bits_family_clean (hC : C.Monitors I Targets.Clean)
    (hn : C.UsesBits (fun l => ∃ m, l = family N m) n) : N ≤ n :=
  le_bits_family (fun _ h => h.clean) hC hn

/--
Each online checker keeps its states on the family in `N` bits. Thus the hypothesis of
`le_bits_family` can hold, and the bound `N` is exact.
-/
theorem usesBits_family (C : OnlineChecker ℕ ℕ) (N : ℕ) :
    C.UsesBits (fun l => ∃ m, l = family N m) N :=
  C.usesBits_of_card_le (family N) (Fintype.card_fin _).le

/-- An online checker that is correct for a level on the small inputs has infinitely many
states. -/
theorem not_finite_small (hC : C.Monitors I Small) : ¬ Finite C.State :=
  (spaceLowerBound_small I).not_finite C hC

/--
**No finite state set is sufficient.** An online checker that is correct for a level on the clean
inputs has infinitely many states.
-/
theorem not_finite_clean (hC : C.Monitors I Targets.Clean) : ¬ Finite C.State :=
  (spaceLowerBound_clean I).not_finite C hC

/--
Let the online checker `C` be correct for a level on the clean inputs. A change of the bit at the
position `i` with `1 ≤ i ≤ N` gives a different state.
-/
theorem run_writers_ne (hC : C.Monitors I Targets.Clean) (b : ℕ → Bool) (h₁ : 1 ≤ i)
    (hN : i ≤ N) : C.run (writers b N) ≠ C.run (writers (Function.update b i (!b i)) N) :=
  (hC.mono fun _ h => Small.clean h).run_ne_of_distinguishable (distinguishable_update I b h₁ hN)

end IsolationMonitoring.TwoKeys
