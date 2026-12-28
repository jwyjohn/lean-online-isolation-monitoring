module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.SingleSession.FewKeys
public import IsolationMonitoring.Monitoring.SingleSession.StoreLowerBound

/-!
# The space lower bound on one session

This file puts the results about inputs with one session together. All statements use
writer-first inputs. The statement "the level has the space lower bound" is
`Targets.SpaceLowerBound`. It says that, for each `N`, `2 ^ N` inputs are distinguishable in pairs.
The number of operations of each input is at most `c * (N + 1)`, for a constant `c`.

## The range of keys

* With one key, only Read Committed has the space lower bound (`spaceLowerBound_iff`).
* Let the keys be below `K + 1`, for a fixed number `K`. Again, only Read Committed has the space
  lower bound (`spaceLowerBound_keysBelow_iff`).
* If the keys have no bound, each level has the space lower bound (`spaceLowerBound_anyKeys` in
  `StoreLowerBound.lean`).

Thus one key is sufficient for the bound of RC. For the levels from Read Atomic to
Serializability, no fixed range of keys is sufficient.

The second statement uses `K + 1` because the range must contain a key. With no key, a transaction
has no operation.

The condition "keys below `K + 1`" is a fixed range of keys. The range is the same for all inputs.
It is not a bound on the number of different keys of one input. The theorems give no count for
inputs that use different sets of at most `K` keys.

## The number of bits

The space lower bound does not hold for the levels from RA to SER with one key. This does not
mean that a fixed number of bits is sufficient for them. Their number of states grows with the
number of values (`value_bound_writes` in `StoreLowerBound.lean`). A clean input with one key and
values below `V` has at most `V` transactions that write. Thus the number of values must grow with
the number of transactions that write.

The theorem `dichotomy_bits` compares the levels on the same finite set of inputs, with one key
and values below `2 * N`. A checker for RC needs `N` bits. For the levels from RA to SER,
`⌈log₂ (2 * N + 1)⌉ + 1` bits are sufficient, and the necessary number of bits `b` satisfies
`2 * N ≤ 2 ^ (2 * b)`.

## Main statements

* `le_bits_rc`: let a checker be correct for RC on the inputs `OneSessionOneKey`. It needs `N` bits
  for its states on the inputs `SmallInput (2 * N) (2 * N)`.
* `exists_checker_rc`: a correct checker for RC exists that keeps its states on these inputs in a
  finite number of bits. Thus the hypotheses of `le_bits_rc` can be true.
* `storeChecker_monitors_oneKey`: the store checker is correct for each level from RA to SER on the
  inputs `OneSessionOneKey`.
* `spaceLowerBound_iff`: a level has the space lower bound on the inputs `OneSessionOneKey` if and
  only if the level is RC.
* `dichotomy`: **the summary for one key.**
* `dichotomy_bits`: **the summary for one key, in bits.**
* `spaceLowerBound_keysBelow_iff`: the statement `spaceLowerBound_iff` for the keys below `K + 1`.
* `dichotomy_keys`: **the summary for the range of keys.**
-/

@[expose] public section

namespace IsolationMonitoring.SingleSession

open OnlineChecker

variable {I : Level}

/-! ### One key -/

/-- The inputs of the family for RC are small inputs. -/
theorem smallInput_family (N m : ℕ) : SmallInput (2 * N) (2 * N) (family N m) :=
  smallInput_writes nodup_pairValues (fun _ h => mem_pairValues.mp h) length_pairValues.le

/--
**A correct checker for RC needs `N` bits.** Let a checker be correct for RC on the inputs
`OneSessionOneKey`. Let it keep its states on the inputs `SmallInput (2 * N) (2 * N)` in `b` bits.
Then `N ≤ b`. These inputs have values below `2 * N`, at most `2 * N` transactions, and at most
`2 * N` operations.

The checker must be correct on inputs with `2 * N + 2` operations. The proof adds one transaction
with two reads to an input of the family.
-/
theorem le_bits_rc {C : OnlineChecker ℕ ℕ} (hC : C.Monitors .rc OneSessionOneKey) {N b : ℕ}
    (hb : C.UsesBits (SmallInput (2 * N) (2 * N)) b) : N ≤ b :=
  hC.le_bits_of_distinguishable (fun m : Fin (2 ^ N) => family N m)
    (fun m => smallInput_family N m)
    (fun m m' hne => distinguishable_family m.isLt m'.isLt fun h => hne (Fin.ext h)) hb

/-- A checker exists that is correct for RC on the inputs `OneSessionOneKey`. It keeps its states on
the inputs `SmallInput V n` in a finite number of bits. The proof uses a checker that keeps the full
history. -/
theorem exists_checker_rc (V n : ℕ) : ∃ (C : OnlineChecker ℕ ℕ) (b : ℕ),
    C.Monitors .rc OneSessionOneKey ∧ C.UsesBits (SmallInput V n) b := by
  obtain ⟨b, hb⟩ := (Reference.search .rc).rerun.exists_usesBits_of_finite (finite_smallInput V n)
  exact ⟨_, b, (Reference.search_decides .rc).rerun_monitors.mono fun _ _ => trivial, hb⟩

/-- The store checker is correct for each level from RA to SER on writer-first inputs with one
session and one key. -/
theorem storeChecker_monitors_oneKey (hI : .ra ≤ I) :
    (storeChecker ℕ ℕ).Monitors I OneSessionOneKey :=
  (storeChecker_monitors_anyKeys hI).mono fun _ h => ⟨h.1, h.singleSession⟩

/--
**On one session and one key, only RC has the space lower bound.** The inputs are writer-first. The
levels from RA to SER do not have the bound.
-/
theorem spaceLowerBound_iff : Targets.SpaceLowerBound I OneSessionOneKey ↔ I = .rc := by
  constructor
  · intro h
    by_contra hne
    have hI : .ra ≤ I := by
      cases I <;> first | exact absurd rfl hne | decide
    exact not_spaceLowerBound hI 1 (h.mono fun l hl => ⟨hl.1.clean, hl.singleSession,
      fun a ha o ho => Nat.lt_one_iff.mpr ((hl.2 a ha).2 o ho)⟩)
  · rintro rfl
    exact spaceLowerBound_rc

/--
**The summary for one session and one key.** The inputs are writer-first.

* RC has the space lower bound.
* A level from RA to SER does not have the space lower bound. The store checker is correct for this
  level. For its states on inputs with key 0 and values below `V`, it uses `⌈log₂ (V + 1)⌉ + 1`
  bits.

The number of states grows with the number of values `V` (`value_bound_writes`).
-/
theorem dichotomy :
    Targets.SpaceLowerBound .rc OneSessionOneKey ∧
      ∀ I : Level, .ra ≤ I →
        ¬ Targets.SpaceLowerBound I OneSessionOneKey ∧
          (storeChecker ℕ ℕ).Monitors I OneSessionOneKey ∧
            ∀ V : ℕ, (storeChecker ℕ ℕ).UsesBits (BoundedInput 1 V) (Nat.clog 2 (V + 1) + 1) := by
  refine ⟨spaceLowerBound_rc, fun I hI => ⟨fun h => ?_, storeChecker_monitors_oneKey hI,
    fun V => ?_⟩⟩
  · rw [spaceLowerBound_iff.mp h] at hI
    exact absurd hI (by decide)
  · have h := storeChecker_usesBits 1 V
    rwa [Nat.one_mul] at h

/--
**The summary for one session and one key, in bits.** Each checker is correct on all inputs
`OneSessionOneKey`. The bits are for its states on the inputs `SmallInput (2 * N) (2 * N)`. These
inputs have values below `2 * N`, at most `2 * N` transactions, and at most `2 * N` operations.
This set of inputs is finite.

* Each correct checker for RC needs `N` bits.
* For each level from RA to SER, the store checker is correct and uses `⌈log₂ (2 * N + 1)⌉ + 1`
  bits.
* For each level from RA to SER, a correct checker that uses `b` bits has `2 * N ≤ 2 ^ (2 * b)`.
-/
theorem dichotomy_bits (N : ℕ) :
    (∀ (C : OnlineChecker ℕ ℕ) (b : ℕ), C.Monitors .rc OneSessionOneKey →
      C.UsesBits (SmallInput (2 * N) (2 * N)) b → N ≤ b) ∧
      ∀ I : Level, .ra ≤ I →
        ((storeChecker ℕ ℕ).Monitors I OneSessionOneKey ∧
          (storeChecker ℕ ℕ).UsesBits (SmallInput (2 * N) (2 * N))
            (Nat.clog 2 (2 * N + 1) + 1)) ∧
          ∀ (C : OnlineChecker ℕ ℕ) (b : ℕ), C.Monitors I OneSessionOneKey →
            C.UsesBits (SmallInput (2 * N) (2 * N)) b → 2 * N ≤ 2 ^ (2 * b) := by
  refine ⟨fun C b hC hb => le_bits_rc hC hb, fun I hI => ⟨⟨storeChecker_monitors_oneKey hI,
    ((dichotomy.2 I hI).2.2 (2 * N)).mono fun _ h => h.2.1⟩, fun C b hC hb => ?_⟩⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  · exact value_bound hI hC (hb.mono fun l h =>
      ⟨h.1, h.2.1, h.2.2.1.trans (by omega), h.2.2.2.trans (by omega)⟩)

/-! ### The range of keys -/

/--
**With the keys below `K + 1`, only RC has the space lower bound.** The inputs are writer-first and
have one session. The number `K` is the same for all inputs. The range contains key 0.
-/
theorem spaceLowerBound_keysBelow_iff (K : ℕ) :
    Targets.SpaceLowerBound I (fun l => OneSessionAnyKeys l ∧ KeysBelow (K + 1) l) ↔ I = .rc := by
  constructor
  · intro h
    by_contra hne
    have hI : .ra ≤ I := by
      cases I <;> first | exact absurd rfl hne | decide
    exact not_spaceLowerBound hI (K + 1) (h.mono fun l hl => ⟨hl.1.1.clean, hl.1.2, hl.2⟩)
  · rintro rfl
    exact spaceLowerBound_rc.mono fun l hl => ⟨⟨hl.1, hl.singleSession⟩,
      fun a ha o ho => ((hl.2 a ha).2 o ho).trans_lt (Nat.succ_pos K)⟩

/--
**The summary for the range of keys on one session.** The inputs are writer-first.

* If the keys have no bound, each level has the space lower bound.
* If the keys are below `K + 1`, for a fixed `K`, a level has the bound if and only if it is RC.

The condition is a fixed range of keys for all inputs. The theorem gives no count for inputs that
use different sets of at most `K` keys.
-/
theorem dichotomy_keys (I : Level) :
    Targets.SpaceLowerBound I OneSessionAnyKeys ∧
      ∀ K : ℕ, Targets.SpaceLowerBound I (fun l => OneSessionAnyKeys l ∧ KeysBelow (K + 1) l) ↔
        I = .rc :=
  ⟨spaceLowerBound_anyKeys I, spaceLowerBound_keysBelow_iff⟩

end IsolationMonitoring.SingleSession
