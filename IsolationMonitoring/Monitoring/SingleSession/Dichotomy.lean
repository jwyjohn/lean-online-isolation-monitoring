module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.SingleSession.FewKeys
public import IsolationMonitoring.Monitoring.SingleSession.StoreLowerBound

/-!
# The space lower bound on one session

This file puts the results about inputs with one session together. All statements use
writer-first inputs. The statement "the level has the space lower bound" is
`Targets.SpaceLowerBound`: for each `N`, `2 ^ N` inputs with a number of operations that is linear
in `N` are distinguishable in pairs.

## The number of keys

* With one key, only Read Committed has the space lower bound (`spaceLowerBound_iff`).
* The same is true for each fixed number of keys (`spaceLowerBound_keysBelow_iff`).
* If the number of keys has no bound, each level has the space lower bound
  (`spaceLowerBound_anyKeys`).

Thus one key is sufficient for the bound of RC. The levels from Read Atomic to Serializability
have the bound only if the number of keys can grow.

## The number of bits

The space lower bound does not hold for the levels from RA to SER with one key. This does not
mean that a fixed number of bits is sufficient for them. Their memory grows with the number of
values. A clean input with one key and values below `V` has at most `V` transactions that write.
Thus the number of values must grow with the number of transactions that write.

The theorem `dichotomy_bits` compares the levels on the same finite set of inputs, with one key
and values below `2 * N`. A checker for RC needs `N` bits. For the levels from RA to SER,
`⌈log₂ (2 * N + 1)⌉ + 1` bits are sufficient, and the necessary number of bits `b` satisfies
`2 * N ≤ 2 ^ (2 * b)`.

## Main statements

* `le_bits_rc`: a correct checker for RC needs `N` bits on the inputs with one session, one key,
  values below `2 * N`, at most `2 * N` transactions, and at most `2 * N` operations.
* `exists_checker_rc`: a correct checker for RC exists that keeps its states on these inputs in a
  finite number of bits. Thus the hypotheses of `le_bits_rc` can be true.
* `spaceLowerBound_iff`: a level has the space lower bound on inputs with one session and one key
  if and only if the level is RC.
* `dichotomy`: **the summary for one key.**
* `dichotomy_bits`: **the summary for one key, in bits.**
* `spaceLowerBound_keysBelow_iff`: the statement `spaceLowerBound_iff` for a fixed number of keys.
* `dichotomy_keys`: **the summary for the number of keys.**
-/

@[expose] public section

namespace IsolationMonitoring.SingleSession

open History OnlineChecker

variable {I : Level}

/-! ### One key -/

/-- The inputs of the family for RC are small inputs. -/
theorem smallInput_family (N m : ℕ) : SmallInput (2 * N) (2 * N) (family N m) :=
  smallInput_writes nodup_pairValues (fun _ h => mem_pairValues.mp h) length_pairValues.le

/--
**A correct checker for RC needs `N` bits** for its states on the inputs with one session, one
key, values below `2 * N`, at most `2 * N` transactions, and at most `2 * N` operations.

The checker must be correct on inputs with `2 * N + 2` operations. The proof adds one transaction
with two reads to an input of the family.
-/
theorem le_bits_rc {C : OnlineChecker ℕ ℕ} (hC : C.Monitors .rc OneSessionOneKey) {N b : ℕ}
    (hb : C.UsesBits (SmallInput (2 * N) (2 * N)) b) : N ≤ b :=
  hC.le_bits_of_distinguishable (fun m : Fin (2 ^ N) => family N m)
    (fun m => smallInput_family N m)
    (fun m m' hne => distinguishable_family m.isLt m'.isLt fun h => hne (Fin.ext h)) hb

/-- A correct checker for RC exists that keeps its states on the small inputs in a finite number
of bits. The checker keeps the full history. -/
theorem exists_checker_rc (V n : ℕ) : ∃ (C : OnlineChecker ℕ ℕ) (b : ℕ),
    C.Monitors .rc OneSessionOneKey ∧ C.UsesBits (SmallInput V n) b := by
  obtain ⟨b, hb⟩ := (Reference.search .rc).rerun.exists_usesBits_of_finite (finite_smallInput V n)
  exact ⟨_, b, (Reference.search_decides .rc).rerun_monitors.mono fun _ _ => trivial, hb⟩

/-- The store checker is correct for each level from RA to SER on inputs with one session and one
key. -/
theorem storeChecker_monitors_oneKey (hI : .ra ≤ I) :
    (storeChecker ℕ ℕ).Monitors I OneSessionOneKey :=
  (storeChecker_monitors_anyKeys hI).mono fun _ h => ⟨h.1, h.singleSession⟩

/--
**On one session and one key, only RC has the space lower bound.** The levels from RA to SER do not
have it.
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
**The summary for one session and one key.**

* RC has the space lower bound.
* A level from RA to SER does not have the space lower bound. The store checker is correct for this
  level. On inputs with values below `V`, it uses `⌈log₂ (V + 1)⌉ + 1` bits.

The number of bits grows with the number of values `V` (`value_bound`).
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
**The summary for one session and one key, in bits.** Let the inputs have values below `2 * N`, at
most `2 * N` transactions, and at most `2 * N` operations. This set of inputs is finite.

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

/-! ### The number of keys -/

/--
**With a fixed number of keys, only RC has the space lower bound.** The inputs are writer-first and
have one session and keys below `K + 1`.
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
**The summary for the number of keys on one session.** If the number of keys has no bound, each
level has the space lower bound. If the number of keys has a fixed bound, only RC has it. Thus RC
needs one key for the bound, and the levels from RA to SER need a number of keys that grows.

The theorem `store_memory` gives the bits for the levels from RA to SER.
-/
theorem dichotomy_keys (I : Level) :
    Targets.SpaceLowerBound I OneSessionAnyKeys ∧
      ∀ K : ℕ, Targets.SpaceLowerBound I (fun l => OneSessionAnyKeys l ∧ KeysBelow (K + 1) l) ↔
        I = .rc :=
  ⟨spaceLowerBound_anyKeys I, spaceLowerBound_keysBelow_iff⟩

end IsolationMonitoring.SingleSession
