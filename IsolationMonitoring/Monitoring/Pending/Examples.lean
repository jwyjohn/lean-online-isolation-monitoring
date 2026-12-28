module

public import IsolationMonitoring.Monitoring.Pending.Clean

/-!
# Inputs with a late writer

This file contains the concrete inputs that show the limits of a verdict on an input with an
unresolved read. It also contains the counterexamples that show why some conditions of the general
theorems are necessary.

## Main definitions

* `lateRead`: one transaction that reads the value 1 of key 0. No writer of the value arrived.
* `lateWriter`: the transaction that writes the missing value.
* `hiddenRa`: one session with `[r(0, 1), w(0, 2)]` and then `[r(0, 1)]`.
* `hiddenRc`: two sessions that read the missing values 1 and 2 of key 0 in different orders.
* `openSession`: one session with `[r(1, 9), r(0, 1)]` and then `[w(0, 1)]`.
* `inconsistentRead`: the transaction `[w(0, 1), r(0, 2)]`.
* `overwrittenWrite`: the transaction `[w(0, 1), w(0, 2)]` and a reader of the value 1.

## Main statements

Two values are not sufficient:

* `lateRead_satisfied`, `lateRead_violated`: the same transaction `lateWriter` completes
  `lateRead` in two ways. In a new session, it gives a clean input that satisfies all six levels.
  In the session of the reader, it gives a clean input that violates all six levels.
* `lateRead_open`: `lateRead` is open for each level.
* `lateRead_not_exists_bool`: no verdict with two values on `lateRead` is correct for all clean
  extensions.
* `lateRead_not_exists_bool_writer`: the same is true if the only extensions are the arrivals of
  `lateWriter`.
* `lateRead_pending`: let a checker be correct for the final inputs `Clean` and the inputs `B`. If
  `lateRead` is in `B`, then the checker gives `pending` on it.

The simple rule is not complete:

* `hiddenRa_satisfied`, `hiddenRa_doomed`: the history of `hiddenRa` satisfies all six levels, but
  the input is doomed for RA and each stronger level. It is not doomed for RC
  (`hiddenRa_not_doomed_rc`).
* `hiddenRc_satisfied`, `hiddenRc_doomed`: the history of `hiddenRc` satisfies all six levels,
  but the input is doomed for all six levels.
* `hiddenRa_extendable`, `hiddenRc_extendable`: the two inputs have a clean extension.
* `simpleChecker_not_exact`: for each level, the simple checker is not exact.

`Open` and `pending` are different notions:

* `lateRead_resolved_open`, `lateRead_resolved_satisfied`: an open input. Let a checker be correct
  for the final inputs `Clean` and the inputs `B`. If this input is in `B`, then the checker gives
  `satisfied` on it.
* `hiddenRc_doomed`, `hiddenRc_pending`: a doomed input on which a correct checker gives `pending`.

Conditions that are necessary:

* `exactChecker_not_monitors_of_final`: the set `A` of final inputs is a part of the specification.
  If an arrival order replaces `Clean` as the set `A`, then the exact checker is not correct on each
  input.

* `completion_needs_differentiated`: the completion is not the best case if the extension is not
  differentiated.
* `inconsistentRead_doomed`, `inconsistentRead_saturation`: saturation of the completion does not
  decide if an input with no clean extension is doomed.
* `missing_overwritten`: the value of an external read can be missing although a transaction writes
  it. This occurs if the transaction overwrites the value.

Prefixes with no unresolved read:

* `openSession_violated`, `openSession_resolved_prefix`: the history of `openSession` violates all
  six levels, but each prefix of the history with no unresolved read satisfies all six levels.

## The closed core

The closed core of an input is the largest set of arrived transactions with two properties. The set
contains each session predecessor of its members. For each external read of a member, the set
contains a writer: a transaction whose last write of the key has the value of the read. Such a set
is a prefix `H₀` of the history, and `H₀` has no unresolved read. A violation in such a prefix is a
violation in the history if the history is differentiated
(`History.not_sat_of_le`). Thus a rule that examines the closed core reports no input that the
simple rule does not report. The input `openSession` shows that the simple rule reports more inputs.
The exact rule (`doomed_clean_iff`) reports all doomed inputs. For this reason the module does not
define the closed core.
-/

@[expose] public section

namespace IsolationMonitoring.Pending

open History Targets
open Level (rc_le le_ser)

/-! ### Two values are not sufficient -/

/-- One transaction of session 0 reads the value 1 of key 0. The value has no writer. -/
def lateRead : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 1]⟩⟩]

/-- The transaction that writes the missing value of `lateRead`. -/
def lateWriter : Txn ℕ ℕ := ⟨[.write 0 1]⟩

/-- `lateRead` has an unresolved read. -/
theorem lateRead_unresolved : ¬ (ofTrace lateRead).ReadsResolved := by decide +kernel

/-- If the writer arrives in a new session, the input is clean and satisfies all six levels. -/
theorem lateRead_satisfied : Clean (lateRead ++ [⟨1, lateWriter⟩]) ∧
    ∀ I : Level, ofTrace (lateRead ++ [⟨1, lateWriter⟩]) ⊨ I := by
  have h : ofTrace (lateRead ++ [⟨1, lateWriter⟩]) ⊨ .ser := by decide +kernel
  exact ⟨by decide +kernel, fun I => h.mono (le_ser I)⟩

/-- If the writer arrives in the session of the reader, the input is clean and violates all six
levels. The writer is before the reader by write-read and after the reader by session order. -/
theorem lateRead_violated : Clean (lateRead ++ [⟨0, lateWriter⟩]) ∧
    ∀ I : Level, ¬ ofTrace (lateRead ++ [⟨0, lateWriter⟩]) ⊨ I := by
  have h : ¬ ofTrace (lateRead ++ [⟨0, lateWriter⟩]) ⊨ .rc := by decide +kernel
  exact ⟨by decide +kernel, fun I hs => h (hs.mono (rc_le I))⟩

/-- `lateRead` is open for each level. -/
theorem lateRead_open (I : Level) : Open I Clean lateRead :=
  ⟨⟨_, lateRead_satisfied.1, lateRead_satisfied.2 I⟩,
    ⟨_, lateRead_violated.1, lateRead_violated.2 I⟩⟩

/--
**Two values are not sufficient.** For each level, no function from inputs to two verdict values
gives a verdict on `lateRead` that is correct for all clean extensions.
-/
theorem lateRead_not_exists_bool (I : Level) :
    ¬ ∃ V : List (Arrival ℕ ℕ) → Bool, ∀ w, Clean (lateRead ++ w) →
      (V lateRead = true ↔ ofTrace (lateRead ++ w) ⊨ I) :=
  (lateRead_open I).not_exists_bool

/--
**Two values are not sufficient, strong form.** The only permitted extension is one arrival of
the missing writer, in some session. No verdict with two values is correct for these extensions.
Thus the cause is the late writer. A later transaction that does not write the missing value is
not necessary.
-/
theorem lateRead_not_exists_bool_writer (I : Level) :
    ¬ ∃ V : List (Arrival ℕ ℕ) → Bool, ∀ s, Clean (lateRead ++ [⟨s, lateWriter⟩]) →
      (V lateRead = true ↔ ofTrace (lateRead ++ [⟨s, lateWriter⟩]) ⊨ I) := by
  rintro ⟨V, hV⟩
  exact lateRead_violated.2 I ((hV 0 lateRead_violated.1).mp
    ((hV 1 lateRead_satisfied.1).mpr (lateRead_satisfied.2 I)))

/-- **The third value is necessary.** Let a checker be correct for the final inputs `Clean` and the
inputs `B`, and let `B` contain `lateRead`. Then the checker gives `pending` on `lateRead`. -/
theorem lateRead_pending {I : Level} {B : List (Arrival ℕ ℕ) → Prop} {C : Checker ℕ ℕ}
    (h : C.Monitors I Clean B) (hB : B lateRead) : C.verdictAfter lateRead = .pending :=
  h.verdict_pending hB (fun hc => lateRead_unresolved (clean_readsResolved hc))
    (lateRead_open I).not_doomed

/-! ### The simple rule is not complete -/

/--
One session. The first transaction reads the value 1 of key 0 and writes the value 2. The second
transaction reads the value 1. The value 1 has no writer.
-/
def hiddenRa : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.read 0 1, .write 0 2]⟩⟩, ⟨0, ⟨[.read 0 1]⟩⟩]

/-- `hiddenRa` has a clean extension. Thus the statement `hiddenRa_doomed` is not empty. -/
theorem hiddenRa_extendable : Extendable Clean hiddenRa :=
  extendable_clean_iff.mpr (by decide +kernel)

/-- The history of `hiddenRa` satisfies all six levels. Its abstract history has no read. -/
theorem hiddenRa_satisfied (I : Level) : ofTrace hiddenRa ⊨ I := by
  have h : ofTrace hiddenRa ⊨ .ser := by decide +kernel
  exact h.mono (le_ser I)

/--
**The simple rule is not complete.** Each clean extension of `hiddenRa` violates RA and each
stronger level. The writer of the value 1 is before the first transaction by write-read. For the
read of the second transaction, the RA axiom puts the first transaction before that writer.
-/
theorem hiddenRa_doomed {I : Level} (hI : .ra ≤ I) : Doomed I Clean hiddenRa := by
  have h : Doomed .ra Clean hiddenRa := by
    rw [doomed_clean_iff_of_extendable hiddenRa_extendable]
    decide +kernel
  exact h.mono_level hI

/-- `hiddenRa` is not doomed for RC. -/
theorem hiddenRa_not_doomed_rc : ¬ Doomed .rc Clean hiddenRa := by
  rw [doomed_clean_iff_of_extendable hiddenRa_extendable, not_not]
  decide +kernel

/--
Two sessions. The first transaction reads the values 1 and 2 of key 0. The second transaction
reads the values 2 and 1. The two values have no writer.
-/
def hiddenRc : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.read 0 1, .read 0 2]⟩⟩, ⟨1, ⟨[.read 0 2, .read 0 1]⟩⟩]

/-- `hiddenRc` has a clean extension. Thus the statement `hiddenRc_doomed` is not empty. -/
theorem hiddenRc_extendable : Extendable Clean hiddenRc :=
  extendable_clean_iff.mpr (by decide +kernel)

/-- The history of `hiddenRc` satisfies all six levels. Its abstract history has no read. -/
theorem hiddenRc_satisfied (I : Level) : ofTrace hiddenRc ⊨ I := by
  have h : ofTrace hiddenRc ⊨ .ser := by decide +kernel
  exact h.mono (le_ser I)

/-- **The simple rule is not complete for each level.** Each clean extension of `hiddenRc`
violates all six levels. The two readers put the two missing writers in different orders. -/
theorem hiddenRc_doomed (I : Level) : Doomed I Clean hiddenRc := by
  have h : Doomed .rc Clean hiddenRc := by
    rw [doomed_clean_iff_of_extendable hiddenRc_extendable]
    decide +kernel
  exact h.mono_level (rc_le I)

/-- The simple checker gives `pending` on `hiddenRc`. The checker is correct, and the input is
doomed. -/
theorem hiddenRc_pending (I : Level) : (simpleChecker I).verdictAfter hiddenRc = .pending := by
  obtain ⟨hd, hc⟩ := extendable_clean_iff.mp hiddenRc_extendable
  have hr : ¬ (ofTrace hiddenRc).ReadsResolved := by decide +kernel
  simp [simpleChecker, Checker.verdictOf, hd, hc, hiddenRc_satisfied I, hr]

/-- For each level, the simple checker does not report the doomed input `hiddenRc`. -/
theorem simpleChecker_not_exact (I : Level) :
    ¬ (simpleChecker I).Exact I Clean fun _ => True := by
  intro h
  have hv := h.2 hiddenRc trivial (hiddenRc_doomed I)
  rw [hiddenRc_pending] at hv
  exact absurd hv (by decide)

/-! ### An open input with no unresolved read -/

/-- The clean input of `lateRead` and its writer in a new session is open for each level. -/
theorem lateRead_resolved_open (I : Level) :
    Open I Clean (lateRead ++ [⟨1, lateWriter⟩]) := by
  refine open_clean_iff_not_doomed.mpr (not_doomed_iff.mpr ⟨[], ?_⟩)
  rw [List.append_nil]
  exact ⟨lateRead_satisfied.1, lateRead_satisfied.2 I⟩

/-- Let a checker be correct for the final inputs `Clean` and the inputs `B`, and let `B` contain
this open input. Then the checker gives `satisfied` on it. -/
theorem lateRead_resolved_satisfied {I : Level} {B : List (Arrival ℕ ℕ) → Prop}
    {C : Checker ℕ ℕ} (h : C.Monitors I Clean B) (hB : B (lateRead ++ [⟨1, lateWriter⟩])) :
    C.verdictAfter (lateRead ++ [⟨1, lateWriter⟩]) = .satisfied :=
  h.verdict_satisfied (clean_readsResolved lateRead_satisfied.1) lateRead_satisfied.1 hB
    (lateRead_satisfied.2 I)

/-! ### Conditions that are necessary -/

/--
**The final inputs are a part of the specification.** Let each input in `P` satisfy
`Admissible.prefixResolved`. For example, `P` is `Admissible.prefixResolved` or
`Admissible.writerFirst`. If `P` replaces `Clean` as the set `A`, then the exact checker is not
correct on each input.

The checker gives `satisfied` for `lateRead` and its writer in session 1. The writer arrives after
the reader. Thus this input is not in `P`.
-/
theorem exactChecker_not_monitors_of_final (I : Level) {P : List (Arrival ℕ ℕ) → Prop}
    (hP : ∀ l, P l → Admissible.prefixResolved l) :
    ¬ (exactChecker I).Monitors I P fun _ => True := by
  intro h
  have hs := lateRead_resolved_satisfied (exactChecker_exact I).1 trivial
  have hp := hP _ (h.sat_of_satisfied _ trivial hs).1
  exact lateRead_unresolved (hp.of_prefix (List.prefix_append _ _)).readsResolved

/--
**The completion rule needs a differentiated extension.** A differentiated and internally
consistent history `H` has a well-formed extension `H'` that satisfies SER, but the completion of
`H` violates RC. The history `H'` is not differentiated.

In `H`, session 1 has `[r(1, 9), r(0, 1)]` and then `[w(0, 1)]`. In `H'`, session 0 also has
`[w(0, 1), w(1, 9)]`. The resolution of the read of the value 1 finds the writer in session 0
first.
-/
theorem completion_needs_differentiated : ∃ H H' : History ℕ ℕ, H ≤ H' ∧ H.Differentiated ∧
    H.IntConsistent ∧ H'.WellFormed ∧ H' ⊨ .ser ∧ ¬ completion H ⊨ .rc :=
  let l : List (Arrival ℕ ℕ) := [⟨1, ⟨[.read 1 9, .read 0 1]⟩⟩, ⟨1, ⟨[.write 0 1]⟩⟩]
  ⟨ofTrace l, ofTrace (l ++ [⟨0, ⟨[.write 0 1, .write 1 9]⟩⟩]),
    ofTrace_le_of_prefix (List.prefix_append _ _), by decide +kernel⟩

/-- One transaction writes the value 1 of key 0 and then reads the value 2. It is not internally
consistent. -/
def inconsistentRead : List (Arrival ℕ ℕ) := [⟨0, ⟨[.write 0 1, .read 0 2]⟩⟩]

/-- `inconsistentRead` has no clean extension. Thus it is doomed for each level. -/
theorem inconsistentRead_doomed (I : Level) : Doomed I Clean inconsistentRead :=
  doomed_of_not_extendable fun h =>
    absurd (extendable_clean_iff.mp h).2 (by decide +kernel)

/-- **Saturation alone needs an input with a clean extension.** For RC, RA, and CC, saturation
accepts the completion of the doomed input `inconsistentRead`. -/
theorem inconsistentRead_saturation {I : Level} (hI : I ≤ .cc) :
    Reference.saturation I (completion (ofTrace inconsistentRead)) = true := by
  have h : completion (ofTrace inconsistentRead) ⊨ .ser := by decide +kernel
  exact (Reference.saturation_decides hI _ trivial).mpr (h.mono (le_ser I))

/-- One transaction writes the value 1 of key 0 and then writes the value 2. A different
transaction reads the value 1. -/
def overwrittenWrite : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 0 2]⟩⟩, ⟨1, ⟨[.read 0 1]⟩⟩]

/-- The value 1 is missing in `overwrittenWrite`: the write of this value is not the last write of
the key in its transaction. -/
theorem missing_overwritten : missing (ofTrace overwrittenWrite) = [(0, 1)] := by
  decide +kernel

/-! ### Prefixes with no unresolved read -/

/--
One session. The first transaction reads the value 9 of key 1 and the value 1 of key 0. The second
transaction writes the value 1 of key 0. The value 9 has no writer.
-/
def openSession : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.read 1 9, .read 0 1]⟩⟩, ⟨0, ⟨[.write 0 1]⟩⟩]

/-- The history of `openSession` violates all six levels. -/
theorem openSession_violated (I : Level) : ¬ ofTrace openSession ⊨ I := by
  have h : ¬ ofTrace openSession ⊨ .rc := by decide +kernel
  exact fun hs => h (hs.mono (rc_le I))

/--
Each prefix of the history of `openSession` with no unresolved read satisfies all six levels,
because it has no transaction. Thus the simple rule reports a violation that no such prefix
shows.
-/
theorem openSession_resolved_prefix {H₀ : History ℕ ℕ} (h : H₀ ≤ ofTrace openSession)
    (hr : H₀.ReadsResolved) (I : Level) : H₀ ⊨ I := by
  have h₀ : (⟨0, 0⟩ : TxnId) ∉ H₀ := by
    intro hmem
    have htxn : H₀.txn ⟨0, 0⟩ = ⟨[.read 1 9, .read 0 1]⟩ := by
      rw [← txn_of_le h hmem]
      decide +kernel
    have hw := hr ⟨0, 0⟩ (mem_ids.mpr hmem) (1, 9) (by rw [htxn]; decide)
    obtain ⟨t, ht, hv⟩ := writer?_isSome_iff.mp hw
    rw [← txn_of_le h ht] at hv
    exact writer?_eq_none_iff.mp
      (by decide +kernel : (ofTrace openSession).writer? 1 9 = none) t (mem_of_le h ht) hv
  have hle : H₀ ≤ ∅ := by
    intro s
    rw [session_empty, List.prefix_nil]
    by_cases hs : s = 0
    · subst hs
      simpa [mem_def] using h₀
    · have hp := h s
      have hnil : (ofTrace openSession).session s = [] := by
        rw [session_ofTrace]
        simp [openSession, Ne.symm hs]
      rwa [hnil, List.prefix_nil] at hp
  have he : (∅ : History ℕ ℕ) ⊨ .ser := by decide +kernel
  exact (he.mono (le_ser I)).of_le hle (by decide +kernel)

end IsolationMonitoring.Pending
