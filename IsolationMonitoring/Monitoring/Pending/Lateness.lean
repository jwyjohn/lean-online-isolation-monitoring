module

public import IsolationMonitoring.Monitoring.Pending.Clean

/-!
# A bound on the lateness of writers

An input with an unresolved read can stay open without a limit. This file adds an assumption:
each writer arrives at most `L` arrivals after each of its readers. The first reader gives the
strongest condition. With this assumption, a read that has no writer after `L` more arrivals is
a final violation.

The words "read" and "write" have the meaning of the framework here. A read is an external read,
and a write is the last write of its key in the transaction.

## Main definitions

* `LatenessBound L l`: if the arrival at position `i` reads a value and the arrival at position
  `j` writes it, then `j ≤ i + L`. The definition does not say that a writer exists.
* `CleanWithin L l`: the input `l` is clean and has the lateness bound `L`.
* `Expired L l`: some read of `l` has no writer in `l`, and `L` or more arrivals came after the
  reader.
* `boundedChecker L I`: a checker with three verdict values for the final inputs `CleanWithin L`.
* `expiredRead`: an example of an input with an expired read for the bound 1.

## Main statements

A property of the inputs:

* `Expired.not_extendable`, `Expired.doomed`: **a lateness bound makes a verdict final.** An input
  with an expired read has no extension in `CleanWithin L`. Thus it is doomed for each level.
* `resolved_or_expired`: after `L` or more arrivals, each external read of the old input has a
  writer, or the new input has an expired read.
* `resolved_or_doomed`: after `L` or more arrivals, each external read of the old input has a
  writer, or the new input is doomed for each level.

A property of the checker `boundedChecker`:

* `boundedChecker_monitors`: the checker `boundedChecker L I` is correct on each input.
* `boundedChecker_deadline`: after `L` or more arrivals, each external read of the old input has a
  writer, or `boundedChecker L I` gives `violated`. Not each correct checker has this property:
  the specification permits `pending` while a read has no writer (`expiredRead_defer`).
* `boundedChecker_not_exact`: for the bound 1 and RC, the checker `boundedChecker` is not exact.
  Two missing writers of one key cannot have the same position in the input.
* `boundedChecker_monitors_prefixResolved`, `boundedChecker_monitors_writerFirst`: the checker is
  correct for the inputs of each arrival order. Only the set `B` is smaller. The set `A` stays
  `CleanWithin L`.
* `boundedChecker_toOnline_monitors`: the online checker with two values is correct for the inputs
  in `CleanWithin L`. It has the same two corollaries.

The extreme bounds:

* `cleanWithin_zero_iff`: the clean inputs with the lateness bound 0 are the inputs that satisfy
  `Admissible.prefixResolved`. With this bound, a writer can arrive together with its reader, that
  is, the reader can be the writer.
* `cleanWithin_of_prefixResolved`: an input that satisfies `Admissible.prefixResolved` is in
  `CleanWithin L` for each `L`.
* `writerFirst_iff_lt`: the writer-first inputs are the clean inputs in which the position of each
  writer is less than the position of each of its readers.
* `clean_iff_exists_cleanWithin`: each clean input has some lateness bound.

The example:

* `expiredRead_expired`, `expiredRead_doomed`, `expiredRead_not_doomed`: with the bound 1, the read
  is expired and the example is doomed. With no bound, the example is not doomed.
* `expiredRead_before`: before the last arrival, the example has an extension in `CleanWithin 1`.
-/

@[expose] public section

namespace IsolationMonitoring.Pending

open History Targets

section General

variable {κ ν : Type} [DecidableEq κ] {L L' : ℕ} {l w : List (Arrival κ ν)}

/--
The lateness bound. Let the arrival at position `i` have an external read of the value `v` of key
`k`. Let the arrival at position `j` have `v` as its last write of `k`. Then `j ≤ i + L`.
-/
def LatenessBound (L : ℕ) (l : List (Arrival κ ν)) : Prop :=
  ∀ (i j : ℕ) (a b : Arrival κ ν) (k : κ) (v : ν), l[i]? = some a → l[j]? = some b →
    (k, v) ∈ a.txn.extReads → b.txn.lastWrite k = some v → j ≤ i + L

/--
Some read of the input is expired. The arrival at position `i` has an external read of the value
`v` of key `k`. At least `L` arrivals came after position `i`. No arrival has `v` as its last write
of `k`.
-/
def Expired (L : ℕ) (l : List (Arrival κ ν)) : Prop :=
  ∃ (i : ℕ) (a : Arrival κ ν) (k : κ) (v : ν), l[i]? = some a ∧ i + L < l.length ∧
    (k, v) ∈ a.txn.extReads ∧ ∀ b ∈ l, b.txn.lastWrite k ≠ some v

theorem latenessBound_iff : LatenessBound L l ↔ ∀ x ∈ l.zipIdx, ∀ y ∈ l.zipIdx,
    ∀ kv ∈ x.1.txn.extReads, y.1.txn.lastWrite kv.1 = some kv.2 → y.2 ≤ x.2 + L := by
  constructor
  · intro h x hx y hy kv hkv hv
    exact h x.2 y.2 x.1 y.1 kv.1 kv.2 (List.mem_zipIdx_iff_getElem?.mp hx)
      (List.mem_zipIdx_iff_getElem?.mp hy) hkv hv
  · intro h i j a b k v hi hj hkv hv
    exact h (a, i) (List.mem_zipIdx_iff_getElem?.mpr hi) (b, j)
      (List.mem_zipIdx_iff_getElem?.mpr hj) (k, v) hkv hv

theorem expired_iff : Expired L l ↔ ∃ x ∈ l.zipIdx, x.2 + L < l.length ∧
    ∃ kv ∈ x.1.txn.extReads, ∀ b ∈ l, b.txn.lastWrite kv.1 ≠ some kv.2 := by
  constructor
  · rintro ⟨i, a, k, v, hi, hL, hkv, hb⟩
    exact ⟨(a, i), List.mem_zipIdx_iff_getElem?.mpr hi, hL, (k, v), hkv, hb⟩
  · rintro ⟨x, hx, hL, kv, hkv, hb⟩
    exact ⟨x.2, x.1, kv.1, kv.2, List.mem_zipIdx_iff_getElem?.mp hx, hL, hkv, hb⟩

instance [DecidableEq ν] (L : ℕ) (l : List (Arrival κ ν)) : Decidable (LatenessBound L l) :=
  decidable_of_iff _ latenessBound_iff.symm

instance [DecidableEq ν] (L : ℕ) (l : List (Arrival κ ν)) : Decidable (Expired L l) :=
  decidable_of_iff _ expired_iff.symm

theorem LatenessBound.mono (hL : L ≤ L') (h : LatenessBound L l) : LatenessBound L' l :=
  fun i j a b k v hi hj hkv hv => (h i j a b k v hi hj hkv hv).trans (by omega)

/-- A prefix of an input with a lateness bound has the same bound. -/
theorem LatenessBound.of_append (h : LatenessBound L (l ++ w)) : LatenessBound L l := by
  have key : ∀ {i : ℕ} {a : Arrival κ ν}, l[i]? = some a → (l ++ w)[i]? = some a := by
    intro i a hi
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi]
  exact fun i j a b k v hi hj => h i j a b k v (key hi) (key hj)

/-- With the lateness bound, a writer of an expired read does not arrive later. -/
theorem Expired.no_writer (h : Expired L l) (hb : LatenessBound L (l ++ w)) :
    ∃ a ∈ l ++ w, ∃ kv ∈ a.txn.extReads, ∀ b ∈ l ++ w, b.txn.lastWrite kv.1 ≠ some kv.2 := by
  obtain ⟨i, a, k, v, hi, hL, hkv, hno⟩ := h
  have hi' : (l ++ w)[i]? = some a := by
    rw [List.getElem?_append_left (by omega), hi]
  refine ⟨a, List.mem_of_getElem? hi', (k, v), hkv, fun b hbm hv => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hbm
  have hji := hb i j a b k v hi' hj hkv hv
  rw [List.getElem?_append_left (by omega)] at hj
  exact hno b (List.mem_of_getElem? hj) hv

/-- After `L` or more arrivals, each external read of the old input `l` has a writer, or the new
input has an expired read. -/
theorem resolved_or_expired (hw : L ≤ w.length) :
    (∀ a ∈ l, ∀ kv ∈ a.txn.extReads, ∃ b ∈ l ++ w, b.txn.lastWrite kv.1 = some kv.2) ∨
      Expired L (l ++ w) := by
  refine or_iff_not_imp_right.mpr fun h a ha kv hkv => ?_
  by_contra hno
  push Not at hno
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  refine h ⟨i, a, kv.1, kv.2, ?_, ?_, hkv, hno⟩
  · rw [List.getElem?_append_left hlt, hi]
  · rw [List.length_append]
    omega

end General

variable {L : ℕ} {l w : List (Arrival ℕ ℕ)} {I : Level}

/-- The input is clean, and each writer arrives at most `L` arrivals after each of its readers. -/
def CleanWithin (L : ℕ) (l : List (Arrival ℕ ℕ)) : Prop := Clean l ∧ LatenessBound L l

instance (L : ℕ) (l : List (Arrival ℕ ℕ)) : Decidable (CleanWithin L l) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ### Expired reads -/

/--
**A lateness bound makes a verdict final.** Let some external read of `l` have no writer in `l`. Let
`L` or more arrivals come after the reader. Then no extension of `l` is clean with the lateness
bound `L`.
-/
theorem Expired.not_extendable (h : Expired L l) : ¬ Extendable (CleanWithin L) l := by
  rintro ⟨w, hc, hb⟩
  obtain ⟨a, ha, kv, hkv, hno⟩ := h.no_writer hb
  obtain ⟨b, hbm, hv⟩ := readsResolved_ofTrace_iff.mp (clean_readsResolved hc) a ha kv hkv
  exact hno b hbm hv

/-- An input with an expired read is doomed for each level. -/
theorem Expired.doomed (h : Expired L l) (I : Level) : Doomed I (CleanWithin L) l :=
  doomed_of_not_extendable h.not_extendable

/--
**An unresolved read has a limit.** After `L` or more arrivals, each external read of the old input
`l` has a writer, or the new input is doomed for each level. This is a property of the inputs. It
does not say which verdict a checker gives.
-/
theorem resolved_or_doomed (hw : L ≤ w.length) :
    (∀ a ∈ l, ∀ kv ∈ a.txn.extReads, ∃ b ∈ l ++ w, b.txn.lastWrite kv.1 = some kv.2) ∨
      ∀ I : Level, Doomed I (CleanWithin L) (l ++ w) :=
  (resolved_or_expired hw).imp_right Expired.doomed

/-! ### A checker for a lateness bound -/

/--
The checker for the final inputs `CleanWithin L`. It rejects an input if the exact rule for clean
inputs rejects it, if a writer arrived too late, or if a read is expired.
-/
def boundedChecker (L : ℕ) (I : Level) : Checker ℕ ℕ :=
  .ofFun (Checker.verdictOf fun l => ¬ Doomed I Clean l ∧ LatenessBound L l ∧ ¬ Expired L l)

/-- The checker `boundedChecker L I` is correct on each input. -/
theorem boundedChecker_monitors (L : ℕ) (I : Level) :
    (boundedChecker L I).Monitors I (CleanWithin L) fun _ => True := by
  refine Checker.monitors_ofFun_verdictOf (fun l hl => ?_) (fun l hl hr => ?_)
  · by_cases hd : Doomed I Clean l
    · exact hd.mono_inputs fun _ h => h.1
    by_cases hb : LatenessBound L l
    · by_cases he : Expired L l
      · exact he.doomed I
      · exact absurd ⟨hd, hb, he⟩ hl
    · exact doomed_of_not_extendable fun ⟨_, hw⟩ => hb hw.2.of_append
  · obtain ⟨hd, hc, hs⟩ := not_doomed_clean_iff.mp hl.1
    rw [completion_eq_self hr] at hs
    exact ⟨⟨clean_iff.mpr ⟨hd, hc, hr⟩, hl.2.1⟩, hs⟩

/-- The checker `boundedChecker L I` gives `violated` for each input with an expired read. -/
theorem Expired.boundedChecker_verdictAfter (h : Expired L l) (I : Level) :
    (boundedChecker L I).verdictAfter l = .violated := by
  simp [boundedChecker, Checker.verdictOf, h]

/--
**The deadline of `boundedChecker`.** After `L` or more arrivals, each external read of the old
input `l` has a writer, or the checker `boundedChecker L I` gives `violated`. The specification
`Checker.Monitors` does not give this property to each correct checker.
-/
theorem boundedChecker_deadline (hw : L ≤ w.length) (I : Level) :
    (∀ a ∈ l, ∀ kv ∈ a.txn.extReads, ∃ b ∈ l ++ w, b.txn.lastWrite kv.1 = some kv.2) ∨
      (boundedChecker L I).verdictAfter (l ++ w) = .violated :=
  (resolved_or_expired hw).imp_right fun h => h.boundedChecker_verdictAfter I

/-! ### The extreme bounds -/

/-- Each clean input has some lateness bound. -/
theorem clean_iff_exists_cleanWithin : Clean l ↔ ∃ L, CleanWithin L l := by
  refine ⟨fun h => ⟨l.length, h, fun i j a b k v _ hj _ _ => ?_⟩, fun ⟨_, h⟩ => h.1⟩
  have := (List.getElem?_eq_some_iff.mp hj).1
  omega

/--
**The bound 0.** An input is clean with the lateness bound 0 if and only if it satisfies
`Admissible.prefixResolved`. The bound gives `j ≤ i` for the position `j` of the writer and the
position `i` of the reader. Thus the reader can be the writer.
-/
theorem cleanWithin_zero_iff : CleanWithin 0 l ↔ Admissible.prefixResolved l := by
  constructor
  · rintro ⟨hc, hb⟩
    obtain ⟨hd, hi, hr⟩ := clean_iff.mp hc
    refine ⟨hd, hi, ?_⟩
    rintro p ⟨r, rfl⟩
    rw [readsResolved_ofTrace_iff] at hr ⊢
    intro a ha kv hkv
    obtain ⟨i, hpi⟩ := List.mem_iff_getElem?.mp ha
    have hlt := (List.getElem?_eq_some_iff.mp hpi).1
    obtain ⟨b, hbm, hv⟩ := hr a (List.mem_append_left r ha) kv hkv
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hbm
    have hji := hb i j a b kv.1 kv.2 (by rw [List.getElem?_append_left hlt, hpi]) hj hkv hv
    rw [List.getElem?_append_left (by omega)] at hj
    exact ⟨b, List.mem_of_getElem? hj, hv⟩
  · intro h
    refine ⟨h.clean, fun i j a b k v hia hjb hkv hv => ?_⟩
    by_contra hlt
    -- The prefix that ends with the reader has a writer. The late writer is a second writer.
    have ha : a ∈ l.take (i + 1) := by
      refine List.mem_of_getElem? (i := i) ?_
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self i), hia]
    obtain ⟨c, hc, hcv⟩ := readsResolved_ofTrace_iff.mp
      (h.of_prefix (List.take_prefix (i + 1) l)).readsResolved a ha (k, v) hkv
    have hb : b ∈ l.drop (i + 1) := by
      refine List.mem_of_getElem? (i := j - (i + 1)) ?_
      rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, hjb]
    have hpw := differentiated_ofTrace_iff.mp h.differentiated
    rw [← List.take_append_drop (i + 1) l] at hpw
    exact (List.pairwise_append.mp hpw).2.2 c hc b hb k v hcv hv

/--
**Writer-first inputs by positions.** An input is writer-first if and only if two conditions hold.
The input is clean. The position `j` of each writer is less than the position `i` of each of its
readers. The second condition is the strict form of the lateness bound 0.
-/
theorem writerFirst_iff_lt : Admissible.writerFirst l ↔ Clean l ∧
    ∀ (i j : ℕ) (a b : Arrival ℕ ℕ) (k v : ℕ), l[i]? = some a → l[j]? = some b →
      (k, v) ∈ a.txn.extReads → b.txn.lastWrite k = some v → j < i := by
  rw [Admissible.writerFirst_iff_prefixResolved_and, ← cleanWithin_zero_iff]
  constructor
  · rintro ⟨⟨hc, hb⟩, hown⟩
    refine ⟨hc, fun i j a b k v hi hj hkv hv => ?_⟩
    rcases Nat.lt_or_eq_of_le (hb i j a b k v hi hj hkv hv) with h | h
    · exact h
    · rw [h, Nat.add_zero, hi, Option.some.injEq] at hj
      exact absurd hv (hj ▸ hown a (List.mem_of_getElem? hi) (k, v) hkv)
  · rintro ⟨hc, hlt⟩
    refine ⟨⟨hc, fun i j a b k v hi hj hkv hv => (hlt i j a b k v hi hj hkv hv).le⟩, ?_⟩
    intro a ha kv hkv hv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    exact Nat.lt_irrefl i (hlt i i a a kv.1 kv.2 hi hi hkv hv)

/-! ### The bounded checker on a smaller set of inputs -/

/-- An input that satisfies `Admissible.prefixResolved` is clean and has each lateness bound. -/
theorem cleanWithin_of_prefixResolved (L : ℕ) (h : Admissible.prefixResolved l) :
    CleanWithin L l :=
  ⟨h.clean, (cleanWithin_zero_iff.mpr h).2.mono (Nat.zero_le L)⟩

/-- The bounded checker is correct for the inputs that satisfy `Admissible.prefixResolved`. Only the
set `B` is smaller. The set `A` stays `CleanWithin L`: each extension in `CleanWithin L` counts for
`Doomed`. -/
theorem boundedChecker_monitors_prefixResolved (L : ℕ) (I : Level) :
    (boundedChecker L I).Monitors I (CleanWithin L) Admissible.prefixResolved :=
  (boundedChecker_monitors L I).mono fun _ _ => trivial

/-- The bounded checker is correct for the writer-first inputs. Only the set `B` is smaller. The set
`A` stays `CleanWithin L`: each extension in `CleanWithin L` counts for `Doomed`. -/
theorem boundedChecker_monitors_writerFirst (L : ℕ) (I : Level) :
    (boundedChecker L I).Monitors I (CleanWithin L) Admissible.writerFirst :=
  (boundedChecker_monitors_prefixResolved L I).mono fun _ h => h.prefixResolved

/-- The bounded checker with two values is a correct online checker for the inputs in
`CleanWithin L`. The specification `OnlineChecker.Monitors` has one set of inputs and does not use
extensions. -/
theorem boundedChecker_toOnline_monitors (L : ℕ) (I : Level) :
    (boundedChecker L I).toOnline.Monitors I (CleanWithin L) :=
  (boundedChecker_monitors L I).toOnline_monitors (fun _ h => clean_readsResolved h.1)
    fun _ _ => trivial

/-- The bounded checker with two values is a correct online checker for the inputs that satisfy
`Admissible.prefixResolved`. The proof uses the checker with three values and the final inputs
`CleanWithin L`. -/
theorem boundedChecker_toOnline_monitors_prefixResolved (L : ℕ) (I : Level) :
    (boundedChecker L I).toOnline.Monitors I Admissible.prefixResolved :=
  (boundedChecker_toOnline_monitors L I).mono fun _ => cleanWithin_of_prefixResolved L

/-- The bounded checker with two values is a correct online checker for the writer-first inputs. The
proof uses the checker with three values and the final inputs `CleanWithin L`. -/
theorem boundedChecker_toOnline_monitors_writerFirst (L : ℕ) (I : Level) :
    (boundedChecker L I).toOnline.Monitors I Admissible.writerFirst :=
  (boundedChecker_toOnline_monitors_prefixResolved L I).mono fun _ h => h.prefixResolved

/-! ### An example -/

/--
The first transaction reads the value 1 of key 0. The second transaction writes a different key.
No writer of the value 1 arrived.
-/
def expiredRead : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 1]⟩⟩, ⟨1, ⟨[.write 1 5]⟩⟩]

/-- The read of the example is expired for the bound 1. -/
theorem expiredRead_expired : Expired 1 expiredRead := by decide +kernel

/-- With the bound 1, the example is doomed for each level. -/
theorem expiredRead_doomed (I : Level) : Doomed I (CleanWithin 1) expiredRead :=
  expiredRead_expired.doomed I

/-- With no lateness bound, the example is not doomed. Thus the bound is necessary for the
verdict. -/
theorem expiredRead_not_doomed (I : Level) : ¬ Doomed I Clean expiredRead := by
  have h : ¬ Doomed .ser Clean expiredRead := by decide +kernel
  exact fun hd => h (hd.mono_level (Level.le_ser I))

/-- Before the last arrival, the example has an extension in `CleanWithin 1`. Thus the number of
arrivals in the definition of `Expired` is necessary. -/
theorem expiredRead_before : Extendable (CleanWithin 1) (expiredRead.take 1) :=
  ⟨[⟨1, ⟨[.write 0 1]⟩⟩], by decide +kernel⟩

/-- A correct checker for the bound 1 that gives `pending` on the example, although the read is
expired. Thus the deadline is a property of `boundedChecker` and not of the specification. -/
theorem expiredRead_defer (I : Level) :
    (boundedChecker 1 I).defer.Monitors I (CleanWithin 1) (fun _ => True) ∧
      (boundedChecker 1 I).defer.verdictAfter expiredRead = .pending := by
  have hr : ¬ (ofTrace expiredRead).ReadsResolved := by decide +kernel
  exact ⟨(boundedChecker_monitors 1 I).defer, by simp [Checker.defer_verdictAfter, hr]⟩

/--
The checker `boundedChecker` is not exact. One transaction reads two missing values of key 0. With
the bound 1, the two writers must have the same position. This is not possible, but the reads are
not expired.
-/
theorem boundedChecker_not_exact :
    ¬ (boundedChecker 1 .rc).Exact .rc (CleanWithin 1) fun _ => True := by
  intro h
  have hv : (boundedChecker 1 .rc).verdictAfter [⟨0, ⟨[.read 0 1, .read 0 2]⟩⟩] = .violated := by
    refine h.2 _ trivial (doomed_of_not_extendable ?_)
    rintro ⟨w, hc, hb⟩
    have hr := readsResolved_ofTrace_iff.mp (clean_readsResolved hc)
      ⟨0, ⟨[.read 0 1, .read 0 2]⟩⟩ (by simp)
    -- Each writer is at position 1.
    have key : ∀ v, (0, v) ∈ (⟨[.read 0 1, .read 0 2]⟩ : Txn ℕ ℕ).extReads →
        ∃ b, w[0]? = some b ∧ b.txn.lastWrite 0 = some v := by
      intro v hkv
      obtain ⟨b, hbm, hbv⟩ := hr (0, v) hkv
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hbm
      have hj₁ := hb 0 j _ b 0 v rfl hj hkv hbv
      match j, hj₁ with
      | 0, _ =>
        simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact absurd hbv (by simp [Txn.lastWrite, Txn.bufAux])
      | 1, _ => exact ⟨b, by simpa using hj, hbv⟩
    obtain ⟨b, hb₁, hv₁⟩ := key 1 (by decide)
    obtain ⟨c, hc₁, hv₂⟩ := key 2 (by decide)
    rw [hb₁, Option.some.injEq] at hc₁
    subst hc₁
    simp [hv₁] at hv₂
  exact absurd hv (by decide +kernel)

end IsolationMonitoring.Pending
