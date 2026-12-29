module

public import IsolationMonitoring.Monitoring.Trace

/-!
# Inputs without a late writer

This file defines an assumption about the arrival order of an online checker. No writer arrives
after one of its readers. A writer of `(k, v)` has `v` as its last write of key `k`. An external
read can have no writer in the input. The abstract history omits such a read, so the read has
no effect on the isolation levels.

Each writer-first input satisfies the assumption. The difference is important for the relation
"distinguishable": a continuation can read a value that only one of two inputs wrote.

## Main definitions

* `Admissible.noLateWriter`: the history is differentiated, each transaction is internally
  consistent, and each external read has a writer among the earlier arrivals or has no writer in
  the input.

## Main statements

* `Admissible.noLateWriter_iff`: the condition in terms of the arrivals.
* `Admissible.writerFirst.noLateWriter`: a writer-first input has no late writer.
* `Admissible.noLateWriter.of_prefix`: a prefix of an input without a late writer has no late
  writer.
* `Admissible.noLateWriter_nil`: the empty input has no late writer.
* `Admissible.noLateWriter_concat_iff`: the conditions for one more arrival.
* `Admissible.noLateWriter.writerFirst`: an input without a late writer in which each external
  read has a writer is writer-first.
* `Admissible.noLateWriter.concat`, `Admissible.noLateWriter.append`: assume that each new
  arrival is internally consistent. Each of its last writes must differ as a key and value pair
  from all earlier last writes and all earlier or current external reads. These conditions
  suffice to preserve `noLateWriter`.
* `Admissible.noLateWriter.concat_of_not_writes`: an internally consistent arrival without a
  write preserves `noLateWriter`. Its external reads can return any value.
* `Admissible.exists_unused_values`: with infinitely many values, a sequence of different new
  values exists.

The file also contains a `Decidable` instance for `Admissible.noLateWriter`.
-/

@[expose] public section

namespace IsolationMonitoring.Admissible

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l l₁ l₂ : List (Arrival κ ν)}
  {a : Arrival κ ν}

/--
The inputs without a late writer. The history is differentiated, and each transaction is
internally consistent. Each external read has a writer among the earlier arrivals, or it has no
writer in the input.
-/
def noLateWriter (l : List (Arrival κ ν)) : Prop :=
  (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    ∀ (p : List (Arrival κ ν)) (a : Arrival κ ν), p ++ [a] <+: l →
      ∀ kv ∈ a.txn.extReads, ((ofTrace p).writer? kv.1 kv.2).isSome ∨
        (ofTrace l).writer? kv.1 kv.2 = none

theorem noLateWriter.differentiated (h : noLateWriter l) : (ofTrace l).Differentiated := h.1

theorem noLateWriter.intConsistent (h : noLateWriter l) : (ofTrace l).IntConsistent := h.2.1

/-- A value has no writer if and only if no arrival has it as a last write. -/
theorem writer?_ofTrace_eq_none_iff {k : κ} {v : ν} :
    (ofTrace l).writer? k v = none ↔ ∀ b ∈ l, b.txn.lastWrite k ≠ some v := by
  rw [← Option.not_isSome_iff_eq_none, writer?_ofTrace_isSome_iff]
  simp

/--
The condition in terms of the arrivals. No two arrivals have the same last write of a key. Each
transaction is internally consistent. The value of each external read is a last write of an
earlier arrival or of no arrival.
-/
theorem noLateWriter_iff :
    noLateWriter l ↔
      (l.Pairwise fun a b => ∀ k v, a.txn.lastWrite k = some v → b.txn.lastWrite k ≠ some v) ∧
        (∀ a ∈ l, a.txn.IntConsistent) ∧
          ∀ l₁ a l₂, l = l₁ ++ a :: l₂ → ∀ kv ∈ a.txn.extReads,
            (∃ b ∈ l₁, b.txn.lastWrite kv.1 = some kv.2) ∨
              ∀ b ∈ l, b.txn.lastWrite kv.1 ≠ some kv.2 := by
  rw [noLateWriter, differentiated_ofTrace_iff, intConsistent_ofTrace_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h l₁ a l₂ rfl kv hkv
    exact (h l₁ a ⟨l₂, by simp⟩ kv hkv).imp writer?_ofTrace_isSome_iff.mp
      writer?_ofTrace_eq_none_iff.mp
  · rintro h p a ⟨q, rfl⟩ kv hkv
    exact (h p a q (by simp) kv hkv).imp writer?_ofTrace_isSome_iff.mpr
      writer?_ofTrace_eq_none_iff.mpr

/-- A writer-first input has no late writer. -/
theorem writerFirst.noLateWriter (h : writerFirst l) : noLateWriter l :=
  ⟨h.1, h.2.1, fun p a hp kv hkv => Or.inl (h.2.2 p a hp kv hkv)⟩

/-- An input without a late writer in which each external read has a writer is writer-first. -/
theorem noLateWriter.writerFirst (h : noLateWriter l) (hr : (ofTrace l).ReadsResolved) :
    writerFirst l := by
  refine ⟨h.1, h.2.1, fun p a hp kv hkv => (h.2.2 p a hp kv hkv).resolve_right fun hn => ?_⟩
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨b, hb, hv⟩ := readsResolved_ofTrace_iff.mp hr a (by simp) kv hkv
  exact writer?_ofTrace_eq_none_iff.mp hn b hb hv

/-- A prefix of an input without a late writer has no late writer. -/
theorem noLateWriter.of_prefix (h : noLateWriter l₂) (hp : l₁ <+: l₂) : noLateWriter l₁ := by
  refine ⟨h.1.of_le (ofTrace_le_of_prefix hp), h.2.1.of_le (ofTrace_le_of_prefix hp),
    fun p a hp' kv hkv => (h.2.2 p a (hp'.trans hp) kv hkv).imp_right fun hn => ?_⟩
  exact writer?_ofTrace_eq_none_iff.mpr fun b hb =>
    writer?_ofTrace_eq_none_iff.mp hn b (hp.subset hb)

/-- The empty input has no late writer. -/
theorem noLateWriter_nil : noLateWriter ([] : List (Arrival κ ν)) :=
  writerFirst_nil.noLateWriter

/--
The input `l ++ [a]` has no late writer if and only if these conditions hold.
The input `l` has no late writer. The new history is differentiated, and `a` is internally
consistent. Each external read of `a` has a writer in `l` or no writer in the new input.
No last write of `a` matches the key and value of an external read without a writer in `l`.
-/
theorem noLateWriter_concat_iff :
    noLateWriter (l ++ [a]) ↔ noLateWriter l ∧ (ofTrace (l ++ [a])).Differentiated ∧
      a.txn.IntConsistent ∧
        (∀ kv ∈ a.txn.extReads, ((ofTrace l).writer? kv.1 kv.2).isSome ∨
          (ofTrace (l ++ [a])).writer? kv.1 kv.2 = none) ∧
        ∀ b ∈ l, ∀ kv ∈ b.txn.extReads, (ofTrace l).writer? kv.1 kv.2 = none →
          a.txn.lastWrite kv.1 ≠ some kv.2 := by
  constructor
  · intro h
    refine ⟨h.of_prefix (List.prefix_append _ _), h.1,
      (intConsistent_ofTrace_concat_iff.mp h.2.1).2, h.2.2 l a (List.prefix_refl _),
      fun b hb kv hkv hn hw => ?_⟩
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hb
    have hpre : p ++ [b] <+: (p ++ b :: q) ++ [a] := ⟨q ++ [a], by simp⟩
    rcases h.2.2 p b hpre kv hkv with hs | hn'
    · obtain ⟨c, hc, hcv⟩ := writer?_ofTrace_isSome_iff.mp hs
      exact writer?_ofTrace_eq_none_iff.mp hn c (List.mem_append_left _ hc) hcv
    · exact writer?_ofTrace_eq_none_iff.mp hn' a (by simp) hw
  · rintro ⟨h, hd, hc, hr, hw⟩
    refine ⟨hd, intConsistent_ofTrace_concat_iff.mpr ⟨h.2.1, hc⟩, fun p b hp kv hkv => ?_⟩
    rcases List.prefix_concat_iff.mp hp with e | hp
    · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      obtain rfl : b = a := List.singleton_inj.mp e'
      exact hr kv hkv
    · refine (h.2.2 p b hp kv hkv).imp_right fun hn => ?_
      have hb : b ∈ l := hp.subset (by simp)
      refine writer?_ofTrace_eq_none_iff.mpr fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · exact writer?_ofTrace_eq_none_iff.mp hn c hc
      · rw [List.mem_singleton.mp hc]
        exact hw b hb kv hkv hn

/-! ### Continuations with new values -/

/--
Let `l` have no late writer and let `a` be internally consistent. For each last write `(k, v)`
of `a`, assume that no arrival in `l` has this last write. Assume that no external read in
`l ++ [a]` returns `v` for `k`. Then `l ++ [a]` has no late writer.
-/
theorem noLateWriter.concat (h : noLateWriter l) (hc : a.txn.IntConsistent)
    (hw : ∀ k v, a.txn.lastWrite k = some v → (k, v) ∉ a.txn.extReads ∧
      ∀ b ∈ l, (k, v) ∉ b.txn.extReads ∧ b.txn.lastWrite k ≠ some v) :
    noLateWriter (l ++ [a]) := by
  refine noLateWriter_concat_iff.mpr ⟨h, differentiated_ofTrace_concat_iff.mpr
    ⟨h.1, fun b hb k v hbv hav => ((hw k v hav).2 b hb).2 hbv⟩, hc, fun kv hkv => ?_,
    fun b hb kv hkv _ hav => ((hw kv.1 kv.2 hav).2 b hb).1 hkv⟩
  by_cases hs : ((ofTrace l).writer? kv.1 kv.2).isSome
  · exact Or.inl hs
  · refine Or.inr ?_
    rw [← Option.not_isSome_iff_eq_none, writer?_ofTrace_concat_isSome_iff]
    exact fun h' => h'.elim hs fun hav => (hw kv.1 kv.2 hav).1 hkv

/-- One more arrival without a write keeps an input without a late writer, if the arrival is
internally consistent. Its external reads can return each value. -/
theorem noLateWriter.concat_of_not_writes (h : noLateWriter l) (hc : a.txn.IntConsistent)
    (hw : ∀ k, ¬ a.txn.Writes k) : noLateWriter (l ++ [a]) :=
  h.concat hc fun k _ hav => absurd (Txn.writes_of_lastWrite hav) (hw k)

/--
Let `l` have no late writer. Let each arrival of `w` be internally consistent. For each last
write `(k, v)` in `w`, assume that no earlier arrival in `l ++ w` has this last write.
Assume that no earlier or current arrival reads `(k, v)` externally. Then `l ++ w` has no
late writer.
-/
theorem noLateWriter.append {w : List (Arrival κ ν)} (h : noLateWriter l)
    (hc : ∀ a ∈ w, a.txn.IntConsistent)
    (hself : ∀ a ∈ w, ∀ k v, a.txn.lastWrite k = some v → (k, v) ∉ a.txn.extReads)
    (hl : ∀ a ∈ w, ∀ k v, a.txn.lastWrite k = some v →
      ∀ b ∈ l, (k, v) ∉ b.txn.extReads ∧ b.txn.lastWrite k ≠ some v)
    (hw : w.Pairwise fun b a => ∀ k v, a.txn.lastWrite k = some v →
      (k, v) ∉ b.txn.extReads ∧ b.txn.lastWrite k ≠ some v) :
    noLateWriter (l ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih =>
    rw [← List.append_assoc]
    rw [List.pairwise_append] at hw
    refine (ih (fun b hb => hc b (by simp [hb])) (fun b hb => hself b (by simp [hb]))
      (fun b hb => hl b (by simp [hb])) hw.1).concat (hc a (by simp))
      fun k v hav => ⟨hself a (by simp) k v hav, fun b hb => ?_⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact hl a (by simp) k v hav b hb
    · exact hw.2.2 b hb a (by simp) k v hav

omit [DecidableEq ν] in
/-- With infinitely many values, a sequence of different values exists that are not an external
read and not a last write in the input. -/
theorem exists_unused_values [Infinite ν] (l : List (Arrival κ ν)) :
    ∃ f : ℕ → ν, Function.Injective f ∧
      ∀ i, ∀ a ∈ l, ∀ k, (k, f i) ∉ a.txn.extReads ∧ a.txn.lastWrite k ≠ some (f i) := by
  classical
  let U : Finset ν := (l.flatMap fun a =>
    a.txn.extReads.map Prod.snd ++ a.txn.writeKeys.filterMap a.txn.lastWrite).toFinset
  have hinf : Infinite ↥((U : Set ν)ᶜ) := (Set.Finite.infinite_compl U.finite_toSet).to_subtype
  let e : ℕ ↪ ↥((U : Set ν)ᶜ) := Infinite.natEmbedding _
  refine ⟨fun i => (e i).1, Subtype.val_injective.comp e.injective, fun i a ha k => ?_⟩
  have hi : (e i).1 ∉ U := (e i).2
  simp only [U, List.mem_toFinset, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_filterMap, not_exists, not_and, not_or] at hi
  exact ⟨fun hr => (hi a ha).1 (k, (e i).1) hr rfl,
    fun hw => (hi a ha).2 k (Txn.writes_of_lastWrite hw) hw⟩

/-- `noLateWriter l` is decidable. The test modules use this instance in `#guard`. -/
instance (l : List (Arrival κ ν)) : Decidable (noLateWriter l) :=
  decidable_of_iff ((ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    ∀ q ∈ l.inits, ∀ a ∈ q.getLast?, ∀ kv ∈ a.txn.extReads,
      ((ofTrace q.dropLast).writer? kv.1 kv.2).isSome ∨ (ofTrace l).writer? kv.1 kv.2 = none) (by
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h p a hp kv hkv
      have := h (p ++ [a]) ((List.mem_inits _ _).mpr hp) a (by simp) kv hkv
      simpa using this
    · intro h q hq a ha kv hkv
      obtain ⟨p, rfl⟩ : ∃ p, q = p ++ [a] := by
        rcases List.eq_nil_or_concat q with rfl | ⟨p, b, rfl⟩
        · simp at ha
        · exact ⟨p, by simpa using ha⟩
      have := h p a ((List.mem_inits _ _).mp hq) kv hkv
      simpa using this)

end IsolationMonitoring.Admissible
