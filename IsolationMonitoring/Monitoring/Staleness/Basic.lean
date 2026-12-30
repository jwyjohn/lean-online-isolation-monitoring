module

public import IsolationMonitoring.Foundations.ListOrder
public import IsolationMonitoring.Monitoring.Trace

/-!
# Arrival staleness

This file defines the inputs with a staleness bound. A version of a key is the last write of the
key by one transaction. The versions of a key have the arrival order of their writers. In an input
with arrival staleness `d`, each external read returns one of the last `d` versions of its key that
arrived before the reader.

## Main definitions

* `Staleness.versions l k`: the values of the versions of key `k`, the newest version first.
* `Staleness.Fresh d l`: each external read returns one of the last `d` versions of its key that
  arrived before the reader.
* `Admissible.stale d`: the writer-first inputs with arrival staleness `d`.

## Main statements

* `Staleness.no_writer_iff` characterizes keys with no latest version.
* `Staleness.versions_nodup` excludes duplicate versions of a key in a differentiated history.
* `Staleness.get_version` gives the index of a window entry in the list of all versions.
* `Staleness.fresh_concat`: the staleness bound after one more arrival.
* `Staleness.Fresh.no_external` excludes external reads at depth zero.
* `OnlineChecker.fresh_of_extReads_eq_nil` gives each bound for an input without external reads.
* `Staleness.stale_append_read_iff` gives the exact window condition for one more read.
* `Staleness.Fresh.of_length_versions_le`: let an input have some staleness bound and at most `d`
  versions of each key. Then it has the staleness bound `d`.
* `Staleness.Fresh.writer?_isSome`: a staleness bound gives an earlier writer to each external read.
* `Admissible.stale.of_prefix`: a prefix of an input with arrival staleness `d` has arrival
  staleness `d`.
* `Admissible.stale.mono`: a larger bound permits more inputs.

## The relation between the two sets of inputs

For RC, RA, and CC, the checker is correct for each differentiated input with `Fresh d`. This set
contains the inputs of `Admissible.stale d`.

* `Staleness.Fresh.writerFirst`: a differentiated and internally consistent input with a staleness
  bound is writer-first.
* `Admissible.stale_iff`: the inputs of `Admissible.stale d` are the differentiated inputs with
  `Fresh d` that are internally consistent. Internal consistency is the only difference.
* `Admissible.stale_iff_prefixResolved`: with `Fresh d`, the weaker assumption
  `Admissible.prefixResolved` gives the same set. In a differentiated input with a staleness bound,
  no external read returns the last write of its reader.
* `Admissible.exists_fresh_not_stale`: for natural numbers as keys and values, the first set is
  larger than the second set.
-/

@[expose] public section

namespace IsolationMonitoring

open History

variable {κ ν : Type} [DecidableEq κ]

namespace Staleness

/-- The values of the versions of key `k` that arrived, the newest version first. -/
def versions (l : List (Arrival κ ν)) (k : κ) : List ν :=
  l.reverse.filterMap fun a => a.txn.lastWrite k

/--
Each external read returns one of the last `d` versions of its key that arrived before the
reader.
-/
def Fresh (d : ℕ) (l : List (Arrival κ ν)) : Prop :=
  ∀ (p : List (Arrival κ ν)) (a : Arrival κ ν), p ++ [a] <+: l →
    ∀ kv ∈ a.txn.extReads, kv.2 ∈ (versions p kv.1).take d

/-- Test the external reads of the last arrival of each nonempty prefix. -/
instance instDecidableFresh [DecidableEq ν] (d : ℕ) (l : List (Arrival κ ν)) :
    Decidable (Fresh d l) :=
  decidable_of_iff (∀ q ∈ l.inits, ∀ a ∈ q.getLast?,
    ∀ kv ∈ a.txn.extReads, kv.2 ∈ (versions q.dropLast kv.1).take d)
    (List.forall_prefix_concat_iff (P := fun (p : List (Arrival κ ν)) (a : Arrival κ ν) =>
      ∀ kv ∈ a.txn.extReads, kv.2 ∈ (versions p kv.1).take d)).symm

variable {d d' : ℕ} {l p : List (Arrival κ ν)} {a : Arrival κ ν} {k : κ} {v : ν}

@[simp] theorem versions_nil (k : κ) : versions ([] : List (Arrival κ ν)) k = [] := rfl

/-- The versions after one more arrival. -/
theorem versions_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) (k : κ) :
    versions (l ++ [a]) k = (a.txn.lastWrite k).toList ++ versions l k := by
  cases h : a.txn.lastWrite k <;> simp [versions, h]

/-- A version of a key is the last write of the key in some arrival. -/
theorem mem_versions : v ∈ versions l k ↔ ∃ b ∈ l, b.txn.lastWrite k = some v := by
  simp [versions]

/-- A key has no latest version exactly when no arrival writes that key. -/
theorem no_writer_iff : (versions l k).head? = none ↔ ∀ a ∈ l, ¬ a.txn.Writes k := by
  simp [versions, Txn.lastWrite_eq_none]

/-- In a differentiated history, the versions of a key have no duplicate. -/
theorem versions_nodup (hd : (ofTrace l).Differentiated) (k : κ) :
    (versions l k).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    obtain ⟨hl, h⟩ := differentiated_ofTrace_concat_iff.mp hd
    rw [versions_concat]
    cases hv : a.txn.lastWrite k with
    | none => exact ih hl
    | some v =>
      refine List.nodup_cons.mpr ⟨?_, ih hl⟩
      intro hm
      obtain ⟨b, hb, hw⟩ := mem_versions.mp hm
      exact h b hb k v hw hv

/-- A window entry has an index below `d` and the same index in the list of versions. -/
theorem get_version {i : ℕ} (hv : ((versions l k).take d)[i]? = some v) :
    i < d ∧ (versions l k)[i]? = some v := by
  have hi := (List.getElem?_eq_some_iff.mp hv).1.trans_le (List.length_take_le _ _)
  exact ⟨hi, (List.getElem?_take_of_lt hi).symm.trans hv⟩

theorem fresh_nil (d : ℕ) : Fresh d ([] : List (Arrival κ ν)) := by
  intro p a h
  simp at h

/-- The staleness bound after one more arrival. -/
theorem fresh_concat : Fresh d (l ++ [a]) ↔
    Fresh d l ∧ ∀ kv ∈ a.txn.extReads, kv.2 ∈ (versions l kv.1).take d := by
  constructor
  · exact fun h => ⟨fun p b hp => h p b (hp.trans (List.prefix_append _ _)),
      h l a (List.prefix_refl _)⟩
  · rintro ⟨h₁, h₂⟩ p b hp
    rcases List.prefix_concat_iff.mp hp with heq | hp
    · obtain ⟨rfl, h⟩ := List.append_inj' heq rfl
      obtain rfl : b = a := by simpa using h
      exact h₂
    · exact h₁ p b hp

theorem Fresh.of_prefix (h : Fresh d l) (hp : p <+: l) : Fresh d p :=
  fun q a hq => h q a (hq.trans hp)

/-- With a staleness bound of zero, each transaction has no external reads. -/
theorem Fresh.no_external (h : Fresh 0 l) (a : Arrival κ ν) (ha : a ∈ l) :
    a.txn.extReads = [] := by
  obtain ⟨p, w, rfl⟩ := List.append_of_mem ha
  exact List.eq_nil_iff_forall_not_mem.mpr fun kv hk =>
    List.not_mem_nil (h p a ⟨w, by simp⟩ kv hk)

/-- A larger bound permits more inputs. -/
theorem Fresh.mono (hd : d ≤ d') (h : Fresh d l) : Fresh d' l :=
  fun p a hp kv hkv => (List.take_subset_take_left _ hd) (h p a hp kv hkv)

/-- If each key has at most `d` versions, a staleness bound `d'` gives the staleness bound `d`. -/
theorem Fresh.of_length_versions_le (h : Fresh d' l) (hlen : ∀ k, (versions l k).length ≤ d) :
    Fresh d l := by
  intro p a hp kv hkv
  have hpl : p <+: l := (List.prefix_append p [a]).trans hp
  have hle : (versions p kv.1).length ≤ d :=
    Nat.le_trans ((List.reverse_suffix.mpr hpl).sublist.filterMap _).length_le (hlen kv.1)
  rw [List.take_of_length_le hle]
  exact List.mem_of_mem_take (h p a hp kv hkv)

variable [DecidableEq ν]

/-- A staleness bound gives a writer among the earlier arrivals to each external read. -/
theorem Fresh.writer?_isSome (h : Fresh d l) (hp : p ++ [a] <+: l) {kv : κ × ν}
    (hkv : kv ∈ a.txn.extReads) : ((ofTrace p).writer? kv.1 kv.2).isSome :=
  writer?_ofTrace_isSome_iff.mpr (mem_versions.mp (List.mem_of_mem_take (h p a hp kv hkv)))

/-- A staleness bound gives a writer to each external read of the history. -/
theorem Fresh.readsResolved (h : Fresh d l) : (ofTrace l).ReadsResolved := by
  refine readsResolved_ofTrace_iff.mpr fun a ha kv hkv => ?_
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨b, hb, hv⟩ := writer?_ofTrace_isSome_iff.mp (h.writer?_isSome (p := l₁) ⟨l₂, by simp⟩ hkv)
  exact ⟨b, List.mem_append_left _ hb, hv⟩

/--
Let an input be differentiated and internally consistent. If it has a staleness bound, then it is
writer-first.
-/
theorem Fresh.writerFirst (h : Fresh d l) (hd : (ofTrace l).Differentiated)
    (hc : (ofTrace l).IntConsistent) : Admissible.writerFirst l :=
  ⟨hd, hc, fun _ _ hp _ hkv => h.writer?_isSome hp hkv⟩

end Staleness

/-- An input without external reads satisfies the condition on the staleness of the reads. -/
theorem OnlineChecker.fresh_of_extReads_eq_nil {l : List (Arrival κ ν)} {d : ℕ}
    (h : ∀ a ∈ l, a.txn.extReads = []) : Staleness.Fresh d l := by
  intro p a hp kv hkv
  have ha : a ∈ l := hp.subset (by simp)
  rw [h a ha] at hkv
  cases hkv

namespace Admissible

variable [DecidableEq ν]

/--
The inputs with arrival staleness `d`. The input is writer-first: it is differentiated and
internally consistent, and each external read has a writer among the earlier arrivals. Each external
read also returns one of the last `d` versions of its key that arrived before the reader.
-/
def stale (d : ℕ) (l : List (Arrival κ ν)) : Prop := writerFirst l ∧ Staleness.Fresh d l

variable {d d' : ℕ} {l p : List (Arrival κ ν)}

/-- A prefix of an input with arrival staleness `d` has arrival staleness `d`. -/
theorem stale.of_prefix (h : stale d l) (hp : p <+: l) : stale d p :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

/-- A larger bound permits more inputs. -/
theorem stale.mono (hd : d ≤ d') (h : stale d l) : stale d' l := ⟨h.1, h.2.mono hd⟩

theorem stale.differentiated (h : stale d l) : differentiated l := h.1.1

/--
**The exact domain.** An input has arrival staleness `d` if and only if it is differentiated and
internally consistent and has the staleness bound `d`. The bound gives the earlier writers.
-/
theorem stale_iff : stale d l ↔
    (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧ Staleness.Fresh d l :=
  ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨h.2.2.writerFirst h.1 h.2.1, h.2.2⟩⟩

/-- Test differentiation, internal consistency and the staleness bound. -/
instance instDecidableStale (d : ℕ) (l : List (Arrival κ ν)) : Decidable (stale d l) :=
  decidable_of_iff _ stale_iff.symm

/--
With a staleness bound, the assumptions `prefixResolved` and `writerFirst` agree. The bound gives
an earlier writer. Thus no external read of a differentiated input returns the last write of its
reader.
-/
theorem stale_iff_prefixResolved : stale d l ↔ prefixResolved l ∧ Staleness.Fresh d l :=
  ⟨fun h => ⟨h.1.prefixResolved, h.2⟩, fun h => stale_iff.mpr ⟨h.1.1, h.1.2.1, h.2⟩⟩

/--
Let the keys and the values be natural numbers. Then a differentiated input exists that satisfies
`Fresh d` for each `d` and `stale d` for no `d`. Its transaction writes the value 1 and then reads
the value 2 from the same key.
-/
theorem exists_fresh_not_stale : ∃ l : List (Arrival ℕ ℕ),
    (ofTrace l).Differentiated ∧ (∀ d, Staleness.Fresh d l) ∧ ∀ d, ¬ stale d l := by
  refine ⟨[⟨0, ⟨[.write 0 1, .read 0 2]⟩⟩], by decide, fun d => ?_, fun d h => ?_⟩
  · exact (Staleness.fresh_concat (l := [])).mpr ⟨Staleness.fresh_nil d, by simp [Txn.extReads,
      Txn.extReadsAux]⟩
  · exact absurd h.1.intConsistent (by decide)

end Admissible

namespace Staleness

/-! ### One more read -/

/-- A single read preserves arrival staleness exactly when its value is in the window. -/
theorem stale_append_read_iff [DecidableEq ν] {d : ℕ}
    {l : List (Arrival κ ν)} {s : ℕ} {k : κ} {v : ν} :
    Admissible.stale d (l ++ [⟨s, ⟨[.read k v]⟩⟩]) ↔
      Admissible.stale d l ∧ v ∈ (versions l k).take d := by
  rw [Admissible.stale_iff, differentiated_ofTrace_concat_iff, intConsistent_ofTrace_concat_iff,
    fresh_concat, Admissible.stale_iff]
  simp [Txn.lastWrite, Txn.bufAux, Txn.IntConsistent, Txn.intConsAux, Txn.extReads,
    Txn.extReadsAux, and_assoc]

end Staleness

end IsolationMonitoring
