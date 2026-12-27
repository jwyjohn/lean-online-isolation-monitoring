module

public import IsolationMonitoring.Monitoring.WriterFirst

/-!
# Arrival staleness

This file defines the inputs with a staleness bound. A version of a key is the last write of the
key by one transaction. The versions of a key have the arrival order of their writers. In an input
with arrival staleness `d`, each external read returns one of the last `d` versions of its key that
arrived before the reader.

## Main definitions

* `Staleness.versions l k`: the values of the versions of key `k`, the newest version first.
* `Staleness.Fresh d l`: each external read returns one of the last `d` versions of its key.
* `Admissible.stale d`: the writer-first inputs with arrival staleness `d`.

## Main statements

* `Staleness.fresh_concat`: the staleness bound after one more arrival.
* `Staleness.Fresh.of_length_versions_le`: an input with at most `d` versions of each key has the
  staleness bound `d`, if it has some staleness bound.
* `Staleness.Fresh.readsResolved`: a staleness bound gives a writer to each external read.
* `Admissible.stale_iff`: the staleness bound implies that each writer arrives before its readers.
* `Admissible.stale.of_prefix`: a prefix of an input with arrival staleness `d` has arrival
  staleness `d`.
* `Admissible.stale.mono`: a larger bound permits more inputs.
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

variable {d d' : ℕ} {l p : List (Arrival κ ν)} {a : Arrival κ ν} {k : κ} {v : ν}

@[simp] theorem versions_nil (k : κ) : versions ([] : List (Arrival κ ν)) k = [] := rfl

theorem versions_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) (k : κ) :
    versions (l ++ [a]) k = (a.txn.lastWrite k).toList ++ versions l k := by
  simp only [versions, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.filterMap_cons]
  cases a.txn.lastWrite k <;> rfl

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

/-- Each version has a writer in the history. -/
theorem exists_writer_of_mem_versions (h : v ∈ versions l k) :
    ∃ u ∈ ofTrace l, ((ofTrace l).txn u).lastWrite k = some v := by
  induction l using List.reverseRecOn with
  | nil => exact absurd h List.not_mem_nil
  | append_singleton l a ih =>
    rw [versions_concat] at h
    rw [ofTrace_concat]
    rcases List.mem_append.mp h with h | h
    · refine ⟨_, mem_push.mpr (Or.inr rfl), ?_⟩
      rw [add, txn_push_nextId]
      exact Option.mem_toList.mp h
    · obtain ⟨u, hu, hv⟩ := ih h
      refine ⟨u, mem_push.mpr (Or.inl hu), ?_⟩
      rw [add, txn_push_of_mem _ _ hu]
      exact hv

variable [DecidableEq ν]

theorem writer?_isSome_iff {H : History κ ν} : (H.writer? k v).isSome ↔
    ∃ u ∈ H, (H.txn u).lastWrite k = some v := by
  simp [writer?, List.find?_isSome]

/-- A staleness bound gives a writer to each external read. -/
theorem Fresh.readsResolved (h : Fresh d l) : (ofTrace l).ReadsResolved := by
  induction l using List.reverseRecOn with
  | nil => exact fun t ht => absurd (mem_ids.mp ht) (notMem_empty t)
  | append_singleton l a ih =>
    obtain ⟨h₁, h₂⟩ := fresh_concat.mp h
    intro t ht kv hkv
    -- a value with a writer before the arrival has a writer after the arrival
    have hold : (∃ u ∈ ofTrace l, ((ofTrace l).txn u).lastWrite kv.1 = some kv.2) →
        ((ofTrace (l ++ [a])).writer? kv.1 kv.2).isSome := by
      rintro ⟨u, hu, hv⟩
      have hle := ofTrace_le_of_prefix (List.prefix_append l [a])
      exact writer?_isSome_iff.mpr ⟨u, mem_of_le hle hu, by rw [txn_of_le hle hu]; exact hv⟩
    rw [ofTrace_concat] at ht hkv
    rcases mem_push.mp (mem_ids.mp ht) with ht | rfl
    · rw [add, txn_push_of_mem _ _ ht] at hkv
      exact hold (writer?_isSome_iff.mp (ih h₁ t (mem_ids.mpr ht) kv hkv))
    · rw [add, txn_push_nextId] at hkv
      exact hold (exists_writer_of_mem_versions (List.mem_of_mem_take (h₂ kv hkv)))

end Staleness

namespace Admissible

variable [DecidableEq ν]

/--
The inputs with arrival staleness `d`: the input is writer-first, and each external read returns one
of the last `d` versions of its key that arrived before the reader.
-/
def stale (d : ℕ) (l : List (Arrival κ ν)) : Prop := writerFirst l ∧ Staleness.Fresh d l

variable {d d' : ℕ} {l p : List (Arrival κ ν)}

theorem writerFirst.of_prefix (h : writerFirst l) (hp : p <+: l) : writerFirst p :=
  ⟨h.1.of_le (ofTrace_le_of_prefix hp), h.2.1.of_le (ofTrace_le_of_prefix hp),
    fun q hq => h.2.2 q (hq.trans hp)⟩

/-- A prefix of an input with arrival staleness `d` has arrival staleness `d`. -/
theorem stale.of_prefix (h : stale d l) (hp : p <+: l) : stale d p :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

/-- A larger bound permits more inputs. -/
theorem stale.mono (hd : d ≤ d') (h : stale d l) : stale d' l := ⟨h.1, h.2.mono hd⟩

theorem stale.differentiated (h : stale d l) : differentiated l := h.1.1

/-- The staleness bound implies that each writer arrives before its readers. -/
theorem stale_iff : stale d l ↔
    (ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧ Staleness.Fresh d l :=
  ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩,
    fun h => ⟨⟨h.1, h.2.1, fun _ hp => (h.2.2.of_prefix hp).readsResolved⟩, h.2.2⟩⟩

end Admissible

end IsolationMonitoring
