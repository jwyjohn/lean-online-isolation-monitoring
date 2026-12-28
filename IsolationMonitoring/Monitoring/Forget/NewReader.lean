module

public import IsolationMonitoring.Monitoring.Forget.Push

/-!
# A new reader in a new session

After an input, a new session starts with one transaction that reads one written value. This file
shows that the history of the longer input satisfies the same levels. If the input is clean, the
longer input is clean. The same is true for writer-first inputs and for `prefixResolved`. The value
can be old: other transactions can have a later write of the same key.

## Main definitions

* `Forget.reader s k v`: the arrival of a transaction in session `s` that has only one operation,
  the read of the value `v` of key `k`.

## Main statements

* `Forget.sat_reader_iff`: after a differentiated input, a reader in a new session does not change
  the verdict of a level.
* `Forget.clean_sat_reader`: **the main result.** Let the history of a clean input satisfy `I`.
  Then a reader of a written value in a new session gives a clean input whose history satisfies
  `I`.
* `Forget.writerFirst_sat_reader`, `Forget.prefixResolved_sat_reader`: the same statement for the
  two assumptions about the arrival order.

## General lemmas

* `Forget.exists_unused_session`: for each input, a session index exists that no arrival uses.
-/

@[expose] public section

namespace IsolationMonitoring.Forget

open History

/-! ### General lemmas -/

/-- For each input, a session index exists that no arrival uses. -/
theorem exists_unused_session {κ ν : Type} (l : List (Arrival κ ν)) :
    ∃ s, ∀ a ∈ l, a.sid ≠ s := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (l.map Arrival.sid).toFinset
  refine ⟨s, fun a ha e => hs ?_⟩
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨a, ha, e⟩

/-! ### The reader -/

section General

variable {κ ν : Type} [DecidableEq κ] {l : List (Arrival κ ν)} {s : ℕ} {k : κ} {v : ν}
  {t : TxnId} {I : Level}

omit [DecidableEq κ] in
/-- The arrival of a transaction in session `s` with one operation: the read of the value `v` of
key `k`. -/
abbrev reader (s : ℕ) (k : κ) (v : ν) : Arrival κ ν := ⟨s, ⟨[Op.read k v]⟩⟩

omit [DecidableEq κ] in
theorem not_writes_reader (k' : κ) : ¬ (reader s k v).txn.Writes k' :=
  List.not_mem_nil

theorem mem_extReads_reader {kv : κ × ν} : kv ∈ (reader s k v).txn.extReads ↔ kv = (k, v) :=
  List.mem_singleton

/-- The reader keeps the history differentiated. -/
theorem differentiated_reader (hd : (ofTrace l).Differentiated) :
    (ofTrace (l ++ [reader s k v])).Differentiated :=
  differentiated_concat_of_not_writes hd not_writes_reader

variable [DecidableEq ν]

/--
Let the history of `l` be differentiated, and let no arrival of `l` use the session `s`. Then a
reader in the session `s` does not change the verdict of a level. This statement is true for each
of the six levels. The value can have a writer, or it can have no writer.
-/
theorem sat_reader_iff (hd : (ofTrace l).Differentiated) (hs : ∀ a ∈ l, a.sid ≠ s) :
    ofTrace (l ++ [reader s k v]) ⊨ I ↔ ofTrace l ⊨ I := by
  constructor
  · exact Sat.of_le (ofTrace_le_of_prefix (List.prefix_append _ _)) (differentiated_reader hd)
  · refine sat_concat_reader (t := ((ofTrace l).writer? k v).getD ⟨0, 0⟩) hd hs
      not_writes_reader fun k' v' w hkv hw => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_extReads_reader.mp hkv)
    rw [hw, Option.getD_some]

/-- The reader keeps an input writer-first if the value has a writer. The session can be old. -/
theorem writerFirst_reader (hl : Admissible.writerFirst l)
    (hw : (ofTrace l).writer? k v = some t) :
    Admissible.writerFirst (l ++ [reader s k v]) :=
  Admissible.writerFirst_concat_iff.mpr ⟨hl, differentiated_reader hl.1, rfl, fun _ hkv => by
    rw [mem_extReads_reader.mp hkv, hw]; rfl⟩

/-- The reader keeps `prefixResolved` if the value has a writer. The session can be old. -/
theorem prefixResolved_reader (hl : Admissible.prefixResolved l)
    (hw : (ofTrace l).writer? k v = some t) :
    Admissible.prefixResolved (l ++ [reader s k v]) :=
  Admissible.prefixResolved_concat_iff.mpr
    ⟨hl, differentiated_reader hl.1, rfl, fun _ hkv => by
      rw [mem_extReads_reader.mp hkv, writer?_ofTrace_concat_isSome_iff, hw]
      exact Or.inl rfl⟩

/--
**A new reader after a writer-first input.** Let the history of the writer-first input `l`
satisfy the level `I`. Let the value `v` of key `k` have a writer. Let no arrival of `l` use
the session `s`. Then the input with a reader of `v` in session `s` is writer-first, and its
history satisfies `I`.
-/
theorem writerFirst_sat_reader (hl : Admissible.writerFirst l) (hI : ofTrace l ⊨ I)
    (hw : (ofTrace l).writer? k v = some t) (hs : ∀ a ∈ l, a.sid ≠ s) :
    Admissible.writerFirst (l ++ [⟨s, ⟨[Op.read k v]⟩⟩]) ∧
      ofTrace (l ++ [⟨s, ⟨[Op.read k v]⟩⟩]) ⊨ I :=
  ⟨writerFirst_reader hl hw, (sat_reader_iff hl.1 hs).mpr hI⟩

/--
**A new reader after an input with resolved reads in each prefix.** Let `prefixResolved` hold for
the input `l`, and let its history satisfy the level `I`. Let the value `v` of key `k` have a
writer. Let no arrival of `l` use the session `s`. Then `prefixResolved` holds for the input with a
reader of `v` in session `s`, and its history satisfies `I`.
-/
theorem prefixResolved_sat_reader (hl : Admissible.prefixResolved l) (hI : ofTrace l ⊨ I)
    (hw : (ofTrace l).writer? k v = some t) (hs : ∀ a ∈ l, a.sid ≠ s) :
    Admissible.prefixResolved (l ++ [⟨s, ⟨[Op.read k v]⟩⟩]) ∧
      ofTrace (l ++ [⟨s, ⟨[Op.read k v]⟩⟩]) ⊨ I :=
  ⟨prefixResolved_reader hl hw, (sat_reader_iff hl.1 hs).mpr hI⟩

end General

section Clean

variable {l : List (Arrival ℕ ℕ)} {s k v : ℕ} {t : TxnId} {I : Level}

/-- The reader keeps an input clean if the value has a writer. The session can be old. -/
theorem clean_reader (hl : Targets.Clean l) (hw : (ofTrace l).writer? k v = some t) :
    Targets.Clean (l ++ [reader s k v]) := by
  obtain ⟨hd, hc, hr⟩ := Targets.clean_iff.mp hl
  refine Targets.clean_iff.mpr ⟨differentiated_reader hd,
    intConsistent_ofTrace_concat_iff.mpr ⟨hc, rfl⟩,
    (readsResolved_ofTrace_concat_iff hr).mpr fun _ hkv => ?_⟩
  rw [mem_extReads_reader.mp hkv, writer?_ofTrace_concat_isSome_iff, hw]
  exact Or.inl rfl

/--
**A new reader after a clean input.** Let the history of the clean input `l` satisfy the level
`I`. Let the value `v` of key `k` have a writer. Let no arrival of `l` use the session `s`.
Then the input with a reader of `v` in session `s` is clean, and its history satisfies `I`.
-/
theorem clean_sat_reader (hl : Targets.Clean l) (hI : ofTrace l ⊨ I)
    (hw : (ofTrace l).writer? k v = some t) (hs : ∀ a ∈ l, a.sid ≠ s) :
    Targets.Clean (l ++ [⟨s, ⟨[Op.read k v]⟩⟩]) ∧
      ofTrace (l ++ [⟨s, ⟨[Op.read k v]⟩⟩]) ⊨ I :=
  ⟨clean_reader hl hw, (sat_reader_iff hl.1.differentiated hs).mpr hI⟩

end Clean

end IsolationMonitoring.Forget
