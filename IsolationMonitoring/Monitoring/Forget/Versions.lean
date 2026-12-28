module

public import IsolationMonitoring.Monitoring.Forget.NewReader
public import IsolationMonitoring.Monitoring.Forget.StateMap

/-!
# The state of a correct checker and the written values

This file examines if the state of a correct online checker contains the set of the written
values. In this file, a written value is a value that has a writer (`History.writer?`): it is the
last write of the key in a transaction. The answer depends on the admissible inputs.

* On differentiated inputs, a read can have no writer. The abstract history ignores such a read.
  Thus a correct checker must know if a value has a writer. Its state determines the set of the
  written values under two assumptions. The histories satisfy the level, and the type of the values
  is infinite. Two examples show that the statement is not true without one of the assumptions.
* On clean inputs, each external read has a writer. Thus an external read of a value shows that the
  value has a writer, and the checker does not need this data in its state. This file gives two
  clean inputs with different written values and a correct checker that joins their states.

## Main definitions

* `Forget.overwriter s k v c`: a transaction reads the value `v` of key `k` and writes `c`.
* `Forget.staleReader s k c v`: a transaction reads the value `c` of key `k`, and then `v`.

## Main statements

The verdict after a new reader:

* `Forget.verdictAfter_reader`: let a checker be correct on clean inputs, and let its verdict be
  `true` after a clean input. Then it stays `true` after a reader of a written value in a new
  session.
* `Forget.verdictAfter_reader_writerFirst`: the same statement for writer-first inputs.

Differentiated inputs. In these statements, each input is differentiated, and each checker is
correct on all differentiated inputs:

* `Forget.distinguishable_of_writer`: let a value have a writer in the first input only. Let the
  history of the second input satisfy the level, and let the type of the values be infinite. Then
  the two inputs are distinguishable.
* `Forget.run_ne_of_writer`: a correct checker is in different states after two such inputs.
* `Forget.writer_isSome_eq_of_run_eq`: let the histories of two inputs satisfy the level, and let
  the type of the values be infinite. If a correct checker is in the same state after the two
  inputs, the same values have a writer in the two inputs.
* `Forget.exists_run_eq_of_writer_not_sat`: `Forget.run_ne_of_writer` is not true if the second
  history can violate the level. The two inputs of the example are writer-first.
* `Forget.exists_run_eq_of_writer_unit`: `Forget.run_ne_of_writer` is not true for a type with one
  value. The two inputs of the example are writer-first.

Clean inputs:

* `Forget.not_distinguishable_write_clean`: let two inputs have one transaction each. Let the two
  transactions write one value to the same key in the same session. Then the two inputs are not
  distinguishable.
* `Forget.exists_monitors_run_eq_clean`, `Forget.exists_monitors_run_eq_prefixResolved`,
  `Forget.exists_monitors_run_eq_writerFirst`: a correct checker exists that is in the same state
  after these two inputs.
* `Forget.exists_run_eq_of_writer_clean`: thus `Forget.run_ne_of_writer` is not true for clean
  inputs.

## General lemmas

* `Forget.exists_unused_value`: let the type of the values be infinite. For each input and each
  value, a different value exists that no external read returns and that is not a last write.
-/

@[expose] public section

namespace IsolationMonitoring.Forget

open History OnlineChecker

/-! ### General lemmas -/

/--
Let the type of the values be infinite. For each input `l` and each value `v`, a value `c` exists
that is different from `v` and that has two properties. No external read returns `c`, and `c` is
not the last write of a key in a transaction. A transaction of `l` can write `c` and then overwrite
it.
-/
theorem exists_unused_value {κ ν : Type} [DecidableEq κ] [Infinite ν] (l : List (Arrival κ ν))
    (v : ν) :
    ∃ c, c ≠ v ∧ ∀ a ∈ l, ∀ k, (k, c) ∉ a.txn.extReads ∧ a.txn.lastWrite k ≠ some c := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (v :: l.flatMap fun a =>
    a.txn.extReads.map Prod.snd ++ a.txn.writeKeys.filterMap a.txn.lastWrite).toFinset
  simp only [List.mem_toFinset, List.mem_cons, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_filterMap, not_or, not_exists, not_and] at hc
  exact ⟨c, hc.1, fun a ha k => ⟨fun h => (hc.2 a ha).1 (k, c) h rfl,
    fun h => (hc.2 a ha).2 k (Txn.writes_of_lastWrite h) h⟩⟩

/-! ### The verdict after a new reader -/

section Verdict

variable {C : OnlineChecker ℕ ℕ} {I : Level} {l : List (Arrival ℕ ℕ)} {s k v : ℕ} {t : TxnId}

/--
**A correct checker accepts a late reader (clean inputs).** Let the checker be correct on clean
inputs, and let its verdict after the clean input `l` be `true`. Then its verdict stays `true`
after a reader of a written value in a new session.
-/
theorem verdictAfter_reader (hC : C.Monitors I Targets.Clean) (hl : Targets.Clean l)
    (hv : C.verdictAfter l = true) (hw : (ofTrace l).writer? k v = some t)
    (hs : ∀ a ∈ l, a.sid ≠ s) : C.verdictAfter (l ++ [reader s k v]) = true :=
  have h := clean_sat_reader hl ((hC l hl).mp hv) hw hs
  (hC _ h.1).mpr h.2

/--
**A correct checker accepts a late reader (writer-first inputs).** Let the checker be correct on
writer-first inputs, and let its verdict after the writer-first input `l` be `true`. Then its
verdict stays `true` after a reader of a written value in a new session.
-/
theorem verdictAfter_reader_writerFirst (hC : C.Monitors I Admissible.writerFirst)
    (hl : Admissible.writerFirst l) (hv : C.verdictAfter l = true)
    (hw : (ofTrace l).writer? k v = some t) (hs : ∀ a ∈ l, a.sid ≠ s) :
    C.verdictAfter (l ++ [reader s k v]) = true :=
  have h := writerFirst_sat_reader hl ((hC l hl).mp hv) hw hs
  (hC _ h.1).mpr h.2

end Verdict

/-! ### Differentiated inputs -/

section Differentiated

variable {κ ν : Type} [DecidableEq κ] {l l₁ l₂ : List (Arrival κ ν)} {k : κ} {v c : ν}
  {t : TxnId} {s s' : ℕ} {I : Level}

omit [DecidableEq κ] in
/-- The arrival of a transaction that reads the value `v` of key `k` and writes the value `c`. -/
abbrev overwriter (s : ℕ) (k : κ) (v c : ν) : Arrival κ ν := ⟨s, ⟨[Op.read k v, Op.write k c]⟩⟩

omit [DecidableEq κ] in
/-- The arrival of a transaction that reads the value `c` of key `k` and then the value `v`. -/
abbrev staleReader (s : ℕ) (k : κ) (c v : ν) : Arrival κ ν := ⟨s, ⟨[Op.read k c, Op.read k v]⟩⟩

theorem lastWrite_overwriter (k' : κ) :
    (overwriter s k v c).txn.lastWrite k' = if k' = k then some c else none := by
  simp [Txn.lastWrite, Txn.bufAux, Function.update_apply]

theorem extReads_overwriter : (overwriter s k v c).txn.extReads = [(k, v)] := rfl

theorem extReads_staleReader : (staleReader s k c v).txn.extReads = [(k, c), (k, v)] := rfl

omit [DecidableEq κ] in
theorem not_writes_staleReader (k' : κ) : ¬ (staleReader s k c v).txn.Writes k' :=
  List.not_mem_nil

/-- Let the history of `l` be differentiated, and let `c` not be a last write of key `k` in `l`.
Then the overwriter keeps the history differentiated. -/
theorem differentiated_overwriter (hd : (ofTrace l).Differentiated)
    (hc : ∀ a ∈ l, a.txn.lastWrite k ≠ some c) :
    (ofTrace (l ++ [overwriter s k v c])).Differentiated := by
  refine differentiated_ofTrace_concat_iff.mpr ⟨hd, fun b hb k' v' hv' h => ?_⟩
  rw [lastWrite_overwriter] at h
  split at h
  · rename_i hk
    exact hc b hb (by rw [← hk, hv', h])
  · exact absurd h.symm (Option.some_ne_none v')

variable [DecidableEq ν]

/--
Let the history of `l` be differentiated, and let the value `v` of key `k` have a writer `t`. Let
`c` be a fresh value: it is not a last write of key `k` in `l`. Then the two new transactions make
a violation of each level.

The first new transaction reads from `t`. Thus it is after `t`. The second new transaction reads
from the first and then from `t`. Thus Read Committed puts the first before `t`.
-/
theorem not_sat_overwriter_staleReader (hd : (ofTrace l).Differentiated)
    (hc : ∀ a ∈ l, a.txn.lastWrite k ≠ some c) (hw : (ofTrace l).writer? k v = some t) :
    ¬ ofTrace (l ++ [overwriter s k v c, staleReader s' k c v]) ⊨ I := by
  have e : l ++ [overwriter s k v c, staleReader s' k c v] =
      l ++ [overwriter s k v c] ++ [staleReader s' k c v] := by simp
  have hd₂ : (ofTrace (l ++ [overwriter s k v c, staleReader s' k c v])).Differentiated :=
    e ▸ differentiated_concat_of_not_writes (differentiated_overwriter hd hc) not_writes_staleReader
  have hwt := writer?_of_le (ofTrace_le_of_prefix (List.prefix_append l _)) hd₂ hw
  have htxn := txn_ofTrace_split l [staleReader s' k c v] (overwriter s k v c)
  have hr := txn_ofTrace_split (l ++ [overwriter s k v c]) [] (staleReader s' k c v)
  rw [← e] at hr
  have hreads : [(k, c), (k, v)].Sublist ((ofTrace (l ++ [overwriter s k v c,
      staleReader s' k c v])).txn ((ofTrace (l ++ [overwriter s k v c])).nextId s')).extReads := by
    rw [hr]
    exact List.Sublist.refl _
  refine not_sat_of_rc_cycle hd₂ hreads (mem_of_writer? hwt)
    (lastWrite_of_writer? hwt) (nextId_mem_ofTrace_split l _ (overwriter s k v c)) ?_ ?_ ?_ I
  · rw [htxn, lastWrite_overwriter, ite_eq_left rfl]
  · rw [htxn]
    exact List.mem_singleton_self k
  · refine Relation.TransGen.single (Or.inr (AbsHistory.wrK.wr (k := k)
      (mem_toAbs_reads.mpr ⟨v, ?_, hwt⟩)))
    rw [htxn]
    exact List.mem_singleton_self _

/--
Let the history of `l` be differentiated, and let the value `v` of key `k` have no writer. Let `c`
be a fresh value: it is not `v`, and `l` has no external read and no last write of `c` for key `k`.
Let `s'` be a new session: the arrivals of `l` and the overwriter do not use it. Then the two new
transactions keep each level. The abstract history ignores the reads of `v`.
-/
theorem sat_overwriter_staleReader (hd : (ofTrace l).Differentiated) (hcv : c ≠ v)
    (hc : ∀ a ∈ l, (k, c) ∉ a.txn.extReads ∧ a.txn.lastWrite k ≠ some c)
    (hw : (ofTrace l).writer? k v = none)
    (hs : ∀ a ∈ l ++ [overwriter s k v c], a.sid ≠ s') (hI : ofTrace l ⊨ I) :
    ofTrace (l ++ [overwriter s k v c, staleReader s' k c v]) ⊨ I := by
  have e : l ++ [overwriter s k v c, staleReader s' k c v] =
      l ++ [overwriter s k v c] ++ [staleReader s' k c v] := by simp
  have hd₁ := differentiated_overwriter (s := s) (v := v) hd fun a ha => (hc a ha).2
  have hu : Unread l (overwriter s k v c) := by
    intro b hb k' v' hkv h
    rw [lastWrite_overwriter] at h
    split at h
    · rename_i hk
      obtain rfl := hk
      obtain rfl := Option.some.inj h
      rcases List.mem_append.mp hb with hb | hb
      · exact (hc b hb).1 hkv
      · rw [List.mem_singleton.mp hb, extReads_overwriter, List.mem_singleton] at hkv
        exact hcv (Prod.mk.inj hkv).2
    · exact absurd h.symm (Option.some_ne_none v')
  rw [e]
  refine sat_concat_reader (t := (ofTrace l).nextId s) hd₁ hs not_writes_staleReader
    (fun k' v' w hkv hw' => ?_) (sat_concat_last hd₁ hu (fun k' v' t₁ t₂ hkv hw₁ => ?_) hI)
  · rw [writer?_ofTrace_concat hd₁, lastWrite_overwriter] at hw'
    rw [extReads_staleReader, List.mem_cons, List.mem_singleton] at hkv
    rcases hkv with hkv | hkv
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkv
      rw [ite_eq_left rfl, ite_eq_left rfl] at hw'
      exact (Option.some.inj hw').symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkv
      rw [ite_eq_left rfl, ite_eq_right fun h => hcv (Option.some.inj h), hw] at hw'
      exact absurd hw'.symm (Option.some_ne_none w)
  · rw [extReads_overwriter, List.mem_singleton] at hkv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkv
    rw [hw] at hw₁
    exact absurd hw₁.symm (Option.some_ne_none t₁)

/--
**The written values are visible in the future verdicts.** Let two inputs be differentiated, and
let the type of the values be infinite. Let the value `v` of key `k` have a writer in `l₁` and no
writer in `l₂`. Let the history of `l₂` satisfy `I`. Then the two inputs are distinguishable for
`I` on differentiated inputs.

The continuation has two transactions. The first reads `v` and writes a fresh value `c`. The second
is in a new session, and it reads `c` and then `v`. After `l₁`, this is a violation of each level.
After `l₂`, the reads of `v` have no writer, and the abstract history ignores them.
-/
theorem distinguishable_of_writer [Infinite ν] (h₁ : (ofTrace l₁).Differentiated)
    (h₂ : (ofTrace l₂).Differentiated) (hI : ofTrace l₂ ⊨ I)
    (hw₁ : (ofTrace l₁).writer? k v = some t) (hw₂ : (ofTrace l₂).writer? k v = none) :
    Distinguishable I Admissible.differentiated l₁ l₂ := by
  obtain ⟨c, hcv, hc⟩ := exists_unused_value (l₁ ++ l₂) v
  have hc₁ : ∀ a ∈ l₁, a.txn.lastWrite k ≠ some c :=
    fun a ha => (hc a (List.mem_append_left _ ha) k).2
  have hc₂ := fun a (ha : a ∈ l₂) => hc a (List.mem_append_right _ ha) k
  obtain ⟨s, hs⟩ := exists_unused_session (l₂ ++ [overwriter 0 k v c])
  have hd : ∀ l : List (Arrival κ ν), (ofTrace l).Differentiated →
      (∀ a ∈ l, a.txn.lastWrite k ≠ some c) →
        (ofTrace (l ++ [overwriter 0 k v c, staleReader s k c v])).Differentiated := by
    intro l hl hcl
    have h := differentiated_concat_of_not_writes
      (differentiated_overwriter (s := 0) (v := v) hl hcl)
      (not_writes_staleReader (s := s) (k := k) (c := c) (v := v))
    rwa [List.append_assoc] at h
  exact ⟨[overwriter 0 k v c, staleReader s k c v], hd l₁ h₁ hc₁, hd l₂ h₂ fun a ha => (hc₂ a ha).2,
    fun hiff => not_sat_overwriter_staleReader h₁ hc₁ hw₁
      (hiff.mpr (sat_overwriter_staleReader h₂ hcv hc₂ hw₂ hs hI))⟩

/--
A correct checker on differentiated inputs is in different states after the differentiated inputs
`l₁` and `l₂` if these conditions hold. A value has a writer in `l₁` only, and the history of `l₂`
satisfies the level. The type of the values is infinite.
-/
theorem run_ne_of_writer [Infinite ν] {C : OnlineChecker κ ν}
    (hC : C.Monitors I Admissible.differentiated) (h₁ : (ofTrace l₁).Differentiated)
    (h₂ : (ofTrace l₂).Differentiated) (hI : ofTrace l₂ ⊨ I)
    (hw₁ : (ofTrace l₁).writer? k v = some t) (hw₂ : (ofTrace l₂).writer? k v = none) :
    C.run l₁ ≠ C.run l₂ :=
  hC.run_ne_of_distinguishable (distinguishable_of_writer h₁ h₂ hI hw₁ hw₂)

/--
**The state determines the written values of a satisfied input.** Let a checker be correct on
differentiated inputs, and let the type of the values be infinite. Let the histories of two
differentiated inputs satisfy the level. If the checker is in the same state after the two inputs,
then the same values have a writer in the two inputs.
-/
theorem writer_isSome_eq_of_run_eq [Infinite ν] {C : OnlineChecker κ ν}
    (hC : C.Monitors I Admissible.differentiated) (h₁ : (ofTrace l₁).Differentiated)
    (h₂ : (ofTrace l₂).Differentiated) (hI₁ : ofTrace l₁ ⊨ I) (hI₂ : ofTrace l₂ ⊨ I)
    (he : C.run l₁ = C.run l₂) (k : κ) (v : ν) :
    ((ofTrace l₁).writer? k v).isSome = ((ofTrace l₂).writer? k v).isSome := by
  cases hw₁ : (ofTrace l₁).writer? k v with
  | none =>
    cases hw₂ : (ofTrace l₂).writer? k v with
    | none => rfl
    | some t => exact absurd he.symm (run_ne_of_writer hC h₂ h₁ hI₁ hw₂ hw₁)
  | some t =>
    cases hw₂ : (ofTrace l₂).writer? k v with
    | none => exact absurd he (run_ne_of_writer hC h₁ h₂ hI₂ hw₁ hw₂)
    | some t => rfl

/-! ### Examples without one of the two assumptions -/

/--
**The assumption about the level cannot be omitted.** For each level, a correct checker on
differentiated inputs and two writer-first inputs exist with these properties. The two histories
violate the level. A value has a writer in the first input only, and the checker is in the same
state after the two inputs.

In the proof, two transactions of one session write two values. A third transaction reads the two
values in the reverse order. After a violation, a checker needs no data about the input.
-/
theorem exists_run_eq_of_writer_not_sat (I : Level) :
    ∃ (C : OnlineChecker ℕ ℕ) (l₁ l₂ : List (Arrival ℕ ℕ)) (k v : ℕ),
      C.Monitors I Admissible.differentiated ∧ (Admissible.writerFirst l₁ ∧ ¬ ofTrace l₁ ⊨ I) ∧
        (Admissible.writerFirst l₂ ∧ ¬ ofTrace l₂ ⊨ I) ∧ ((ofTrace l₁).writer? k v).isSome ∧
          (ofTrace l₂).writer? k v = none ∧ C.run l₁ = C.run l₂ := by
  have hrc : ∀ {l : List (Arrival ℕ ℕ)}, ¬ ofTrace l ⊨ .rc → ¬ ofTrace l ⊨ I :=
    fun h hs => h (hs.mono (rc_le I))
  have h₁ : ¬ ofTrace (twoWrites 0 1 ++ [staleReader 0 0 1 0]) ⊨ I := hrc (by decide +kernel)
  have h₂ : ¬ ofTrace (twoWrites 2 3 ++ [staleReader 0 0 3 2]) ⊨ I := hrc (by decide +kernel)
  obtain ⟨C, hC, he⟩ := (exists_monitors_run_eq_iff (by rfl)).mpr
    (not_distinguishable_of_not_sat (A := Admissible.differentiated) (fun _ h => h) h₁ h₂)
  exact ⟨C, _, _, 0, 0, hC, ⟨by decide +kernel, h₁⟩, ⟨by decide +kernel, h₂⟩, by decide +kernel,
    by decide +kernel, he⟩

/-- Let the type of the values have at most one value. Let the history of `l ++ w` be
differentiated, and let no transaction of `w` write a key. Then `w` keeps each level that `l`
satisfies, because each key has at most one writer. -/
theorem sat_append_of_subsingleton [Subsingleton ν] {w : List (Arrival κ ν)}
    (hd : (ofTrace (l ++ w)).Differentiated) (hw : ∀ a ∈ w, ∀ k, ¬ a.txn.Writes k)
    (hI : ofTrace l ⊨ I) : ofTrace (l ++ w) ⊨ I := by
  induction w using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton w a ih =>
    rw [← List.append_assoc] at hd ⊢
    have hd' := hd.of_le (ofTrace_le_of_prefix (List.prefix_append (l ++ w) [a]))
    refine sat_concat_last hd (unread_of_not_writes (hw a (by simp))) ?_
      (ih hd' fun b hb => hw b (List.mem_append_left _ hb))
    intro k v t₁ t₂ _ hw₁ hne hk
    obtain ⟨v', hw₂⟩ := exists_writer_of_writes hd' hk
    rw [Subsingleton.elim v' v, hw₁] at hw₂
    exact absurd (Option.some.inj hw₂).symm hne

/--
**The assumption about the type of the values cannot be omitted.** Let the key and the value have
a type with one element. For each level, a correct checker on differentiated inputs and two
writer-first inputs exist with these properties. The two histories satisfy the level. The value has
a writer in the first input only, and the checker is in the same state after the two inputs.

In the proof, the first input writes the value, and the second input has one transaction with no
operation. No differentiated continuation of the first input writes the value again. Thus each such
continuation keeps the level in the two inputs.
-/
theorem exists_run_eq_of_writer_unit (I : Level) :
    ∃ (C : OnlineChecker Unit Unit) (l₁ l₂ : List (Arrival Unit Unit)),
      C.Monitors I Admissible.differentiated ∧ (Admissible.writerFirst l₁ ∧ ofTrace l₁ ⊨ I) ∧
        (Admissible.writerFirst l₂ ∧ ofTrace l₂ ⊨ I) ∧ ((ofTrace l₁).writer? () ()).isSome ∧
          (ofTrace l₂).writer? () () = none ∧ C.run l₁ = C.run l₂ := by
  have hI₁ : ofTrace [(⟨0, ⟨[.write () ()]⟩⟩ : Arrival Unit Unit)] ⊨ I :=
    Sat.mono (le_ser I) (by decide +kernel)
  have hI₂ : ofTrace [(⟨0, Txn.nil⟩ : Arrival Unit Unit)] ⊨ I :=
    Sat.mono (le_ser I) (by decide +kernel)
  suffices h : ¬ Distinguishable I Admissible.differentiated
      [(⟨0, ⟨[.write () ()]⟩⟩ : Arrival Unit Unit)] [⟨0, Txn.nil⟩] by
    obtain ⟨C, hC, he⟩ := (exists_monitors_run_eq_iff (by rfl)).mpr h
    exact ⟨C, _, _, hC, ⟨by decide +kernel, hI₁⟩, ⟨by decide +kernel, hI₂⟩, by decide +kernel,
      by decide +kernel, he⟩
  rintro ⟨w, hd₁, hd₂, hne⟩
  have hw : ∀ a ∈ w, ∀ k, ¬ a.txn.Writes k := by
    intro a ha k hk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
    exact (List.pairwise_cons.mp (differentiated_ofTrace_iff.mp hd₁)).1 a ha k v rfl hv
  exact hne (iff_of_true (sat_append_of_subsingleton hd₁ hw hI₁)
    (sat_append_of_subsingleton hd₂ hw hI₂))

end Differentiated

/-! ### Clean inputs -/

section Clean

/--
**Clean inputs do not separate two written values.** Two inputs have one transaction each, in the
same session. The transactions write the values `v₁` and `v₂` to the same key. For each level, no
clean continuation gives different verdicts. If `v₁ ≠ v₂`, the value `v₁` has a writer in the first
input only.
-/
theorem not_distinguishable_write_clean (I : Level) (s k v₁ v₂ : ℕ) :
    ¬ Distinguishable I Targets.Clean [⟨s, ⟨[Op.write k v₁]⟩⟩] [⟨s, ⟨[Op.write k v₂]⟩⟩] := by
  by_cases hv : v₁ = v₂
  · subst hv
    exact not_distinguishable_self _
  · refine not_distinguishable_of_sameShape I (.cons ⟨rfl, rfl, rfl⟩ .nil) ?_
    simp only [List.mem_singleton, forall_eq, Txn.lastWrite, Txn.bufAux, Function.update_apply]
    grind

/--
**On clean inputs, a correct checker can forget which value a transaction writes.** A checker exists
that is correct on clean inputs and that is in the same state after two inputs. Each input has one
transaction, and the two transactions write to the same key in the same session. Thus the state of a
correct checker on clean inputs does not always determine the set of the written values. A later
external read of the value in a clean input shows that the value has a writer.
-/
theorem exists_monitors_run_eq_clean (I : Level) (s k v₁ v₂ : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, C.Monitors I Targets.Clean ∧
      C.run [⟨s, ⟨[Op.write k v₁]⟩⟩] = C.run [⟨s, ⟨[Op.write k v₂]⟩⟩] :=
  (exists_monitors_run_eq_iff (by rfl)).mpr (not_distinguishable_write_clean I s k v₁ v₂)

/-- The same statement for inputs with resolved reads in each prefix. -/
theorem exists_monitors_run_eq_prefixResolved (I : Level) (s k v₁ v₂ : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, C.Monitors I Admissible.prefixResolved ∧
      C.run [⟨s, ⟨[Op.write k v₁]⟩⟩] = C.run [⟨s, ⟨[Op.write k v₂]⟩⟩] := by
  obtain ⟨C, hC, h⟩ := exists_monitors_run_eq_clean I s k v₁ v₂
  exact ⟨C, hC.mono fun _ hl => hl.clean, h⟩

/-- The same statement for writer-first inputs. -/
theorem exists_monitors_run_eq_writerFirst (I : Level) (s k v₁ v₂ : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, C.Monitors I Admissible.writerFirst ∧
      C.run [⟨s, ⟨[Op.write k v₁]⟩⟩] = C.run [⟨s, ⟨[Op.write k v₂]⟩⟩] := by
  obtain ⟨C, hC, h⟩ := exists_monitors_run_eq_clean I s k v₁ v₂
  exact ⟨C, hC.mono fun _ hl => hl.clean, h⟩

/--
The statement `run_ne_of_writer` is not true for clean inputs. For each level, a correct checker on
clean inputs and two satisfied writer-first inputs exist with these properties. A value has a
writer in the first input only, and the checker is in the same state after the two inputs.
-/
theorem exists_run_eq_of_writer_clean (I : Level) :
    ∃ (C : OnlineChecker ℕ ℕ) (l₁ l₂ : List (Arrival ℕ ℕ)) (k v : ℕ),
      C.Monitors I Targets.Clean ∧ (Admissible.writerFirst l₁ ∧ ofTrace l₁ ⊨ I) ∧
        (Admissible.writerFirst l₂ ∧ ofTrace l₂ ⊨ I) ∧ ((ofTrace l₁).writer? k v).isSome ∧
          (ofTrace l₂).writer? k v = none ∧ C.run l₁ = C.run l₂ := by
  obtain ⟨C, hC, h⟩ := exists_monitors_run_eq_clean I 0 0 0 1
  exact ⟨C, _, _, 0, 0, hC, ⟨by decide +kernel, Sat.mono (le_ser I) (by decide +kernel)⟩,
    ⟨by decide +kernel, Sat.mono (le_ser I) (by decide +kernel)⟩, by decide +kernel,
    by decide +kernel, h⟩

end Clean

end IsolationMonitoring.Forget
