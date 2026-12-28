module

public import IsolationMonitoring.Monitoring.Optimal.NoLateWriter

/-!
# Removal of external reads without a writer

An external read that returns a value without a writer is not in the abstract history. This file
defines the input without such reads, and it shows that the input keeps its abstract history.
Thus the two inputs satisfy the same levels. The new input of an input without a late writer is
writer-first.

The statements connect the inputs without a late writer (`Admissible.noLateWriter`) with the
writer-first inputs (`Admissible.writerFirst`). A statement about the levels on writer-first inputs
gives the same statement on the inputs without a late writer.

## Main definitions

* `Txn.eraseReads keep T`: the transaction `T` without the external reads `(k, v)` for which
  `keep k v` is `false`.
* `History.eraseReads keep l`: the input `l` with `Txn.eraseReads keep` for each transaction.
* `History.eraseUnresolved l`: the input `l` without the external reads that have no writer in
  `l`.

## Main statements

* `Txn.lastWrite_eraseReads`, `Txn.writeKeys_eraseReads`, `Txn.extReads_eraseReads`,
  `Txn.IntConsistent.eraseReads`: the last writes and the write keys do not change, the external
  reads are the external reads that `keep` accepts, and internal consistency stays.
* `History.toAbs_ofTrace_eraseReads`: if `keep` accepts each value with a writer, the abstract
  history does not change.
* `History.sat_ofTrace_eraseReads`, `History.sat_ofTrace_eraseUnresolved`: the two inputs satisfy
  the same levels.
* `Admissible.noLateWriter.writerFirst_eraseReads`,
  `Admissible.noLateWriter.writerFirst_eraseUnresolved`: let `l` have no late writer. If `keep`
  accepts only values with a writer, the new input is writer-first.
* `History.eraseReads_eq_self`: if `keep` accepts each external read, the input does not change.
* `History.extReads_eraseUnresolved`: the external reads of an arrival after the removal.
-/

@[expose] public section

namespace IsolationMonitoring

/-! ### One transaction -/

namespace Txn

variable {κ ν : Type} [DecidableEq κ] {keep : κ → ν → Bool}

/-- The operations `ops` without the external reads that `keep` rejects, if the write buffer was
`w` before. -/
def eraseReadsAux (keep : κ → ν → Bool) (w : κ → Option ν) : List (Op κ ν) → List (Op κ ν)
  | [] => []
  | .read k v :: os =>
    if (w k).isSome || keep k v then .read k v :: eraseReadsAux keep w os
    else eraseReadsAux keep w os
  | .write k v :: os => .write k v :: eraseReadsAux keep (Function.update w k (some v)) os

/-- The transaction without the external reads `(k, v)` for which `keep k v` is `false`. The
writes and the reads of a key after a write of the key stay. -/
def eraseReads (keep : κ → ν → Bool) (t : Txn κ ν) : Txn κ ν :=
  ⟨eraseReadsAux keep (fun _ => none) t.ops⟩

@[simp] theorem eraseReads_nil : (nil : Txn κ ν).eraseReads keep = nil := rfl

theorem bufAux_eraseReadsAux (w w' : κ → Option ν) (ops : List (Op κ ν)) :
    bufAux w' (eraseReadsAux keep w ops) = bufAux w' ops := by
  induction ops generalizing w w' with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | read k v =>
      rw [eraseReadsAux]
      split
      · exact ih w w'
      · exact ih w w'
    | write k v => exact ih _ _

/-- The removal of external reads does not change the last writes. -/
@[simp] theorem lastWrite_eraseReads (t : Txn κ ν) (k : κ) :
    (t.eraseReads keep).lastWrite k = t.lastWrite k :=
  congrFun (bufAux_eraseReadsAux _ _ t.ops) k

/-- The removal of external reads does not change the write keys. -/
@[simp] theorem writeKeys_eraseReads (t : Txn κ ν) :
    (t.eraseReads keep).writeKeys = t.writeKeys := by
  have key : ∀ (ops : List (Op κ ν)) (w : κ → Option ν),
      (eraseReadsAux keep w ops).filterMap Op.writeKey? = ops.filterMap Op.writeKey? := by
    intro ops
    induction ops with
    | nil => intro w; rfl
    | cons o os ih =>
      intro w
      cases o with
      | read k v =>
        have hr : Op.writeKey? (Op.read k v) = none := rfl
        rw [eraseReadsAux]
        split <;> simp only [List.filterMap_cons, hr, ih]
      | write k v =>
        have hw : Op.writeKey? (Op.write k v) = some k := rfl
        simp only [eraseReadsAux, List.filterMap_cons, hw, ih]
  exact key t.ops _

/-- The external reads after the removal are the external reads that `keep` accepts. -/
theorem extReads_eraseReads (t : Txn κ ν) :
    (t.eraseReads keep).extReads = t.extReads.filter fun kv => keep kv.1 kv.2 := by
  have key : ∀ (ops : List (Op κ ν)) (w : κ → Option ν),
      extReadsAux w (eraseReadsAux keep w ops) =
        (extReadsAux w ops).filter fun kv => keep kv.1 kv.2 := by
    intro ops
    induction ops with
    | nil => intro w; rfl
    | cons o os ih =>
      intro w
      cases o with
      | read k v =>
        by_cases hw : (w k).isSome
        · simp [eraseReadsAux, extReadsAux, hw, ih]
        · by_cases hk : keep k v <;> simp [eraseReadsAux, extReadsAux, hw, hk, ih]
      | write k v => simp [eraseReadsAux, extReadsAux, ih]
  exact key t.ops _

/-- The removal of external reads keeps internal consistency. -/
theorem IntConsistent.eraseReads [DecidableEq ν] {t : Txn κ ν} (h : t.IntConsistent) :
    (t.eraseReads keep).IntConsistent := by
  have key : ∀ (ops : List (Op κ ν)) (w : κ → Option ν),
      intConsAux w ops = true → intConsAux w (eraseReadsAux keep w ops) = true := by
    intro ops
    induction ops with
    | nil => intro w _; rfl
    | cons o os ih =>
      intro w h
      cases o with
      | read k v =>
        rw [intConsAux, Bool.and_eq_true] at h
        rw [eraseReadsAux]
        split
        · rw [intConsAux, Bool.and_eq_true]
          exact ⟨h.1, ih w h.2⟩
        · exact ih w h.2
      | write k v => exact ih _ h
  exact key t.ops _ h

/-- If `keep` accepts each external read, the transaction does not change. -/
theorem eraseReads_eq_self {t : Txn κ ν} (h : ∀ kv ∈ t.extReads, keep kv.1 kv.2 = true) :
    t.eraseReads keep = t := by
  have key : ∀ (ops : List (Op κ ν)) (w : κ → Option ν),
      (∀ kv ∈ extReadsAux w ops, keep kv.1 kv.2 = true) → eraseReadsAux keep w ops = ops := by
    intro ops
    induction ops with
    | nil => intro w _; rfl
    | cons o os ih =>
      intro w h
      cases o with
      | read k v =>
        by_cases hw : (w k).isSome
        · have h' : ∀ kv ∈ extReadsAux w os, keep kv.1 kv.2 = true := by
            simpa [extReadsAux, hw] using h
          simp [eraseReadsAux, hw, ih w h']
        · have h' : keep k v = true ∧ ∀ kv ∈ extReadsAux w os, keep kv.1 kv.2 = true := by
            simpa [extReadsAux, hw] using h
          simp [eraseReadsAux, h'.1, ih w h'.2]
      | write k v => simp [eraseReadsAux, ih _ h]
  obtain ⟨ops⟩ := t
  exact congrArg Txn.mk (key ops _ h)

end Txn

/-! ### One input -/

namespace History

variable {κ ν : Type} [DecidableEq κ] {keep : κ → ν → Bool} {l l₁ l₂ : List (Arrival κ ν)}
  {a : Arrival κ ν} {t : TxnId}

/-- The input with `Txn.eraseReads keep` for each transaction. The sessions do not change. -/
def eraseReads (keep : κ → ν → Bool) (l : List (Arrival κ ν)) : List (Arrival κ ν) :=
  l.map fun a => ⟨a.sid, a.txn.eraseReads keep⟩

/-- The input without the external reads that have no writer in the input. -/
def eraseUnresolved [DecidableEq ν] (l : List (Arrival κ ν)) : List (Arrival κ ν) :=
  eraseReads (fun k v => ((ofTrace l).writer? k v).isSome) l

@[simp] theorem eraseReads_nil : eraseReads keep ([] : List (Arrival κ ν)) = [] := rfl

theorem eraseReads_append (l₁ l₂ : List (Arrival κ ν)) :
    eraseReads keep (l₁ ++ l₂) = eraseReads keep l₁ ++ eraseReads keep l₂ :=
  List.map_append

@[simp] theorem length_eraseReads (l : List (Arrival κ ν)) :
    (eraseReads keep l).length = l.length :=
  List.length_map _

/-- An arrival of the new input comes from an arrival of the old input. -/
theorem mem_eraseReads {b : Arrival κ ν} :
    b ∈ eraseReads keep l ↔ ∃ a ∈ l, b = ⟨a.sid, a.txn.eraseReads keep⟩ := by
  simp [eraseReads, eq_comm]

/-- If `keep` accepts each external read of the input, the input does not change. -/
theorem eraseReads_eq_self (h : ∀ a ∈ l, ∀ kv ∈ a.txn.extReads, keep kv.1 kv.2 = true) :
    eraseReads keep l = l := by
  rw [eraseReads]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun a ha => ?_
  rw [Txn.eraseReads_eq_self (h a ha)]
  rfl

theorem pushAt_map {α β : Type} (g : α → β) (L : List (List α)) (s : ℕ) (a : α) :
    pushAt (L.map (List.map g)) s (g a) = (pushAt L s a).map (List.map g) := by
  induction s generalizing L with
  | zero => cases L <;> simp [pushAt]
  | succ s ih =>
    cases L with
    | nil => simpa [pushAt] using ih []
    | cons x xs => simp [pushAt, ih]

/-- The sessions of the new history. -/
theorem sessions_ofTrace_eraseReads (keep : κ → ν → Bool) (l : List (Arrival κ ν)) :
    (ofTrace (eraseReads keep l)).sessions =
      (ofTrace l).sessions.map (List.map (Txn.eraseReads keep)) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [eraseReads_append]
    change (ofTrace (eraseReads keep l ++ [⟨a.sid, a.txn.eraseReads keep⟩])).sessions = _
    rw [ofTrace_concat, ofTrace_concat]
    change pushAt (ofTrace (eraseReads keep l)).sessions a.sid (a.txn.eraseReads keep) = _
    rw [ih, pushAt_map]
    rfl

theorem session_ofTrace_eraseReads (s : ℕ) :
    (ofTrace (eraseReads keep l)).session s =
      ((ofTrace l).session s).map (Txn.eraseReads keep) := by
  rw [session, sessions_ofTrace_eraseReads, session]
  exact List.getD_map _ [] (List.map (Txn.eraseReads keep))

/-- The two histories have the same identifiers. -/
theorem mem_ofTrace_eraseReads : t ∈ ofTrace (eraseReads keep l) ↔ t ∈ ofTrace l := by
  rw [mem_def, mem_def, session_ofTrace_eraseReads, List.length_map]

/-- The transaction of an identifier in the new history. -/
theorem txn_ofTrace_eraseReads (t : TxnId) :
    (ofTrace (eraseReads keep l)).txn t = ((ofTrace l).txn t).eraseReads keep := by
  rw [txn, session_ofTrace_eraseReads, txn]
  exact List.getD_map _ Txn.nil (Txn.eraseReads keep)

theorem ids_ofTrace_eraseReads : (ofTrace (eraseReads keep l)).ids = (ofTrace l).ids := by
  simp only [ids, sessions_ofTrace_eraseReads, session_ofTrace_eraseReads, List.length_map]

variable [DecidableEq ν]

/-- The two histories have the same writers. -/
theorem writer?_ofTrace_eraseReads (k : κ) (v : ν) :
    (ofTrace (eraseReads keep l)).writer? k v = (ofTrace l).writer? k v := by
  simp only [writer?, ids_ofTrace_eraseReads, txn_ofTrace_eraseReads, Txn.lastWrite_eraseReads]

theorem filterMap_filter_of_eq_none {α β : Type} (f : α → Option β) (p : α → Bool)
    (L : List α) (h : ∀ x ∈ L, p x = false → f x = none) :
    (L.filter p).filterMap f = L.filterMap f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hp : p x = true
    · simp [hp, List.filterMap_cons, ih']
    · have hx := h x List.mem_cons_self (by simpa using hp)
      simp [hp, hx, ih']

/-- If `keep` accepts each value with a writer, the removal does not change the abstract
history. -/
theorem toAbs_ofTrace_eraseReads
    (h : ∀ k v, ((ofTrace l).writer? k v).isSome → keep k v = true) :
    (ofTrace (eraseReads keep l)).toAbs = (ofTrace l).toAbs := by
  have hso : (ofTrace (eraseReads keep l)).so = (ofTrace l).so := by
    funext a b
    simp only [so, mem_ofTrace_eraseReads]
  have hres : (ofTrace (eraseReads keep l)).resolve = (ofTrace l).resolve := by
    funext kv
    simp only [resolve, writer?_ofTrace_eraseReads]
  have hreads : ∀ t, (((ofTrace l).txn t).eraseReads keep).extReads.filterMap (ofTrace l).resolve =
      ((ofTrace l).txn t).extReads.filterMap (ofTrace l).resolve := by
    intro t
    rw [Txn.extReads_eraseReads]
    refine filterMap_filter_of_eq_none _ _ _ fun kv _ hk => ?_
    have hn : (ofTrace l).writer? kv.1 kv.2 = none := by
      rw [← Option.not_isSome_iff_eq_none]
      exact fun hs => by simp [h kv.1 kv.2 hs] at hk
    simp [resolve, hn]
  simp only [toAbs, hso, txn_ofTrace_eraseReads, Txn.writeKeys_eraseReads]
  congr 1
  funext t
  rw [hres]
  exact hreads t

/-- If `keep` accepts each value with a writer, the two inputs satisfy the same levels. -/
theorem sat_ofTrace_eraseReads {I : Level}
    (h : ∀ k v, ((ofTrace l).writer? k v).isSome → keep k v = true) :
    ofTrace (eraseReads keep l) ⊨ I ↔ ofTrace l ⊨ I := by
  rw [sat_def, sat_def, toAbs_ofTrace_eraseReads h]

/-- The removal of the external reads without a writer does not change the abstract history. -/
theorem toAbs_ofTrace_eraseUnresolved (l : List (Arrival κ ν)) :
    (ofTrace (eraseUnresolved l)).toAbs = (ofTrace l).toAbs :=
  toAbs_ofTrace_eraseReads fun _ _ h => h

/-- An input and the input without the external reads without a writer satisfy the same
levels. -/
theorem sat_ofTrace_eraseUnresolved {I : Level} (l : List (Arrival κ ν)) :
    ofTrace (eraseUnresolved l) ⊨ I ↔ ofTrace l ⊨ I :=
  sat_ofTrace_eraseReads fun _ _ h => h

/-- The external reads of an arrival after the removal of the reads without a writer. -/
theorem extReads_eraseUnresolved {b : Arrival κ ν} (hb : b ∈ eraseUnresolved l) :
    ∃ a ∈ l, b.sid = a.sid ∧ b.txn.lastWrite = a.txn.lastWrite ∧
      b.txn.writeKeys = a.txn.writeKeys ∧
      b.txn.extReads =
        a.txn.extReads.filter fun kv => ((ofTrace l).writer? kv.1 kv.2).isSome := by
  obtain ⟨a, ha, rfl⟩ := mem_eraseReads.mp hb
  exact ⟨a, ha, rfl, funext fun k => Txn.lastWrite_eraseReads _ k, Txn.writeKeys_eraseReads _,
    Txn.extReads_eraseReads _⟩

end History

/-! ### Writer-first inputs -/

namespace Admissible

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {keep : κ → ν → Bool}
  {l : List (Arrival κ ν)}

/-- Let `l` have no late writer, and let `keep` accept only values with a writer. Then the input
without the external reads that `keep` rejects is writer-first. -/
theorem noLateWriter.writerFirst_eraseReads (h : noLateWriter l)
    (hk : ∀ k v, keep k v = true → ((ofTrace l).writer? k v).isSome) :
    Admissible.writerFirst (eraseReads keep l) := by
  obtain ⟨h₁, h₂, h₃⟩ := noLateWriter_iff.mp h
  refine writerFirst_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [eraseReads, List.pairwise_map]
    simpa only [Txn.lastWrite_eraseReads] using h₁
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_eraseReads.mp hb
    exact (h₂ a ha).eraseReads
  · intro p b q hl kv hkv
    obtain ⟨p', r, rfl, rfl, hr⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨a, q', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hr
    rw [Txn.extReads_eraseReads, List.mem_filter] at hkv
    rcases h₃ p' a q' rfl kv hkv.1 with ⟨c, hc, hcv⟩ | hn
    · exact ⟨⟨c.sid, c.txn.eraseReads keep⟩, List.mem_map_of_mem hc, by simpa using hcv⟩
    · obtain ⟨c, hc, hcv⟩ := writer?_ofTrace_isSome_iff.mp (hk kv.1 kv.2 hkv.2)
      exact absurd hcv (hn c hc)

/-- The input without the external reads without a writer is writer-first, if the input has no
late writer. -/
theorem noLateWriter.writerFirst_eraseUnresolved (h : noLateWriter l) :
    Admissible.writerFirst (eraseUnresolved l) :=
  h.writerFirst_eraseReads fun _ _ hk => hk

/-- A writer-first input has no external read without a writer. Thus the removal does not change
it. -/
theorem writerFirst.eraseUnresolved_eq (h : writerFirst l) : eraseUnresolved l = l :=
  eraseReads_eq_self fun a ha kv hkv => by
    obtain ⟨b, hb, hbv⟩ := readsResolved_ofTrace_iff.mp h.readsResolved a ha kv hkv
    exact writer?_ofTrace_isSome_iff.mpr ⟨b, hb, hbv⟩

end Admissible

end IsolationMonitoring
