module

public import IsolationMonitoring.Monitoring.Forget.NewReader
public import IsolationMonitoring.Checker.Reference

/-!
# Dead values

A value is dead if each later external read of the value is a violation. This file shows that the
set of dead values depends on the set of admissible inputs. It examines three sets: the clean
inputs, the writer-first inputs, and the inputs with `prefixResolved`. For each set, let the
history of an admissible input satisfy the level. If a new session can arrive, no written value is
dead. If the inputs have one session only, the dead written values are the overwritten values, for
the levels from RA to SER. After a violation, each value is dead.

In this file, a written value is the last write of a key in a transaction. Only a last write has a
writer (`History.writer?`). An internal read is not a read of a value in the sense of this file.
A transaction can write a dead value, read its own write, and then write a different value. This
internal read is not a violation.

These statements speak about histories. The file `Monitoring/Forget/Versions.lean` examines what
the state of a correct checker must contain.

## Main definitions

* `Forget.Dead I A l k v`: the value `v` of key `k` is dead after the input `l` for the level
  `I` and the admissible inputs `A`.
* `Forget.OneSession A`: the inputs in `A` with at most one session that has arrivals.
* `Forget.Overwritten H k v`: a later transaction of the session of the writer writes the key
  again.

## Main statements

General statements:

* `Forget.Dead.mono_level`, `Forget.Dead.mono_inputs`: a dead value is dead for each stronger level
  and for each smaller set of admissible inputs.
* `Forget.Dead.append`: a dead value stays dead when the input grows.
* `Forget.dead_of_not_sat`: let each admissible input be differentiated. Then each value is dead
  after a violation.

The part `clean`, `writerFirst`, or `prefixResolved` of a name gives the set of admissible inputs.
The statement `Forget.exists_not_dead_of_writes` is about clean inputs.

* `Forget.not_dead_clean`, `Forget.not_dead_writerFirst`, `Forget.not_dead_prefixResolved`:
  **no written value is dead** after an admissible input whose history satisfies the level.
* `Forget.dead_clean_iff`, `Forget.dead_writerFirst_iff`, `Forget.dead_prefixResolved_iff`: after
  an admissible input, a written value is dead if and only if the history violates the level.
* `Forget.exists_not_dead_of_writes`, `Forget.exists_not_dead_writerFirst_of_writes`: let the
  history of an admissible input satisfy the level. Then each transaction with a write has a value
  that is not dead. Thus a checker that rejects each later external read from this transaction is
  not correct.
* `Forget.dead_of_overwritten`: let each admissible input be differentiated. On inputs with one
  session, an overwritten value is dead for each level from RA to SER.
* `Forget.dead_oneSession_clean_iff`, `Forget.dead_oneSession_writerFirst_iff`,
  `Forget.dead_oneSession_prefixResolved_iff`: let the history of an admissible input with one
  session satisfy the level. Then a written value is dead if and only if the level is RA or
  stronger and the value is overwritten. `Forget.dead_oneSession_iff` is the general statement for a
  set `A` of differentiated inputs that contains each reader of the value after the input.
* `Forget.exists_dead_oneSession`: on inputs with one session, a written value can be dead although
  the history satisfies each level.
-/

@[expose] public section

namespace IsolationMonitoring.Forget

open History

section General

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}
  {k : κ} {v : ν} {t : TxnId} {I J : Level} {A A' : List (Arrival κ ν) → Prop}

/--
The value `v` of key `k` is dead after the input `l` for the level `I` and the inputs `A`. Each
admissible longer input violates `I` if a new transaction has an external read of this value.
-/
def Dead (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) (k : κ) (v : ν) :
    Prop :=
  ∀ w, A (l ++ w) → (∃ a ∈ w, (k, v) ∈ a.txn.extReads) → ¬ ofTrace (l ++ w) ⊨ I

/-- A value that is dead for a level is dead for each stronger level. -/
theorem Dead.mono_level (h : I ≤ J) (hd : Dead I A l k v) : Dead J A l k v :=
  fun w hw hr hs => hd w hw hr (hs.mono h)

/-- A value that is dead for a set of inputs is dead for each smaller set of inputs. -/
theorem Dead.mono_inputs (hA : ∀ l, A' l → A l) (hd : Dead I A l k v) : Dead I A' l k v :=
  fun w hw => hd w (hA _ hw)

/-- A dead value stays dead when the input grows. -/
theorem Dead.append (hd : Dead I A l k v) (w : List (Arrival κ ν)) : Dead I A (l ++ w) k v := by
  rintro w' hw ⟨a, ha, hkv⟩
  rw [List.append_assoc] at hw ⊢
  exact hd (w ++ w') hw ⟨a, List.mem_append_right _ ha, hkv⟩

/-- Let each admissible input be differentiated. Then each value is dead after a violation. -/
theorem dead_of_not_sat (hA : ∀ l, A l → (ofTrace l).Differentiated) (hI : ¬ ofTrace l ⊨ I) :
    Dead I A l k v :=
  fun _ hw _ => not_sat_of_le (ofTrace_le_of_prefix (List.prefix_append _ _)) (hA _ hw) hI

/-- Let the history of `l` be differentiated, and let it satisfy `I`. Let a reader of the value `v`
be admissible after `l` in each new session. Then `v` is not dead. -/
theorem not_dead_of_reader (hd : (ofTrace l).Differentiated) (hI : ofTrace l ⊨ I)
    (hA : ∀ s, (∀ a ∈ l, a.sid ≠ s) → A (l ++ [reader s k v])) : ¬ Dead I A l k v := by
  intro hdead
  obtain ⟨s, hs⟩ := exists_unused_session l
  exact hdead [reader s k v] (hA s hs) ⟨_, List.mem_singleton_self _, mem_extReads_reader.mpr rfl⟩
    ((sat_reader_iff hd hs).mpr hI)

/--
**No written value is dead (writer-first inputs).** Let the history of a writer-first input
satisfy `I`. Then a value that has a writer is not dead.
-/
theorem not_dead_writerFirst (hl : Admissible.writerFirst l) (hI : ofTrace l ⊨ I)
    (hw : (ofTrace l).writer? k v = some t) : ¬ Dead I Admissible.writerFirst l k v :=
  not_dead_of_reader hl.1 hI fun _ _ => writerFirst_reader hl hw

/--
**No written value is dead (inputs with resolved reads in each prefix).** Let `prefixResolved`
hold for the input, and let its history satisfy `I`. Then a value that has a writer is not dead.
-/
theorem not_dead_prefixResolved (hl : Admissible.prefixResolved l) (hI : ofTrace l ⊨ I)
    (hw : (ofTrace l).writer? k v = some t) : ¬ Dead I Admissible.prefixResolved l k v :=
  not_dead_of_reader hl.1 hI fun _ _ => prefixResolved_reader hl hw

/-- After a writer-first input, a written value is dead for `I` if and only if the history violates
`I`. -/
theorem dead_writerFirst_iff (hl : Admissible.writerFirst l)
    (hw : (ofTrace l).writer? k v = some t) :
    Dead I Admissible.writerFirst l k v ↔ ¬ ofTrace l ⊨ I :=
  ⟨fun hdead hI => not_dead_writerFirst hl hI hw hdead, dead_of_not_sat fun _ h => h.1⟩

/-- Let `prefixResolved` hold for the input. Then a written value is dead for `I` if and only if the
history violates `I`. -/
theorem dead_prefixResolved_iff (hl : Admissible.prefixResolved l)
    (hw : (ofTrace l).writer? k v = some t) :
    Dead I Admissible.prefixResolved l k v ↔ ¬ ofTrace l ⊨ I :=
  ⟨fun hdead hI => not_dead_prefixResolved hl hI hw hdead, dead_of_not_sat fun _ h => h.1⟩

/--
**Each transaction with a write has a value that is not dead (writer-first inputs).** Let the
history of a writer-first input satisfy `I`. Then each transaction that writes a key `k` is the
writer of a value of `k` that is not dead.
-/
theorem exists_not_dead_writerFirst_of_writes (hl : Admissible.writerFirst l)
    (hI : ofTrace l ⊨ I) (hk : ((ofTrace l).txn t).Writes k) :
    ∃ v, (ofTrace l).writer? k v = some t ∧ ¬ Dead I Admissible.writerFirst l k v := by
  obtain ⟨v, hv⟩ := exists_writer_of_writes hl.1 hk
  exact ⟨v, hv, not_dead_writerFirst hl hI hv⟩

end General

section Clean

variable {l : List (Arrival ℕ ℕ)} {k v : ℕ} {t : TxnId} {I : Level}

/--
**No written value is dead (clean inputs).** Let the history of a clean input satisfy `I`. Then a
value that has a writer is not dead.
-/
theorem not_dead_clean (hl : Targets.Clean l) (hI : ofTrace l ⊨ I)
    (hw : (ofTrace l).writer? k v = some t) : ¬ Dead I Targets.Clean l k v :=
  not_dead_of_reader hl.1.differentiated hI fun _ _ => clean_reader hl hw

/-- After a clean input, a written value is dead for `I` if and only if the history violates
`I`. -/
theorem dead_clean_iff (hl : Targets.Clean l) (hw : (ofTrace l).writer? k v = some t) :
    Dead I Targets.Clean l k v ↔ ¬ ofTrace l ⊨ I :=
  ⟨fun hdead hI => not_dead_clean hl hI hw hdead, dead_of_not_sat fun _ h => h.1.differentiated⟩

/--
**Each transaction with a write has a value that is not dead (clean inputs).** Let the history of
a clean input satisfy `I`. Then each transaction that writes a key `k` is the writer of a value of
`k` that is not dead. Thus a checker is not correct if it rejects each later external read from
this transaction.
-/
theorem exists_not_dead_of_writes (hl : Targets.Clean l) (hI : ofTrace l ⊨ I)
    (hk : ((ofTrace l).txn t).Writes k) :
    ∃ v, (ofTrace l).writer? k v = some t ∧ ¬ Dead I Targets.Clean l k v := by
  obtain ⟨v, hv⟩ := exists_writer_of_writes hl.1.differentiated hk
  exact ⟨v, hv, not_dead_clean hl hI hv⟩

end Clean

/-! ### Inputs with one session -/

section OneSession

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}
  {k : κ} {v : ν} {t : TxnId} {I : Level} {A : List (Arrival κ ν) → Prop}

omit [DecidableEq κ] [DecidableEq ν] in
/-- The inputs in `A` whose arrivals are all in one session. The index of the session can be
different from `0`. The empty input is a member if it is in `A`. -/
def OneSession (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  A l ∧ SingleSession l

/-- The value `v` of key `k` has a writer, and a later transaction of the same session writes `k`
again. -/
def Overwritten (H : History κ ν) (k : κ) (v : ν) : Prop :=
  ∃ t t', H.writer? k v = some t ∧ H.so t t' ∧ (H.txn t').Writes k

/--
**An overwritten value is dead on inputs with one session.** Let each admissible input be
differentiated. For each level from RA to SER, a later external read of the value violates the
level. The reader is after the second writer in the session order. Thus Read Atomic puts the second
writer before the first writer.
-/
theorem dead_of_overwritten (hA : ∀ l, A l → (ofTrace l).Differentiated) (hI : .ra ≤ I)
    (ho : Overwritten (ofTrace l) k v) : Dead I (OneSession A) l k v := by
  rintro w ⟨hAw, s, hs⟩ ⟨a, ha, hkv⟩ hsat
  obtain ⟨t, t', hw, hso, hk⟩ := ho
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem ha
  have hd := hA _ hAw
  have hle : ofTrace l ≤ ofTrace (l ++ (w₁ ++ a :: w₂)) :=
    ofTrace_le_of_prefix (List.prefix_append _ _)
  have hr := nextId_mem_ofTrace_split (l ++ w₁) w₂ a
  have htxn := txn_ofTrace_split (l ++ w₁) w₂ a
  rw [List.append_assoc] at hr htxn
  -- The new reader is a session successor of `t'`.
  have hso' : (ofTrace (l ++ (w₁ ++ a :: w₂))).so t' ((ofTrace (l ++ w₁)).nextId a.sid) := by
    obtain ⟨b, hb, hbt, -⟩ := exists_arrival_of_mem_ofTrace hso.mem_right
    have hsid : t'.sid = a.sid :=
      hbt.symm.trans ((hs b (List.mem_append_left _ hb)).trans (hs a (by simp)).symm)
    have hm := mem_of_le (ofTrace_le_of_prefix (List.prefix_append l w₁)) hso.mem_right
    rw [mem_def, hsid] at hm
    exact ⟨hsid, hm, hr⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem
    (mem_toAbs_reads.mpr ⟨v, htxn.symm ▸ hkv, writer?_of_le hle hd hw⟩)
  obtain ⟨co, hco⟩ := hsat.mono hI
  have := hco.strictTotal
  have h₁ : co t t' := hco.rel_le _ _ (Or.inl (so_of_le hle hso))
  have hne : t' ≠ t := fun e => Std.Irrefl.irrefl (r := co) t (e ▸ h₁)
  have hk' : ((ofTrace (l ++ (w₁ ++ a :: w₂))).txn t').Writes k := by
    rw [txn_of_le hle hso.mem_right]
    exact hk
  have h₂ : co t' t := hco.ax _ j k t t' hj hne hk' (Or.inl hso')
  exact Std.Irrefl.irrefl t (IsTrans.trans t t' t h₁ h₂)

/-- Let the history of `l` be differentiated, and let each arrival of `l` use the session `s`. Then
a reader of a value that is not overwritten keeps each level, at the end of the session `s`. -/
theorem sat_reader_oneSession {s : ℕ} (hd : (ofTrace l).Differentiated)
    (hs : ∀ a ∈ l, a.sid = s) (ho : ¬ Overwritten (ofTrace l) k v) (hI : ofTrace l ⊨ I) :
    ofTrace (l ++ [reader s k v]) ⊨ I := by
  refine sat_concat_last (differentiated_reader hd) (unread_of_not_writes not_writes_reader) ?_ hI
  intro k' v' t₁ t₂ hkv hw hne hk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_extReads_reader.mp hkv)
  have hsid : ∀ t ∈ ofTrace l, t.sid = s := fun t ht => by
    obtain ⟨a, ha, hat, -⟩ := exists_arrival_of_mem_ofTrace ht
    exact hat.symm.trans (hs a ha)
  have h₁ := mem_of_writer? hw
  have h₂ : t₂ ∈ ofTrace l := mem_of_toAbs_writes hk
  have hsid' : t₂.sid = t₁.sid := (hsid t₂ h₂).trans (hsid t₁ h₁).symm
  rcases Nat.lt_trichotomy t₂.idx t₁.idx with h | h | h
  · exact ⟨hsid', h, h₁⟩
  · refine absurd ?_ hne
    cases t₁
    cases t₂
    simp_all
  · exact absurd ⟨t₁, t₂, hw, ⟨hsid'.symm, h, h₂⟩, hk⟩ ho

/-- Let the history of `l` be differentiated. Then a reader keeps Read Committed. The session of the
reader can be old. -/
theorem sat_reader_rc {s : ℕ} (hd : (ofTrace l).Differentiated) (hI : ofTrace l ⊨ .rc) :
    ofTrace (l ++ [reader s k v]) ⊨ .rc :=
  sat_concat_rc hd not_writes_reader (Nat.le_refl 1) hI

/--
**The dead values on inputs with one session.** Let each input in `A` be differentiated. Let `l` be
an input in `A` with one session whose history satisfies `I`. Let each reader of `v` after `l` be in
`A`. Then `v` is dead if and only if the level is RA or stronger and the value is overwritten.
-/
theorem dead_oneSession_iff (hA : ∀ l, A l → (ofTrace l).Differentiated)
    (hl : OneSession A l) (hI : ofTrace l ⊨ I) (hr : ∀ s, A (l ++ [reader s k v])) :
    Dead I (OneSession A) l k v ↔ .ra ≤ I ∧ Overwritten (ofTrace l) k v := by
  refine ⟨fun hdead => ?_, fun h => dead_of_overwritten hA h.1 h.2⟩
  obtain ⟨hAl, s, hs⟩ := hl
  have hno : ¬ ofTrace (l ++ [reader s k v]) ⊨ I := by
    refine hdead [reader s k v] ⟨hr s, s, fun a ha => ?_⟩
      ⟨_, List.mem_singleton_self _, mem_extReads_reader.mpr rfl⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hs a ha
    · rw [List.mem_singleton.mp ha]
  constructor
  · by_contra hlt
    have hrc : I = .rc := by
      cases I <;> first | rfl | exact absurd (by decide) hlt
    subst hrc
    exact hno (sat_reader_rc (hA l hAl) hI)
  · by_contra ho
    exact hno (sat_reader_oneSession (hA l hAl) hs ho hI)

/-- Let the history of a writer-first input with one session satisfy `I`. Then a written value is
dead if and only if the level is RA or stronger and the value is overwritten. -/
theorem dead_oneSession_writerFirst_iff (hl : OneSession Admissible.writerFirst l)
    (hI : ofTrace l ⊨ I) (hw : (ofTrace l).writer? k v = some t) :
    Dead I (OneSession Admissible.writerFirst) l k v ↔
      .ra ≤ I ∧ Overwritten (ofTrace l) k v :=
  dead_oneSession_iff (fun _ h => h.1) hl hI fun _ => writerFirst_reader hl.1 hw

/-- Let `prefixResolved` hold for an input with one session, and let its history satisfy `I`. Then a
written value is dead if and only if the level is RA or stronger and the value is overwritten. -/
theorem dead_oneSession_prefixResolved_iff (hl : OneSession Admissible.prefixResolved l)
    (hI : ofTrace l ⊨ I) (hw : (ofTrace l).writer? k v = some t) :
    Dead I (OneSession Admissible.prefixResolved) l k v ↔
      .ra ≤ I ∧ Overwritten (ofTrace l) k v :=
  dead_oneSession_iff (fun _ h => h.1) hl hI fun _ => prefixResolved_reader hl.1 hw

/-- Let the history of a clean input with one session satisfy `I`. Then a written value is dead if
and only if the level is RA or stronger and the value is overwritten. -/
theorem dead_oneSession_clean_iff {l : List (Arrival ℕ ℕ)} {k v : ℕ}
    (hl : OneSession Targets.Clean l) (hI : ofTrace l ⊨ I)
    (hw : (ofTrace l).writer? k v = some t) :
    Dead I (OneSession Targets.Clean) l k v ↔ .ra ≤ I ∧ Overwritten (ofTrace l) k v :=
  dead_oneSession_iff (fun _ h => h.1.differentiated) hl hI fun _ => clean_reader hl.1 hw

/--
**A dead value exists.** An input exists whose history satisfies each level and in which a value
has these properties:

* The value has a writer.
* A later external read of the value gives a writer-first input with one session.
* On clean inputs with one session, the value is dead for the levels from RA to SER, and it is not
  dead for RC. The same is true on writer-first inputs with one session.

In the proof, one session writes the values `0` and `1` to one key.
-/
theorem exists_dead_oneSession :
    ∃ (l : List (Arrival ℕ ℕ)) (k v : ℕ), (∀ I, ofTrace l ⊨ I) ∧
      ((ofTrace l).writer? k v).isSome ∧
        (∃ s, OneSession Admissible.writerFirst (l ++ [reader s k v])) ∧
          ∀ I, (Dead I (OneSession Targets.Clean) l k v ↔ .ra ≤ I) ∧
            (Dead I (OneSession Admissible.writerFirst) l k v ↔ .ra ≤ I) := by
  let l : List (Arrival ℕ ℕ) := [⟨0, ⟨[.write 0 0]⟩⟩, ⟨0, ⟨[.write 0 1]⟩⟩]
  have hl : Admissible.writerFirst l := by decide +kernel
  have hI : ∀ I, ofTrace l ⊨ I := fun I => Sat.mono (Level.le_ser I) (by decide +kernel)
  have hw : (ofTrace l).writer? 0 0 = some ⟨0, 0⟩ := by decide +kernel
  have ho : Overwritten (ofTrace l) 0 0 :=
    ⟨⟨0, 0⟩, ⟨0, 1⟩, hw, by decide +kernel, by decide +kernel⟩
  have hs : ∃ s, ∀ a ∈ l, a.sid = s := ⟨0, by decide⟩
  exact ⟨l, 0, 0, hI, by decide +kernel, ⟨0, writerFirst_reader hl hw, 0, by decide⟩, fun I =>
    ⟨(dead_oneSession_clean_iff ⟨hl.clean, hs⟩ (hI I) hw).trans (and_iff_left ho),
      (dead_oneSession_writerFirst_iff ⟨hl, hs⟩ (hI I) hw).trans (and_iff_left ho)⟩⟩

end OneSession

end IsolationMonitoring.Forget
