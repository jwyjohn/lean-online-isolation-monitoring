module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.EraseReads

/-!
# From inputs without a late writer to writer-first inputs

The property `OnlineChecker.Exact` on the inputs without a late writer
(`Admissible.noLateWriter`) compares a checker with the checkers that are correct on these inputs.
The set of writer-first inputs (`Admissible.writerFirst`) is smaller. This file gives the
statement for writer-first inputs that follows.

Collect the pairs `(k, v)` for which some transaction has `v` as its last write of key `k`.
Two writer-first inputs have the same writer-first continuations if and only if these sets
agree. Suppose a common continuation under `Admissible.noLateWriter` separates two such inputs.
Removing its external reads without a writer gives a common writer-first continuation.
The removal preserves both abstract histories, so this continuation still separates the inputs.

## Main statements

* `OnlineChecker.sameFutures_writerFirst_iff`: two writer-first inputs have the same writer-first
  continuations if and only if they have the same last writes.
* `OnlineChecker.Distinguishable.writerFirst_of_noLateWriter`: two writer-first inputs with the
  same last writes that are distinguishable with inputs without a late writer are distinguishable
  with writer-first inputs.
* `OnlineChecker.Exact.exactRel_writerFirst`: **the bridge.** A checker that is exact on the inputs
  without a late writer has the property `ExactRel` on the writer-first inputs: it is in
  different states only after distinguishable inputs, for each two writer-first inputs with the
  same admissible continuations.
* `OnlineChecker.Exact.exactRel_writerFirst_of_subset`: the same statement for a class of
  writer-first inputs.
* `OnlineChecker.Distinguishable.writerFirst_of_prefixResolved`,
  `OnlineChecker.Exact.writerFirst_of_prefixResolved`: let each admissible input be
  prefix-resolved. Then two distinguishable writer-first inputs are distinguishable with
  writer-first inputs, and an exact checker is exact on the writer-first inputs of its class.
-/

@[expose] public section

namespace IsolationMonitoring

open History Admissible

namespace OnlineChecker

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {C : OnlineChecker κ ν} {I : Level}
  {l₁ l₂ : List (Arrival κ ν)}

/-- A read of the value `v` of key `k` in session 0 is a writer-first continuation if and only if
an arrival has the last write `v` of `k`. -/
theorem writerFirst_concat_read_iff {l : List (Arrival κ ν)} (hl : writerFirst l) (k : κ) (v : ν) :
    writerFirst (l ++ [⟨0, ⟨[.read k v]⟩⟩]) ↔ ∃ b ∈ l, b.txn.lastWrite k = some v := by
  rw [writerFirst_concat_iff, ← writer?_ofTrace_isSome_iff]
  constructor
  · rintro ⟨-, -, -, hr⟩
    exact hr (k, v) (by simp [Txn.extReads, Txn.extReadsAux])
  · intro hr
    refine ⟨hl, differentiated_concat_of_not_writes hl.1 fun k' hk' => ?_, rfl, fun kv hkv => ?_⟩
    · simp [Txn.Writes, Txn.writeKeys, Op.writeKey?] at hk'
    · have : kv = (k, v) := by simpa [Txn.extReads, Txn.extReadsAux] using hkv
      rw [this]
      exact hr

/-- Two writer-first inputs with the same writer-first continuations have the same last
writes. -/
theorem SameFutures.exists_lastWrite_iff (h : SameFutures Admissible.writerFirst l₁ l₂)
    (h₁ : writerFirst l₁) (h₂ : writerFirst l₂) (k : κ) (v : ν) :
    (∃ b ∈ l₁, b.txn.lastWrite k = some v) ↔ ∃ b ∈ l₂, b.txn.lastWrite k = some v := by
  rw [← writerFirst_concat_read_iff h₁, ← writerFirst_concat_read_iff h₂]
  exact h _

/-- Two writer-first inputs with the same last writes have the same writer-first
continuations. -/
theorem sameFutures_writerFirst_of_lastWrite (h₁ : writerFirst l₁) (h₂ : writerFirst l₂)
    (hv : ∀ k v, (∃ b ∈ l₁, b.txn.lastWrite k = some v) ↔ ∃ b ∈ l₂, b.txn.lastWrite k = some v) :
    SameFutures Admissible.writerFirst l₁ l₂ := by
  have key : ∀ {l l' : List (Arrival κ ν)}, writerFirst l' →
      (∀ k v, (∃ b ∈ l, b.txn.lastWrite k = some v) ↔ ∃ b ∈ l', b.txn.lastWrite k = some v) →
      ∀ w, writerFirst (l ++ w) → writerFirst (l' ++ w) := by
    intro l l' hl' hv w
    induction w using List.reverseRecOn with
    | nil => intro _; simpa using hl'
    | append_singleton w a ih =>
      rw [← List.append_assoc, ← List.append_assoc, writerFirst_concat_iff, writerFirst_concat_iff,
        differentiated_ofTrace_concat_iff, differentiated_ofTrace_concat_iff]
      rintro ⟨hw, ⟨-, hd⟩, hc, hr⟩
      have hw' := ih hw
      refine ⟨hw', ⟨hw'.1, fun b hb k v hbv hav => ?_⟩, hc, fun kv hkv => ?_⟩
      · rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨c, hc', hcv⟩ := (hv k v).mpr ⟨b, hb, hbv⟩
          exact hd c (List.mem_append_left _ hc') k v hcv hav
        · exact hd b (List.mem_append_right _ hb) k v hbv hav
      · obtain ⟨b, hb, hbv⟩ := writer?_ofTrace_isSome_iff.mp (hr kv hkv)
        refine writer?_ofTrace_isSome_iff.mpr ?_
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨c, hc', hcv⟩ := (hv kv.1 kv.2).mp ⟨b, hb, hbv⟩
          exact ⟨c, List.mem_append_left _ hc', hcv⟩
        · exact ⟨b, List.mem_append_right _ hb, hbv⟩
  exact fun w => ⟨key h₂ hv w, key h₁ (fun k v => (hv k v).symm) w⟩

/-- Two writer-first inputs have the same writer-first continuations if and only if their sets
of pairs `(k, v)` from the last writes of all transactions agree. -/
theorem sameFutures_writerFirst_iff (h₁ : writerFirst l₁) (h₂ : writerFirst l₂) :
    SameFutures Admissible.writerFirst l₁ l₂ ↔
      ∀ k v, (∃ b ∈ l₁, b.txn.lastWrite k = some v) ↔ ∃ b ∈ l₂, b.txn.lastWrite k = some v :=
  ⟨fun h k v => h.exists_lastWrite_iff h₁ h₂ k v, sameFutures_writerFirst_of_lastWrite h₁ h₂⟩

/--
Let two writer-first inputs have the same last writes. If they are distinguishable with inputs
without a late writer, they are distinguishable with writer-first inputs. The new continuation is
the old continuation without the external reads that have no writer.
-/
theorem Distinguishable.writerFirst_of_noLateWriter (h₁ : writerFirst l₁) (h₂ : writerFirst l₂)
    (hv : ∀ k v, (∃ b ∈ l₁, b.txn.lastWrite k = some v) ↔ ∃ b ∈ l₂, b.txn.lastWrite k = some v)
    (hd : Distinguishable I Admissible.noLateWriter l₁ l₂) :
    Distinguishable I Admissible.writerFirst l₁ l₂ := by
  obtain ⟨w, hw₁, hw₂, hne⟩ := hd
  let keep : κ → ν → Bool := fun k v => ((ofTrace (l₁ ++ w)).writer? k v).isSome
  have hkeep : ∀ k v, keep k v = ((ofTrace (l₂ ++ w)).writer? k v).isSome := by
    intro k v
    rw [Bool.eq_iff_iff]
    simp only [keep, writer?_ofTrace_isSome_iff, List.mem_append, or_and_right, exists_or, hv k v]
  have hself : ∀ {l : List (Arrival κ ν)}, writerFirst l →
      (∀ k v, ((ofTrace (l ++ w)).writer? k v).isSome → keep k v = true) →
      eraseReads keep (l ++ w) = l ++ eraseReads keep w := by
    intro l hl hk
    rw [eraseReads_append, eraseReads_eq_self]
    intro a ha kv hkv
    obtain ⟨b, hb, hbv⟩ := readsResolved_ofTrace_iff.mp hl.readsResolved a ha kv hkv
    exact hk _ _ (writer?_ofTrace_isSome_iff.mpr ⟨b, List.mem_append_left _ hb, hbv⟩)
  have hk₁ : ∀ k v, ((ofTrace (l₁ ++ w)).writer? k v).isSome → keep k v = true := fun _ _ h => h
  have hk₂ : ∀ k v, ((ofTrace (l₂ ++ w)).writer? k v).isSome → keep k v = true :=
    fun k v h => (hkeep k v).trans h
  have e₁ := hself h₁ hk₁
  have e₂ := hself h₂ hk₂
  refine ⟨eraseReads keep w, ?_, ?_, ?_⟩
  · rw [← e₁]
    exact hw₁.writerFirst_eraseReads fun _ _ h => h
  · rw [← e₂]
    exact hw₂.writerFirst_eraseReads fun k v h => (hkeep k v).symm.trans h
  · rw [← e₁, ← e₂, sat_ofTrace_eraseReads hk₁, sat_ofTrace_eraseReads hk₂]
    exact hne

/--
A checker that is exact on a class `P` of inputs, with the inputs without a late writer as the
admissible inputs, has the property `ExactRel` on each class `Q` of writer-first inputs in `P`,
with the writer-first inputs as the admissible inputs.
-/
theorem Exact.exactRel_writerFirst_of_subset {P Q : List (Arrival κ ν) → Prop}
    (h : C.Exact I Admissible.noLateWriter P) (hQ : ∀ l, Q l → P l ∧ writerFirst l) :
    C.ExactRel I Admissible.writerFirst Q := by
  intro l₁ l₂ hl₁ hl₂ hs hne
  exact (h l₁ l₂ (hQ l₁ hl₁).1 (hQ l₂ hl₂).1 hne).writerFirst_of_noLateWriter (hQ l₁ hl₁).2
    (hQ l₂ hl₂).2 (hs.exists_lastWrite_iff (hQ l₁ hl₁).2 (hQ l₂ hl₂).2)

/--
**The bridge to writer-first inputs.** Assume exactness on all of `Admissible.noLateWriter`.
This permits comparison with checkers correct on that full set. For checkers correct only on
`Admissible.writerFirst`, compare writer-first inputs with the same writer-first continuations.
On each such pair, different states imply that a common writer-first continuation separates
the inputs. The theorem `sameFutures_writerFirst_iff` characterizes these pairs by last writes.
-/
theorem Exact.exactRel_writerFirst
    (h : C.Exact I Admissible.noLateWriter Admissible.noLateWriter) :
    C.ExactRel I Admissible.writerFirst Admissible.writerFirst :=
  h.exactRel_writerFirst_of_subset fun _ hl => ⟨hl.noLateWriter, hl⟩

/-! ### Prefix-resolved inputs -/

/--
Let each admissible input be prefix-resolved. Two writer-first inputs that are distinguishable
are distinguishable with writer-first inputs. The reason is that a prefix-resolved input that
satisfies a level is writer-first.
-/
theorem Distinguishable.writerFirst_of_prefixResolved {A : List (Arrival κ ν) → Prop}
    (hA : ∀ l, A l → Admissible.prefixResolved l) (h₁ : writerFirst l₁) (h₂ : writerFirst l₂)
    (hd : Distinguishable I A l₁ l₂) : Distinguishable I Admissible.writerFirst l₁ l₂ := by
  obtain ⟨w, hw₁, hw₂, hne⟩ := hd
  have key : ∀ {l l' : List (Arrival κ ν)}, writerFirst l' → A (l' ++ w) →
      writerFirst (l ++ w) → writerFirst (l' ++ w) := by
    intro l l' hl' hA' hlw
    refine writerFirst_iff_prefixResolved_and.mpr ⟨hA _ hA', fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact (writerFirst_iff_prefixResolved_and.mp hl').2 a ha
    · exact (writerFirst_iff_prefixResolved_and.mp hlw).2 a (List.mem_append_right _ ha)
  by_cases hs : ofTrace (l₁ ++ w) ⊨ I
  · have hw := (hA _ hw₁).writerFirst_of_sat hs
    exact ⟨w, hw, key h₂ hw₂ hw, hne⟩
  · have hs₂ : ofTrace (l₂ ++ w) ⊨ I :=
      by_contra fun h => hne ⟨fun h' => absurd h' hs, fun h' => absurd h' h⟩
    have hw := (hA _ hw₂).writerFirst_of_sat hs₂
    exact ⟨w, key h₁ hw₁ hw, hw, hne⟩

/--
Let each admissible input be prefix-resolved. A checker that is exact on a class `P` is exact on
the writer-first inputs of `P`, with the writer-first inputs as the admissible inputs.
-/
theorem Exact.writerFirst_of_prefixResolved {A P : List (Arrival κ ν) → Prop}
    (hA : ∀ l, A l → Admissible.prefixResolved l) (h : C.Exact I A P) :
    C.Exact I Admissible.writerFirst fun l => P l ∧ writerFirst l :=
  fun l₁ l₂ h₁ h₂ hne => (h l₁ l₂ h₁.1 h₂.1 hne).writerFirst_of_prefixResolved hA h₁.2 h₂.2

end OnlineChecker

end IsolationMonitoring
