module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.EraseReads
public import IsolationMonitoring.Monitoring.Optimal.NoBlindOverwrite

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
* `Admissible.resolvedUpdate.noBlindOverwrite_eraseReads`: each update keeps a read with an
  earlier writer when we remove reads without writers from an input in `resolvedUpdate`.
* `OnlineChecker.Exact.exactRel_noBlindOverwrite`: at each level, `Exact` on `resolvedUpdate`
  implies `ExactRel` on `noBlindOverwrite`.
* For `updateStale d`, `Admissible.updateStale.written_iff` recovers the set of versions from
  equal admissible continuations at positive depth. The theorems
  `OnlineChecker.SameFutures.updateStale_zero_iff` and
  `OnlineChecker.SameFutures.updateStale_one_iff` characterize
  equality of admissible continuations at depths zero and one.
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

omit [DecidableEq κ] [DecidableEq ν] in
/-- Suppose two inputs have the same continuations for `A` and both satisfy `P`.
Let `R` relate these inputs. If each common next arrival preserves `R` and agreement
on `P`, then the two inputs have the same continuations for the conjunction. -/
theorem SameFutures.and_of_step {A P : List (Arrival κ ν) → Prop}
    (h : SameFutures A l₁ l₂) (h₁ : P l₁) (h₂ : P l₂)
    (R : List (Arrival κ ν) → List (Arrival κ ν) → Prop) (hr : R l₁ l₂)
    (step : ∀ p q a, R p q → (P p ↔ P q) →
      R (p ++ [a]) (q ++ [a]) ∧ (P (p ++ [a]) ↔ P (q ++ [a]))) :
    SameFutures (fun l => A l ∧ P l) l₁ l₂ := by
  intro w
  refine and_congr (h w) ?_
  suffices R (l₁ ++ w) (l₂ ++ w) ∧ (P (l₁ ++ w) ↔ P (l₂ ++ w)) from this.2
  induction w using List.reverseRecOn with
  | nil => simpa using And.intro hr (iff_of_true h₁ h₂)
  | append_singleton w a ih =>
    rw [← List.append_assoc, ← List.append_assoc]
    exact step _ _ a ih.1 ih.2

omit [DecidableEq κ] [DecidableEq ν] in
/-- For each state reached on `P`, choose an input in `P` that gives this state.
The function can return any input for the other states. -/
theorem exists_run_repr (D : OnlineChecker κ ν) (P : List (Arrival κ ν) → Prop) :
    ∃ rep : D.State → List (Arrival κ ν), ∀ l, P l →
      P (rep (D.run l)) ∧ D.run (rep (D.run l)) = D.run l := by
  classical
  refine ⟨fun s => if h : ∃ l, P l ∧ D.run l = s then h.choose else [], ?_⟩
  intro l hl
  dsimp only
  split
  next h => exact h.choose_spec
  next h => exact (h ⟨l, hl, rfl⟩).elim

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

/-! ### Inputs without blind overwrites -/

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l l₁ l₂ : List (Arrival κ ν)}

/-- Remove the reads without a writer from an input in `resolvedUpdate`.
Each update retains a read of the key with an earlier writer. -/
theorem Admissible.resolvedUpdate.noBlindOverwrite_eraseReads (h : resolvedUpdate l)
    {keep : κ → ν → Bool} (hk : ∀ k v, keep k v = ((ofTrace l).writer? k v).isSome) :
    Admissible.noBlindOverwrite (eraseReads keep l) := by
  have hw := h.1.writerFirst_eraseReads (keep := keep) fun k v hv => (hk k v).symm.trans hv
  have key : ∀ p, p <+: l → Admissible.noBlindOverwrite (eraseReads keep p) := by
    intro p
    induction p using List.reverseRecOn with
    | nil => exact fun _ => noBlindOverwrite_nil
    | append_singleton p a ih =>
      intro hp
      have hp' := (List.prefix_append p [a]).trans hp
      have hm : eraseReads keep (p ++ [a]) <+: eraseReads keep l := List.IsPrefix.map _ hp
      have hw' := hw.of_prefix hm
      rw [eraseReads_append] at hw' ⊢
      change Admissible.noBlindOverwrite (eraseReads keep p ++ [⟨a.sid, a.txn.eraseReads keep⟩])
      refine noBlindOverwrite_concat_iff.mpr ⟨ih hp', hw', fun k hm => ?_⟩
      rw [Txn.writeKeys_eraseReads] at hm
      rcases h.2 p a hp k hm with ⟨v, hr, hv⟩ | hn
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hv
        refine .inl (List.mem_map.mpr ⟨(k, v), ?_, rfl⟩)
        rw [Txn.extReads_eraseReads]
        exact List.mem_filter.mpr ⟨hr, (hk k v).trans
          (Option.isSome_iff_exists.mpr ⟨t, writer?_of_le (ofTrace_le_of_prefix hp') h.1.1 ht⟩)⟩
      · refine .inr fun b hb => ?_
        obtain ⟨b', hb', rfl⟩ := mem_eraseReads.mp hb
        simpa only [Txn.Writes, Txn.writeKeys_eraseReads] using hn b' hb'
  exact key l (List.prefix_refl _)

namespace OnlineChecker

variable {I : Level} {C : OnlineChecker κ ν}

/-- A read in session zero preserves `noBlindOverwrite` exactly when it has a writer. -/
theorem noBlindOverwrite_concat_read_iff (hl : noBlindOverwrite l) (k : κ) (v : ν) :
    noBlindOverwrite (l ++ [⟨0, ⟨[.read k v]⟩⟩]) ↔ ∃ b ∈ l, b.txn.lastWrite k = some v := by
  rw [noBlindOverwrite_concat_iff, writerFirst_concat_read_iff hl.1]
  simp [hl, Txn.writeKeys, Op.writeKey?]

/-- Let two inputs in `noBlindOverwrite` have the same admissible continuations.
If `resolvedUpdate` permits a continuation that distinguishes them, so does
`noBlindOverwrite`. -/
theorem Distinguishable.noBlindOverwrite_of_resolvedUpdate
    (h₁ : noBlindOverwrite l₁) (h₂ : noBlindOverwrite l₂)
    (hs : SameFutures noBlindOverwrite l₁ l₂) (hd : Distinguishable I resolvedUpdate l₁ l₂) :
    Distinguishable I noBlindOverwrite l₁ l₂ := by
  have hv (k : κ) (v : ν) :
      (∃ b ∈ l₁, b.txn.lastWrite k = some v) ↔ ∃ b ∈ l₂, b.txn.lastWrite k = some v := by
    rw [← noBlindOverwrite_concat_read_iff h₁, ← noBlindOverwrite_concat_read_iff h₂]
    exact hs _
  obtain ⟨w, hw₁, hw₂, hne⟩ := hd
  let keep : κ → ν → Bool := fun k v => ((ofTrace (l₁ ++ w)).writer? k v).isSome
  have hk₁ (k : κ) (v : ν) : keep k v = ((ofTrace (l₁ ++ w)).writer? k v).isSome := rfl
  have hk₂ (k : κ) (v : ν) : keep k v = ((ofTrace (l₂ ++ w)).writer? k v).isSome := by
    rw [Bool.eq_iff_iff]
    simp only [keep, writer?_ofTrace_isSome_iff, List.mem_append, or_and_right, exists_or, hv k v]
  have key : ∀ {p : List (Arrival κ ν)}, noBlindOverwrite p →
      (∀ k v, keep k v = ((ofTrace (p ++ w)).writer? k v).isSome) →
      eraseReads keep (p ++ w) = p ++ eraseReads keep w := by
    intro p hp hk
    rw [eraseReads_append, eraseReads_eq_self]
    intro a ha x hx
    obtain ⟨b, hb, hv⟩ := readsResolved_ofTrace_iff.mp hp.1.readsResolved a ha x hx
    exact (hk _ _).trans (writer?_ofTrace_isSome_iff.mpr ⟨b, List.mem_append_left _ hb, hv⟩)
  refine ⟨eraseReads keep w, ?_, ?_, ?_⟩
  · rw [← key h₁ hk₁]
    exact hw₁.noBlindOverwrite_eraseReads hk₁
  · rw [← key h₂ hk₂]
    exact hw₂.noBlindOverwrite_eraseReads hk₂
  rw [← key h₁ hk₁, ← key h₂ hk₂, sat_ofTrace_eraseReads (fun k v h => (hk₁ k v).trans h),
    sat_ofTrace_eraseReads (fun k v h => (hk₂ k v).trans h)]
  exact hne

/-- At each level, `Exact` on `resolvedUpdate` implies `ExactRel` on `noBlindOverwrite`. -/
theorem Exact.exactRel_noBlindOverwrite (h : C.Exact I resolvedUpdate resolvedUpdate) :
    C.ExactRel I noBlindOverwrite noBlindOverwrite :=
  fun l₁ l₂ h₁ h₂ hs hne =>
    (h l₁ l₂ h₁.resolvedUpdate h₂.resolvedUpdate hne).noBlindOverwrite_of_resolvedUpdate h₁ h₂ hs

end OnlineChecker

end IsolationMonitoring

namespace IsolationMonitoring

open History Staleness Admissible OnlineChecker

namespace OnlineChecker

namespace Probe

variable {κ ν : Type} {d s : ℕ} {k : κ} {v z : ν} {l r : List (Arrival κ ν)}

/-- One external read in session `s`. -/
def readProbe (s : ℕ) (k : κ) (v : ν) : Arrival κ ν := ⟨s, ⟨[.read k v]⟩⟩

/-- Read a version of key `k` and write a new value in the same transaction. -/
def updateProbe (s : ℕ) (k : κ) (v z : ν) : Arrival κ ν :=
  ⟨s, ⟨[.read k v, .write k z]⟩⟩

variable [DecidableEq κ]

/-- The update probe writes `z` last on key `k`. -/
theorem lastWrite_updateProbe : (updateProbe s k v z).txn.lastWrite k = some z := by
  simp [updateProbe, Txn.lastWrite, Txn.bufAux]

end Probe

end OnlineChecker

namespace Admissible

open OnlineChecker.Probe

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {d s : ℕ} {k : κ} {v z : ν} {l r : List (Arrival κ ν)}

/-- A read preserves admissibility exactly when its value is in the window. -/
theorem updateStale.read_iff (hl : updateStale d l) :
    updateStale d (l ++ [OnlineChecker.Probe.readProbe s k v]) ↔
      v ∈ (versions l k).take d := by
  constructor
  · intro h
    exact (fresh_concat.mp h.2).2 (k, v) List.mem_cons_self
  · intro hv
    have h := (stale_append_read_iff (s := s)).mpr ⟨⟨hl.1.writerFirst, hl.2⟩, hv⟩
    exact ⟨noBlindOverwrite_concat_iff.mpr ⟨hl.1, h.1, fun _ he => nomatch he⟩, h.2⟩

/-- After an input in `updateStale d`, an update can read a value in the window
and write an unused value on the same key. -/
theorem updateStale.update_probe (hl : updateStale d l) (hv : v ∈ (versions l k).take d)
    (hz : z ∉ versions l k) (s : ℕ) :
    updateStale d (l ++ [OnlineChecker.Probe.updateProbe s k v z]) := by
  have hf : Fresh d (l ++ [OnlineChecker.Probe.updateProbe s k v z]) := by
    refine fresh_concat.mpr ⟨hl.2, fun p hp => ?_⟩
    obtain rfl : p = (k, v) := List.mem_singleton.mp hp
    exact hv
  refine ⟨noBlindOverwrite_concat_iff.mpr ⟨hl.1, hf.writerFirst ?_ ?_, ?_⟩, hf⟩
  · refine differentiated_ofTrace_concat_iff.mpr ⟨hl.1.writerFirst.1, ?_⟩
    intro b hb u w hw he
    obtain rfl : u = k := List.mem_singleton.mp (Txn.writes_of_lastWrite he)
    rw [OnlineChecker.Probe.lastWrite_updateProbe] at he
    obtain rfl := Option.some.inj he
    exact hz (mem_versions.mpr ⟨b, hb, hw⟩)
  · exact intConsistent_ofTrace_concat_iff.mpr ⟨hl.1.writerFirst.2.1, rfl⟩
  · intro u hu
    obtain rfl : u = k := List.mem_singleton.mp hu
    exact Or.inl List.mem_cons_self

/-- For inputs in `updateStale d` with equal admissible continuations, each value
in the first window for a key is also in the second window for that key. -/
theorem updateStale.mem_window (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (hv : v ∈ (versions l k).take d) :
    v ∈ (versions r k).take d :=
  (updateStale.read_iff hr).mp
    ((hs [OnlineChecker.Probe.readProbe 0 k v]).mp ((updateStale.read_iff hl).mpr hv))

private theorem written_imp (hd : 0 < d) (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (hz : z ∈ versions l k) : z ∈ versions r k := by
  have hpos : 0 < ((versions l k).take d).length := by
    rw [List.length_take]
    exact lt_min hd (List.length_pos_of_mem hz)
  have hv := updateStale.mem_window hl hr hs (List.mem_of_getElem? (List.getElem?_eq_getElem hpos))
  by_contra hn
  have ha := (hs _).mpr (updateStale.update_probe hr hv hn 0)
  obtain ⟨a, ha', he⟩ := mem_versions.mp hz
  exact (differentiated_ofTrace_concat_iff.mp ha.1.writerFirst.1).2 a ha' k z he
    OnlineChecker.Probe.lastWrite_updateProbe

/-- For positive `d`, admissible inputs with the same admissible continuations agree on the
existence of a writer of each key and value. This includes versions outside the window. -/
theorem updateStale.written_iff (hd : 0 < d) (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (k : κ) (v : ν) :
    v ∈ versions l k ↔ v ∈ versions r k :=
  ⟨written_imp hd hl hr hs, written_imp hd hr hl hs.symm⟩

end Admissible

namespace OnlineChecker

variable {κ ν : Type} [DecidableEq κ] {l r : List (Arrival κ ν)} [DecidableEq ν]

open Probe

private theorem append_zero (hl : Admissible.updateStale 0 l) (w : List (Arrival κ ν)) :
    Admissible.updateStale 0 (l ++ w) ↔ Admissible.updateStale 0 w ∧
      ∀ b ∈ w, ∀ k ∈ b.txn.writeKeys, (versions l k).head? = none := by
  obtain ⟨hx, hy⟩ := Admissible.updateStale_zero_iff.mp hl
  rw [Admissible.updateStale_zero_iff, Admissible.updateStale_zero_iff,
    List.forall_mem_append, List.pairwise_append]
  constructor
  · rintro ⟨⟨_, ha⟩, _, hb, hw⟩
    exact ⟨⟨ha, hb⟩, fun b h k hk => no_writer_iff.mpr fun a e ht => hw a e b h k ht hk⟩
  · rintro ⟨⟨ha, hb⟩, hw⟩
    exact ⟨⟨hx, ha⟩, hy, hb, fun a e b h k ht hk => no_writer_iff.mp (hw b h k hk) a e ht⟩

private theorem write_zero (hl : Admissible.updateStale 0 l) (k : κ) (v : ν) :
    Admissible.updateStale 0 (l ++ [⟨0, ⟨[.write k v]⟩⟩]) ↔
      (versions l k).head? = none := by
  have hw : Admissible.updateStale 0 [⟨0, ⟨[.write k v]⟩⟩] :=
    Admissible.updateStale_zero_iff.mpr ⟨List.forall_mem_singleton.mpr ⟨rfl, rfl⟩,
      List.pairwise_singleton _ _⟩
  rw [append_zero hl, and_iff_right hw, List.forall_mem_singleton]
  exact List.forall_mem_singleton

/-- Two inputs in `updateStale 0` admit the same continuations exactly when
the same keys have writers. -/
theorem SameFutures.updateStale_zero_iff
    (hl : Admissible.updateStale 0 l) (hr : Admissible.updateStale 0 r) :
    SameFutures (updateStale 0) l r ↔ ∀ k, versions l k = [] ↔ versions r k = [] := by
  constructor
  · intro h k
    have test (v : ν) : versions l k = [] ↔ versions r k = [] := by
      rw [← List.head?_eq_none_iff, ← List.head?_eq_none_iff,
        ← write_zero hl k v, ← write_zero hr k v]
      exact h _
    cases h₁ : versions l k with
    | cons v vs => simpa only [h₁] using test v
    | nil =>
      cases h₂ : versions r k with
      | cons v vs => simpa only [h₁, h₂] using test v
      | nil => exact Iff.rfl
  · intro h w
    rw [append_zero hl, append_zero hr]
    simp only [List.head?_eq_none_iff, h]

private theorem step_one (a : Arrival κ ν) :
    Admissible.updateStale 1 (l ++ [a]) ↔
      Admissible.updateStale 1 l ∧ writerFirst (l ++ [a]) ∧
      (∀ k ∈ a.txn.writeKeys, k ∈ a.txn.extReads.map Prod.fst ∨
        (versions l k).head? = none) ∧
      ∀ kv ∈ a.txn.extReads, (versions l kv.1).head? = some kv.2 := by
  simp only [Admissible.updateStale, noBlindOverwrite_concat_iff, fresh_concat, List.take_one,
    Option.mem_toList, no_writer_iff]
  exact ⟨fun ⟨⟨a,b,c⟩,d,e⟩ => ⟨⟨a,d⟩,b,c,e⟩, fun ⟨⟨a,d⟩,b,c,e⟩ => ⟨⟨a,b,c⟩,d,e⟩⟩

/-- Two inputs in `updateStale 1` admit the same continuations exactly when
each key has the same latest value, if any, and the same set of versions. -/
theorem SameFutures.updateStale_one_iff
    (hl : Admissible.updateStale 1 l) (hr : Admissible.updateStale 1 r) :
    SameFutures (updateStale 1) l r ↔ ∀ k,
      (versions l k).head? = (versions r k).head? ∧
        ∀ v, v ∈ versions l k ↔ v ∈ versions r k := by
  constructor
  · intro h k
    refine ⟨Option.ext fun v => ?_,
      Admissible.updateStale.written_iff Nat.zero_lt_one hl hr h k⟩
    have ht := h [Probe.readProbe 0 k v]
    rwa [Admissible.updateStale.read_iff hl, Admissible.updateStale.read_iff hr, List.take_one,
      List.take_one,
      Option.mem_toList, Option.mem_toList] at ht
  · intro h w
    have hf : SameFutures writerFirst l r := by
      apply sameFutures_writerFirst_of_lastWrite hl.1.1 hr.1.1
      intro k v
      rw [← mem_versions, ← mem_versions]
      exact (h k).2 v
    suffices (updateStale 1 (l ++ w) ↔ updateStale 1 (r ++ w)) ∧
        ∀ k, (versions (l ++ w) k).head? = (versions (r ++ w) k).head? from this.1
    induction w using List.reverseRecOn with
    | nil => simpa only [List.append_nil] using And.intro (iff_of_true hl hr) (fun k => (h k).1)
    | append_singleton w a ih =>
      rw [← List.append_assoc, ← List.append_assoc, step_one, step_one, ih.1]
      have hw := hf (w ++ [a])
      rw [← List.append_assoc, ← List.append_assoc] at hw
      simp only [hw, ih.2, versions_concat, List.head?_append, iff_self, implies_true, and_self]

end OnlineChecker

namespace SI.Front

/-- Alias of `IsolationMonitoring.OnlineChecker.Probe.readProbe`. -/
alias readProbe := IsolationMonitoring.OnlineChecker.Probe.readProbe

/-- Alias of `IsolationMonitoring.OnlineChecker.Probe.updateProbe`. -/
alias updateProbe := IsolationMonitoring.OnlineChecker.Probe.updateProbe

/-- Alias of `IsolationMonitoring.OnlineChecker.Probe.lastWrite_updateProbe`. -/
alias lastWrite_updateProbe := IsolationMonitoring.OnlineChecker.Probe.lastWrite_updateProbe

/-- Alias of `IsolationMonitoring.Admissible.updateStale.read_iff`. -/
alias admissible_read := IsolationMonitoring.Admissible.updateStale.read_iff

/-- Alias of `IsolationMonitoring.Admissible.updateStale.update_probe`. -/
alias admissible_update := IsolationMonitoring.Admissible.updateStale.update_probe

/-- Alias of `IsolationMonitoring.Admissible.updateStale.mem_window`. -/
alias mem_window := IsolationMonitoring.Admissible.updateStale.mem_window

/-- Alias of `IsolationMonitoring.Admissible.updateStale.written_iff`. -/
alias written_iff := IsolationMonitoring.Admissible.updateStale.written_iff

/-- Alias of `IsolationMonitoring.OnlineChecker.SameFutures.updateStale_zero_iff`. -/
alias sameFutures_zero_iff := IsolationMonitoring.OnlineChecker.SameFutures.updateStale_zero_iff

/-- Alias of `IsolationMonitoring.OnlineChecker.SameFutures.updateStale_one_iff`. -/
alias sameFutures_one_iff := IsolationMonitoring.OnlineChecker.SameFutures.updateStale_one_iff

end SI.Front

end IsolationMonitoring
