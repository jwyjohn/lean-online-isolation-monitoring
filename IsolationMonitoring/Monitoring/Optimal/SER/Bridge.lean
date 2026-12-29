module

public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.NoBlindOverwrite

/-!
# The bridge for inputs without blind overwrites

A read with an earlier writer keeps that writer when we remove reads without writers.
Thus `Admissible.resolvedUpdate.noBlindOverwrite_eraseReads` preserves the update promise.
`OnlineChecker.Exact.exactRel_noBlindOverwrite` transfers the comparison with checkers
correct on the larger set `resolvedUpdate` to writer-first inputs with the same futures.
-/

@[expose] public section

namespace IsolationMonitoring

open History Admissible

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

theorem noBlindOverwrite_concat_read_iff (hl : noBlindOverwrite l) (k : κ) (v : ν) :
    noBlindOverwrite (l ++ [⟨0, ⟨[.read k v]⟩⟩]) ↔ ∃ b ∈ l, b.txn.lastWrite k = some v := by
  rw [noBlindOverwrite_concat_iff, writerFirst_concat_read_iff hl.1]
  simp [hl, Txn.writeKeys, Op.writeKey?]

/-- Two inputs in `noBlindOverwrite` with the same futures have the same versions.
Each common continuation in `resolvedUpdate` then loses the same reads on both sides. -/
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

/-- G3 compares with checkers correct on the larger set `resolvedUpdate`.
On `noBlindOverwrite`, it gives G3 for inputs with the same admissible continuations. -/
theorem Exact.exactRel_noBlindOverwrite (h : C.Exact I resolvedUpdate resolvedUpdate) :
    C.ExactRel I noBlindOverwrite noBlindOverwrite :=
  fun l₁ l₂ h₁ h₂ hs hne =>
    (h l₁ l₂ h₁.resolvedUpdate h₂.resolvedUpdate hne).noBlindOverwrite_of_resolvedUpdate h₁ h₂ hs

end OnlineChecker

end IsolationMonitoring
