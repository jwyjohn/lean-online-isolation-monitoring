module

public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactWindow
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSmall

/-!
# Admissible continuations at depths zero and one

At depth zero only the set of keys with a writer matters for admissibility.
At depth one a read tests the latest value. An update can also test whether
a value has a writer, even after that value leaves the window.

`sameFutures_zero_iff` and `sameFutures_one_iff` characterize the inputs with
equal admissible continuations. At either depth every common admissible
continuation gives equal SI verdicts, by `not_distinguishable_small`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open Admissible OnlineChecker Staleness

variable {κ ν : Type} [DecidableEq κ] {l r : List (Arrival κ ν)}

private theorem no_writer_iff {k : κ} :
    (versions l k).head? = none ↔ ∀ a ∈ l, ¬ a.txn.Writes k := by
  rw [List.head?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h a ha hw
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
    exact h v (mem_versions.mpr ⟨a, ha, hv⟩)
  · intro h v hv
    obtain ⟨a, ha, hw⟩ := mem_versions.mp hv
    exact h a ha (Txn.writes_of_lastWrite hw)

variable [DecidableEq ν]

private theorem append_zero (hl : updateStale 0 l) (w : List (Arrival κ ν)) :
    updateStale 0 (l ++ w) ↔ updateStale 0 w ∧
      ∀ b ∈ w, ∀ k ∈ b.txn.writeKeys, (versions l k).head? = none := by
  obtain ⟨hx, hy⟩ := updateStale_zero_iff.mp hl
  rw [updateStale_zero_iff, updateStale_zero_iff, List.forall_mem_append, List.pairwise_append]
  constructor
  · rintro ⟨⟨_, ha⟩, _, hb, hw⟩
    exact ⟨⟨ha, hb⟩, fun b h k hk => no_writer_iff.mpr fun a e ht => hw a e b h k ht hk⟩
  · rintro ⟨⟨ha, hb⟩, hw⟩
    exact ⟨⟨hx, ha⟩, hy, hb, fun a e b h k ht hk => no_writer_iff.mp (hw b h k hk) a e ht⟩

private theorem write_zero (hl : updateStale 0 l) (k : κ) (v : ν) :
    updateStale 0 (l ++ [⟨0, ⟨[.write k v]⟩⟩]) ↔ (versions l k).head? = none := by
  have hw : updateStale 0 [⟨0, ⟨[.write k v]⟩⟩] :=
    updateStale_zero_iff.mpr ⟨List.forall_mem_singleton.mpr ⟨rfl, rfl⟩,
      List.pairwise_singleton _ _⟩
  rw [append_zero hl, and_iff_right hw, List.forall_mem_singleton]
  exact List.forall_mem_singleton

/-- Two inputs in `updateStale 0` admit the same continuations exactly when
the same keys have writers. -/
theorem sameFutures_zero_iff (hl : updateStale 0 l) (hr : updateStale 0 r) :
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
    updateStale 1 (l ++ [a]) ↔ updateStale 1 l ∧ writerFirst (l ++ [a]) ∧
      (∀ k ∈ a.txn.writeKeys, k ∈ a.txn.extReads.map Prod.fst ∨
        (versions l k).head? = none) ∧
      ∀ kv ∈ a.txn.extReads, (versions l kv.1).head? = some kv.2 := by
  simp only [updateStale, noBlindOverwrite_concat_iff, fresh_concat, List.take_one,
    Option.mem_toList, no_writer_iff]
  exact ⟨fun ⟨⟨a,b,c⟩,d,e⟩ => ⟨⟨a,d⟩,b,c,e⟩, fun ⟨⟨a,d⟩,b,c,e⟩ => ⟨⟨a,b,c⟩,d,e⟩⟩

/-- Two inputs in `updateStale 1` admit the same continuations exactly when
each key has the same latest value, if any, and the same set of versions. -/
theorem sameFutures_one_iff (hl : updateStale 1 l) (hr : updateStale 1 r) :
    SameFutures (updateStale 1) l r ↔ ∀ k,
      (versions l k).head? = (versions r k).head? ∧
        ∀ v, v ∈ versions l k ↔ v ∈ versions r k := by
  constructor
  · intro h k
    refine ⟨Option.ext fun v => ?_, written_iff Nat.zero_lt_one hl hr h k⟩
    have ht := h [readProbe 0 k v]
    rwa [admissible_read hl, admissible_read hr, List.take_one, List.take_one,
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

end IsolationMonitoring.SI.Front
