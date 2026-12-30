module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldChecker

/-!
# A supplier that already reaches the old writer

Session 0 writes key 1 before three versions of key 0. Session 1 reads the
first version before it expires. A read of the second version changes the
restricted state. The supplier on key 1 already reaches that writer.
`projectChecker` removes the tags of the second version and gives the same
state on both inputs. Thus the difference cannot affect any common admissible
continuation.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker ManyKeys Staleness

namespace Shield

/-- Session 0 writes key 1 and then three versions of key 0. Session 1 reads
the first version of key 0 before the next two writes. -/
def chain : List (Arrival ℕ ℕ) :=
  [writeAt 0 (1, 0), writeAt 0 (0, 2), Probes.read 1 (0, 2),
    writeAt 0 (0, 0), writeAt 0 (0, 1)]

/-- Session 1 also reads the older live version of key 0 after the last write. -/
def chainRead := chain ++ [Probes.read 1 (0, 0)]

/-- Both inputs are admissible at depth two. They admit the same continuations.
The projected checker gives one state and the checker with `shield` gives two. -/
theorem chain_pair :
    Admissible.stale 2 chain ∧ Admissible.stale 2 chainRead ∧
    SameFutures (Admissible.stale 2) chain chainRead ∧
    (projectChecker 2).run chain = (projectChecker 2).run chainRead ∧
    (shieldChecker 2).run chain ≠ (shieldChecker 2).run chainRead := by
  have hl : Admissible.stale 2 chain := by
    refine ⟨by decide +kernel, ?_⟩
    unfold Fresh
    rw [List.forall_prefix_concat_iff]
    decide +kernel
  have hr : Admissible.stale 2 chainRead := stale_append_read_iff.mpr ⟨hl, by decide⟩
  refine ⟨hl, hr, sameFutures_of_versions hl hr ?_, ?_, ?_⟩
  · intro k
    rw [chainRead, versions_concat]
    rfl
  · rw [run_project hl, run_project hr]
    refine eq_of_tables (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ <;> decide +kernel
  · rw [run_shield hl, run_shield hr]
    let result (l : List (Arrival ℕ ℕ)) : Option State := (windowChecker 2).run l
    change (result chain).map (shield 2) ≠ (result chainRead).map (shield 2)
    decide +kernel

end Shield

/-- At depth two, `shieldChecker` can retain a mark that no admissible continuation
observes. It fails relative exactness on all of `Admissible.stale 2`. -/
theorem not_exactRel_shield_two :
    ¬ (shieldChecker 2).ExactRel .cc (Admissible.stale 2) (Admissible.stale 2) := by
  intro h
  obtain ⟨hl, hr, hf, he, hn⟩ := Shield.chain_pair
  exact (monitors_project 2).run_ne_of_distinguishable (h _ _ hl hr hf hn) he

end IsolationMonitoring.Optimal.CC.Window
