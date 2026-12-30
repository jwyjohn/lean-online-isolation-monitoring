module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldChecker

/-!
# Suppliers that already reach the old writer

Session 0 writes key 1 before three versions of key 0. Session 1 reads the
first version before it expires. A read of the second version changes the
restricted state. The supplier on key 1 already reaches that writer.
`projectChecker` removes the tags of the second version and gives the same
state on both inputs. Thus the difference cannot affect any common admissible
continuation.

In `together`, two older versions have the same writer. They supply each
other, but no supplier adds a path to either writer row. In `apart`, the
two versions have different writers. The projected states agree again,
and `shieldChecker` keeps the inputs distinct.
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

/-- Session 0 writes value 0 to both keys in one transaction.
It then writes value 1 to both keys in a second transaction. -/
def together : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩, ⟨0, ⟨[.write 0 1, .write 1 1]⟩⟩]

/-- Session 0 writes value 0 to key 1 and then to key 0 in separate transactions.
It then writes value 1 to both keys in one transaction. -/
def apart : List (Arrival ℕ ℕ) :=
  [writeAt 0 (1, 0), writeAt 0 (0, 0), ⟨0, ⟨[.write 0 1, .write 1 1]⟩⟩]

private theorem no_add {B : Table} {x : Version}
    (h : ∀ a ∈ B.image (fun m => m.2.1), ¬ Projection.CanAdd B a x) (a : Version) :
    ¬ Projection.CanAdd B a x := by
  intro he
  obtain ⟨_, i, hi, _⟩ := Projection.canAdd_iff.mp he
  exact h a (Finset.mem_image.mpr ⟨_, hi, rfl⟩) he

/-- The window run on `together` succeeds at depth two. The two older versions
have the same writer and supply each other. No source can add a path to either version. -/
theorem together_supplies :
    ∃ σ : State, (windowChecker 2).run together = some σ ∧
      Supplies σ.paths (0, 0) (1, 0) ∧ Supplies σ.paths (1, 0) (0, 0) ∧
      ∀ a, ¬ Projection.CanAdd σ.paths a (0, 0) ∧ ¬ Projection.CanAdd σ.paths a (1, 0) := by
  let p : Option State := (windowChecker 2).run together
  let hp : p.isSome := by decide +kernel
  refine ⟨p.get hp, (Option.some_get hp).symm, ?_, ?_, fun a => ⟨no_add ?_ a, no_add ?_ a⟩⟩ <;>
    decide +kernel

/-- At depth two, `together` and `apart` are admissible and have the same admissible
continuations. The projected states agree and the shield states differ.
No common admissible continuation separates these inputs at CC. -/
theorem together_apart :
    Admissible.stale 2 together ∧ Admissible.stale 2 apart ∧
    SameFutures (Admissible.stale 2) together apart ∧
    (projectChecker 2).run together = (projectChecker 2).run apart ∧
    (shieldChecker 2).run together ≠ (shieldChecker 2).run apart ∧
    ¬ Distinguishable .cc (Admissible.stale 2) together apart := by
  have adm : Admissible.stale 2 together ∧ Admissible.stale 2 apart := by
    constructor <;> refine ⟨by decide +kernel, ?_⟩ <;> unfold Fresh <;>
      rw [List.forall_prefix_concat_iff] <;> decide +kernel
  have he : (projectChecker 2).run together = (projectChecker 2).run apart := by
    rw [run_project adm.1, run_project adm.2]
    refine eq_of_tables (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ <;> decide +kernel
  refine ⟨adm.1, adm.2, sameFutures_of_versions adm.1 adm.2 ?_, he, ?_,
    (monitors_project 2).not_distinguishable_of_run_eq he⟩
  · intro k
    by_cases h : k = 0
    · subst k
      decide
    by_cases h' : k = 1
    · subst k
      decide
    simp [versions, together, apart, writeAt, Txn.lastWrite, Txn.bufAux, Function.update, h, h']
  · rw [run_shield adm.1, run_shield adm.2]
    let result (l : List (Arrival ℕ ℕ)) := ((windowChecker 2).run l : Option State).map (shield 2)
    let hasTag (o : Option State) := o.any fun σ =>
      decide ((Sum.inr (1, 0), (0, 0), some 1) ∈ σ.paths)
    have hn : hasTag (result together) ≠ hasTag (result apart) := by decide +kernel
    exact fun h => hn (congrArg hasTag h)

end Shield

/-- At depth two, `shieldChecker` can retain a mark that no admissible continuation
observes. It fails relative exactness on all of `Admissible.stale 2`. -/
theorem not_exactRel_shield_two :
    ¬ (shieldChecker 2).ExactRel .cc (Admissible.stale 2) (Admissible.stale 2) := by
  intro h
  obtain ⟨hl, hr, hf, he, hn⟩ := Shield.chain_pair
  exact (monitors_project 2).run_ne_of_distinguishable (h _ _ hl hr hf hn) he

end IsolationMonitoring.Optimal.CC.Window
