module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldChecker

/-!
# Composition of the two CC restrictions

For an online checker, equal states stay equal after a common arrival.
At depth two, each order of composition of `project` and `shield` violates this
condition. Each example uses one read after two admissible prefixes.
`not_shield_after_project` and `not_project_after_shield` exclude any checker
with exactly the state equalities of the corresponding composition.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker ManyKeys Staleness

/-- Apply `f` to the state after a successful run. Keep the violation state. -/
def restrictedRun (d : ℕ) (f : State → State) (l : List (Arrival ℕ ℕ)) : Option State :=
  ((windowChecker d).run l : Option State).map f

/-- On `Admissible.stale d`, two runs of `C` give the same state exactly when
the original window runs give equal states after application of `f`. -/
def SamePartition (C : OnlineChecker ℕ ℕ) (d : ℕ) (f : State → State) : Prop :=
  ∀ l r, Admissible.stale d l → Admissible.stale d r →
    (C.run l = C.run r ↔ restrictedRun d f l = restrictedRun d f r)

private theorem split_after_arrival {d : ℕ} {f : State → State}
    {l r : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ}
    (hl : Admissible.stale d (l ++ [a])) (hr : Admissible.stale d (r ++ [a]))
    (he : restrictedRun d f l = restrictedRun d f r)
    (hn : restrictedRun d f (l ++ [a]) ≠ restrictedRun d f (r ++ [a]))
    (C : OnlineChecker ℕ ℕ) : ¬ SamePartition C d f := by
  intro h
  have eq := (h l r (hl.of_prefix (List.prefix_append _ _))
    (hr.of_prefix (List.prefix_append _ _))).mpr he
  apply hn
  apply (h _ _ hl hr).mp
  rw [run_concat, run_concat, eq]

/-- At depth two, no online checker has the state equalities of the original
window run followed by `project` and then `shield` on `Admissible.stale 2`.
A read of key 1 in session 2 makes the composed states of `Cover.pair` differ. -/
theorem not_shield_after_project (C : OnlineChecker ℕ ℕ) :
    ¬ SamePartition C 2 (shield 2 ∘ project 2) := by
  refine split_after_arrival (l := Cover.first) (r := Cover.second)
    (a := Probes.read 2 (1, 2)) ?_ ?_ ?_ ?_ C
  · exact stale_append_read_iff.mpr ⟨Cover.pair.1, by decide +kernel⟩
  · exact stale_append_read_iff.mpr ⟨Cover.pair.2.1, by decide +kernel⟩
  · refine eq_of_tables (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ <;> decide +kernel
  · decide +kernel

namespace Shield

/-- Sessions 0 and 2 write key 1. Sessions 2 and 4 write key 2.
Sessions 0 and 4 write key 0. Session 1 reads the first two versions of key 0
before the last two writes remove them from the window at depth two. -/
def links : List (Arrival ℕ ℕ) :=
  [writeAt 0 (1, 0), writeAt 0 (0, 4), Probes.read 3 (0, 4), Probes.read 1 (0, 4),
    writeAt 2 (1, 1), writeAt 2 (2, 2), writeAt 4 (2, 0), writeAt 4 (0, 3),
    Probes.read 1 (0, 3), Probes.read 0 (2, 0), writeAt 0 (0, 0), writeAt 0 (0, 1)]

/-- Session 1 also reads the older live version of key 0 at depth two. -/
def linksRead := links ++ [Probes.read 1 (0, 0)]

private theorem links_stale : Admissible.stale 2 links := by
  refine ⟨by decide +kernel, ?_⟩
  unfold Fresh
  rw [List.forall_prefix_concat_iff]
  decide +kernel

end Shield

/-- At depth two, no online checker has the state equalities of the original
window run followed by `shield` and then `project` on `Admissible.stale 2`.
A read of key 2 in session 2 makes the composed states differ after `Shield.links`
and `Shield.linksRead`. -/
theorem not_project_after_shield (C : OnlineChecker ℕ ℕ) :
    ¬ SamePartition C 2 (project 2 ∘ shield 2) := by
  refine split_after_arrival (l := Shield.links) (r := Shield.linksRead)
    (a := Probes.read 2 (2, 0)) ?_ ?_ ?_ ?_ C
  · exact stale_append_read_iff.mpr ⟨Shield.links_stale, by decide +kernel⟩
  · exact stale_append_read_iff.mpr ⟨stale_append_read_iff.mpr
      ⟨Shield.links_stale, by decide +kernel⟩, by decide +kernel⟩
  · refine eq_of_tables (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ <;> decide +kernel
  · decide +kernel

end IsolationMonitoring.Optimal.CC.Window
