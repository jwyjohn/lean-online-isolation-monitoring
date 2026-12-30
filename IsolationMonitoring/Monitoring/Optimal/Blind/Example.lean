module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeAll
public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFutures

/-!
# Two writers and a read of the first arrival

The input `reverseOrder` has a blind overwrite at depth two. The writer in session 1
can commit before the writer in session 0. The reference search accepts SI and SER.
The two checkers for updates reject this input at depth two.

The two inputs `expired` have the same version lists. They differ in a read of a
version that later leaves the window. One CC state suffices on this pair.
Each checker correct for SI or SER on all of `stale 2` needs two states on this pair.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open History Staleness

/-- Session 0 writes 0 to key 0. Session 1 writes 1 to key 0 and then reads 0. -/
def reverseOrder : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0]⟩⟩, ⟨1, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[.read 0 0]⟩⟩]

/-- The input belongs to `stale 2` with two sessions, one key and two values.
It has a blind overwrite. The search accepts SI and SER. Both update checkers reject. -/
theorem reverseOrder_spec :
    Admissible.stale 2 reverseOrder ∧ NamesBelow 2 1 2 reverseOrder ∧
    ¬ Admissible.noBlindOverwrite reverseOrder ∧
    Reference.search .si (ofTrace reverseOrder) = true ∧
    Reference.search .ser (ofTrace reverseOrder) = true ∧
    (SI.Front.allDepthChecker 2).verdictAfter reverseOrder = false ∧
    (SER.Window.allDepthChecker 2).verdictAfter reverseOrder = false := by
  refine ⟨?_, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  change Admissible.stale 2 ([⟨0, ⟨[.write 0 0]⟩⟩, ⟨1, ⟨[.write 0 1]⟩⟩] ++
    [⟨1, ⟨[.read 0 0]⟩⟩] : List (Arrival ℕ ℕ))
  refine stale_append_read_iff.mpr ⟨?_, by decide⟩
  apply Admissible.stale_iff.mpr
  refine ⟨by decide, by decide, OnlineChecker.fresh_of_extReads_eq_nil ?_⟩
  simp [Txn.extReads, Txn.extReadsAux]

/-- Session 0 writes 0 and then 1. Its second writer reads 0 exactly for `update = true`.
Session 1 reads 0 and then writes 2. All operations use key 0. -/
def expired (update : Bool) : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0]⟩⟩] ++ [⟨1, ⟨[.read 0 0]⟩⟩] ++
    [⟨0, ⟨if update then [.read 0 0, .write 0 1] else [.write 0 1]⟩⟩] ++
    [⟨1, ⟨[.write 0 2]⟩⟩]

/-- Session 1 reads value 1 of key 0. -/
def expiredProbe : List (Arrival ℕ ℕ) := [⟨1, ⟨[.read 0 1]⟩⟩]

/-- Both inputs use two sessions, one key and three values. Each is in `stale 2`
and satisfies SER. Version 0 has left the window. The probe in session 1 preserves
admissibility at depth two. -/
theorem expired_spec (u : Bool) :
    Admissible.stale 2 (expired u) ∧ NamesBelow 2 1 3 (expired u) ∧
    ofTrace (expired u) ⊨ .ser ∧ (versions (expired u) 0).take 2 = [2,1] ∧
    Admissible.stale 2 (expired u ++ expiredProbe) := by
  have h : Fresh 1 (expired u) := by
    unfold expired
    rw [fresh_concat, fresh_concat, fresh_concat]
    have hw : Fresh 1 ([⟨0, ⟨[.write 0 0]⟩⟩] : List (Arrival ℕ ℕ)) :=
      OnlineChecker.fresh_of_extReads_eq_nil (by simp [Txn.extReads, Txn.extReadsAux])
    cases u <;> simp [hw, versions, Txn.extReads, Txn.extReadsAux, Txn.lastWrite, Txn.bufAux,
      List.filterMap_cons]
  have ha : Admissible.stale 2 (expired u) :=
    Admissible.stale_iff.mpr ⟨by cases u <;> decide, by cases u <;> decide,
      h.mono (by decide)⟩
  have he : (versions (expired u) 0).take 2 = [2,1] := by cases u <;> decide
  exact ⟨ha, by cases u <;> decide, sat_of_fresh_one .ser ha.1.1 h, he,
    stale_append_read_iff.mpr ⟨ha, by rw [he]; simp⟩⟩

/-- The CC window checker monitors CC on all of `stale 2` and takes one state on
the two inputs. They admit the same continuations. Each checker correct on all of
`stale 2` for SI or SER takes different states on them. Session 1 can test the pair. -/
theorem expired_states :
    (CC.Window.windowChecker 2).Monitors .cc (Admissible.stale 2) ∧
    (CC.Window.windowChecker 2).run (expired false) =
      (CC.Window.windowChecker 2).run (expired true) ∧
    OnlineChecker.SameFutures (Admissible.stale 2) (expired false) (expired true) ∧
    ∀ I : Level, .si ≤ I → ∀ C : OnlineChecker ℕ ℕ,
      C.Monitors I (Admissible.stale 2) →
      C.run (expired false) ≠ C.run (expired true) := by
  obtain ⟨hf,_,_,_,hfp⟩ := expired_spec false
  obtain ⟨ht,_,_,_,htp⟩ := expired_spec true
  refine ⟨CC.Window.monitors 2, by decide +kernel,
    CC.Window.sameFutures_of_versions hf ht (fun k => ?_), ?_⟩
  · simp only [expired, versions_concat]
    rfl
  intro I hi C hc
  have h₁ : ofTrace (expired false ++ expiredProbe) ⊨ .ser := by decide +kernel
  have h₂ : ¬ ofTrace (expired true ++ expiredProbe) ⊨ .si := by decide +kernel
  exact hc.run_ne_of_distinguishable
    ⟨expiredProbe, hfp, htp, fun e => h₂ ((e.mp (h₁.mono (Level.le_ser I))).mono hi)⟩

end IsolationMonitoring.Optimal.Blind
