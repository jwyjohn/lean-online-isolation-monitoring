module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowExactState
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeRows

/-!
# A test of the order of two versions

For a prefix that satisfies SER on `Admissible.updateStale d`, two reads by
an unused session compare two lags on one key. The test has the same verdict
at each level from SI to SER. The session limit on a measured prefix does
not apply to the test.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Staleness
open SI.Front (readProbe)

variable {I : Level} {d i j k v b : ℕ} {l : List (Arrival ℕ ℕ)}

/-- Assume `updateStale d l`, SER and an unused session one. Read a version at lag
`j` and then one at lag `i+1` on the same key in that session. The extension is
admissible. At each level from SI to SER, it satisfies the level exactly if `i < j`. -/
theorem lag_probe (hi : Level.si ≤ I) (hl : Admissible.updateStale d l)
    (hs : ofTrace l ⊨ .ser) (hf : ∀ c ∈ l, c.sid ≠ 1)
    (hb : ((versions l k).take d)[j]? = some b)
    (hv : ((versions l k).take d)[i+1]? = some v) :
    let w := [readProbe 1 k b,readProbe 1 k v]
    Admissible.updateStale d (l ++ w) ∧ (ofTrace (l ++ w) ⊨ I ↔ i < j) := by
  have hp := SI.Front.lag_probe hl (hs.mono (Level.le_ser .si)) hf hb hv
  refine ⟨hp.1,fun he => hp.2.mp (he.mono hi),fun hij => ?_⟩
  have ha : (serChecker.run l : Option Core).isSome :=
    (SER.monitors_noBlindOverwrite _ hl.1).mpr hs
  rcases run_spec hl with ⟨_,he⟩ | ⟨σ,c,_,he,h⟩
  · rw [he] at ha
    contradiction
  have hr : AcceptedRun d l σ c := ⟨⟨hl.1.resolvedUpdate,he⟩,hl.2,h⟩
  have test := writer_probe (t := (k,v)) (x := (k,b)) hr.accepted hl.2
    (List.mem_of_getElem? hv) (List.mem_of_getElem? hb) hf
  apply History.Sat.mono (Level.le_ser I)
  apply test.2.mpr
  apply Bool.eq_false_iff.mpr
  intro hreach
  exact Nat.not_lt_of_le hij ((hr.writer_iff ((h.slots (k,v) (i+1)).mpr (get_version hv))
    ((h.slots (k,b) j).mpr (get_version hb)) rfl).mp hreach)

end IsolationMonitoring.Optimal.SER.Window
