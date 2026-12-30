module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeSchedule
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeTimes
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeBlocks

/-!
# SER lower bounds from write times and blocks of keys

The tests compare writers in one session or in one round. In a block schedule,
a nonempty SER path within a round consists of one selected read. The choices
of times and the selections give lower bounds on the bits for reached states
on `SI.Within d K V S` for each SER checker correct on `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Relation OnlineChecker SI.Front

variable {d B m : ℕ}

/-- For different choices of write times, two reads in session 1 give a common
continuation in `updateStale d` with different SER verdicts. The session limit
on the counted inputs does not apply to the probe. -/
theorem distinguishable_times {F G : Times d m} (hne : F ≠ G) :
    Distinguishable .ser (Admissible.updateStale d) (timeSchedule F).trace
      (timeSchedule G).trace := by
  by_contra hn
  apply hne
  funext v j
  apply Fin.ext_of_lt_iff
  intro i
  have hv : v.val+1 < d := by omega
  have path (A : Times d m) := time_path A
    (R := (ofTrace (timeSchedule A).trace).toAbs.serGraph) Or.inl
    (fun _ hp => (schedule_path (time_valid A) hp).elim (·.le) (fun h => h.1.le)) v i j
  exact (path F).symm.trans ((schedule_agree (time_valid F) (time_valid G) hn
    (k := i.val) (v := v.val) (u := m+j.val) (b := v.val+1)
    (by omega) hv hv (by omega) hv hv).trans (path G))

/-- For `2*m ≤ K`, `1 ≤ S` and `d ≤ V`, the choices of write times give this bit
bound on `SI.Within d K V S` for each SER checker correct on `Admissible.updateStale d`. -/
theorem needsBits_times (d m K V S : ℕ) (hk : 2*m ≤ K) (hs : 1 ≤ S) (hv : d ≤ V) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
      ((d-1)*m*Nat.log 2 (m+1)) :=
  needsBits_times_of hk hs hv distinguishable_times

/-- For different choices of blocks, two reads in session `2*m` give a common
continuation in `updateStale d` with different SER verdicts. The session limit
on the counted inputs does not apply to the probe. -/
theorem distinguishable_blocks {F G : Blocks d B m} (hne : F ≠ G) :
    Distinguishable .ser (Admissible.updateStale d) (blockSchedule F).trace
      (blockSchedule G).trace := by
  by_contra hn
  apply hne
  funext b v i j
  have hv : v.val+1 < d := by omega
  have he := schedule_agree (block_valid F) (block_valid G) hn (v := v.val) (b := v.val+1)
    (coord_lt (show i.val < 2*m by omega) b) hv hv
    (coord_lt (show m+j.val < 2*m by omega) b) hv hv
  have bit (A : Blocks d B m) := block_bit A
    (R := (ofTrace (blockSchedule A).trace).toAbs.serGraph)
    Or.inl (schedule_edge (block_valid A)) b v i j
  exact Bool.eq_iff_iff.mpr ((bit F).symm.trans (he.trans (bit G)))

/-- For `B*(2*m) ≤ K`, `2*m ≤ S` and `d ≤ V`, each checker correct for SER on
`Admissible.updateStale d` needs one bit per choice on `SI.Within d K V S`. -/
theorem needsBits_blocks (d B m K V S : ℕ) (hk : B*(2*m) ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
      (B*(d-1)*m^2) :=
  needsBits_blocks_of hk hs hv distinguishable_blocks

end IsolationMonitoring.Optimal.SER.Window
