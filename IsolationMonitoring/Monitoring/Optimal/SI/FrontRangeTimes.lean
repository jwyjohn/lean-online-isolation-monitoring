module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePaths

/-!
# A lower bound from the order of writes in one session

Use two groups of `m` keys. Each version number has a block of `m+1` rounds.
In each block after initialization, write the first group in order in rounds
1 through `m` of the block. Each key of the second group selects a round from
0 through `m`. Path tests from the first group recover these choices.

`needsBits_times` counts the bits necessary on `SI.Within d K V S` for each checker
correct for SI on `Admissible.updateStale d`. The inputs use session 0.
The probes use session 1. Only the inputs have the name limits.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Relation OnlineChecker

variable {d m K V S : ℕ}

/-- A choice of one of `m+1` positions for each update of each key in the second group. -/
abbrev Times (d m : ℕ) := Fin (d-1) → Fin m → Fin (m+1)

/-- The position of a write within the block for its version number. -/
def timeOffset (F : Times d m) (k v : ℕ) : ℕ :=
  if k < m then k+1 else
    if h : 0 < v ∧ v < d ∧ m ≤ k ∧ k < 2*m then
      (F ⟨v-1,by omega⟩ ⟨k-m,by omega⟩).val
    else 0

/-- The single session writes all keys in the selected order. -/
def timeSchedule (F : Times d m) : Schedule d (2*m) 1 (d*(m+1)) where
  count _ := d
  pos k v := ⟨0, v*(m+1) + timeOffset F k v⟩
  extra _ _ _ := false

private theorem offset_lt (F : Times d m) (k v : ℕ) : timeOffset F k v < m+1 := by
  unfold timeOffset
  split
  · omega
  split
  · exact Fin.isLt _
  · omega

/-- The selected positions give a valid schedule. -/
theorem time_valid (F : Times d m) : (timeSchedule F).Valid := by
  have aux (k : ℕ) {v w : ℕ} (h : v < w) : v*(m+1) + timeOffset F k v < w*(m+1) := by
    have hh := Nat.mul_le_mul_right (m+1) h
    rw [Nat.succ_mul] at hh
    have := offset_lt F k v
    omega
  refine ⟨fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro k v _ hv
    exact ⟨Nat.zero_lt_one, aux k hv⟩
  · intro k v w _ hv _
    exact ⟨rfl, (aux k hv).trans_le (Nat.le_add_right _ _)⟩
  · intro _ _ _ _ _ he
    contradiction

/-- In a graph that contains the direct dependencies and preserves the order of
positive indices along paths, the path test recovers a cut of the selected time. -/
theorem time_path (F : Times d m) {R : TxnId → TxnId → Prop}
    (step : ∀ {x y}, (ofTrace (timeSchedule F).trace).toAbs.rel x y → R x y)
    (mono : ∀ {x y : TxnId}, 0 < x.idx → TransGen R x y → x.idx ≤ y.idx)
    (v : Fin (d-1)) (i j : Fin m) :
    let A := timeSchedule F
    ReflTransGen R (A.pos i (v.val+1)) (A.pos (m+j.val) (v.val+1)) ↔
      i.val < (F v j).val := by
  let A := timeSchedule F
  let x := A.pos i (v.val+1)
  let y := A.pos (m+j.val) (v.val+1)
  have hx : 0 < x.idx := by
    change 0 < (v.val+1)*(m+1) + timeOffset F i (v.val+1)
    simp [timeOffset,i.isLt]
  have hy : y ∈ ofTrace A.trace := Schedule.mem.mpr ((time_valid F).bounds
    (k := m+j.val) (v := v.val+1) (by omega) (show v.val+1 < d by omega))
  have he : timeOffset F (m+j.val) (v.val+1) = (F v j).val := by
    unfold timeOffset
    split
    · omega
    split
    · simp
    · omega
  have cmp : x.idx ≤ y.idx ↔ i.val < (F v j).val := by
    simp [x,y,A,timeSchedule,he,show timeOffset F i (v.val+1) = i.val+1 by
      simp [timeOffset,i.isLt]]
  refine Iff.trans ?_ cmp
  constructor
  · intro hp
    rcases reflTransGen_iff_eq_or_transGen.mp hp with he | hp
    · exact (congrArg TxnId.idx he.symm).le
    · exact mono hx hp
  · intro h
    rcases lt_or_eq_of_le h with ht | ht
    · exact .single (step (Or.inl ⟨rfl,ht,hy⟩))
    · change ReflTransGen R x y
      rw [show x = y from congrArg₂ TxnId.mk rfl ht]

/-- For different choices of times, two reads in session 1 separate the inputs
for SI on `Admissible.updateStale d`. -/
theorem distinguishable_times {F G : Times d m} (hne : F ≠ G) :
    Distinguishable .si (Admissible.updateStale d) (timeSchedule F).trace
      (timeSchedule G).trace := by
  by_contra hn
  apply hne
  funext v j
  apply Fin.ext_of_lt_iff
  intro i
  have hv : v.val+1 < d := by omega
  have path (A : Times d m) := time_path A (R := graph (timeSchedule A).trace) Or.inl
    (fun hx hp => ((time_valid A).local_path (by intros; contradiction) hx hp).2.le) v i j
  exact (path F).symm.trans (((time_valid F).agree (time_valid G) hn
    (k := i.val) (v := v.val) (u := m+j.val) (b := v.val+1)
    (by omega) hv hv (by omega) hv hv).trans (path G))

/-- If level `I` separates different choices of times, their count gives a bit
bound on `SI.Within d K V S` for all checkers correct for `I` on `updateStale d`. -/
theorem needsBits_times_of {I : Level} (hk : 2*m ≤ K) (hs : 1 ≤ S) (hv : d ≤ V)
    (sep : ∀ {F G : Times d m}, F ≠ G → Distinguishable I (Admissible.updateStale d)
      (timeSchedule F).trace (timeSchedule G).trace) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S)
      ((d-1)*m*Nat.log 2 (m+1)) := by
  apply NeedsBits.of_distinguishable_card (fun F : Times d m => (timeSchedule F).trace)
  · exact fun F => ⟨(time_valid F).within.1,(timeSchedule F).names.mono hs hk hv⟩
  · exact fun _ _ => sep
  · simp only [Times,Fintype.card_fun,Fintype.card_fin]
    rw [← Nat.pow_mul, Nat.mul_comm ((d-1)*m),Nat.mul_comm m, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)) _

/-- With one session, `2*m` keys and `d` values available, the choices of write times
give this bit bound on `SI.Within d K V S` for all checkers correct for SI on
`Admissible.updateStale d`. -/
theorem needsBits_times (d m K V S : ℕ) (hk : 2*m ≤ K) (hs : 1 ≤ S) (hv : d ≤ V) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      ((d-1)*m*Nat.log 2 (m+1)) :=
  needsBits_times_of hk hs hv distinguishable_times

end IsolationMonitoring.SI.Front
