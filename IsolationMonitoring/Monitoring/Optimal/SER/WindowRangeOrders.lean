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

private theorem time_path (F : Times d m) (v : Fin (d-1)) (i j : Fin m) :
    let A := timeSchedule F
    ReflTransGen (ofTrace A.trace).toAbs.serGraph (A.pos i (v.val+1))
      (A.pos (m+j.val) (v.val+1)) ↔ i.val < (F v j).val := by
  let A := timeSchedule F
  let x := A.pos i (v.val+1)
  let y := A.pos (m+j.val) (v.val+1)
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
    · rcases schedule_path (time_valid F) hp with h | ⟨h,_⟩
      · exact h.le
      · exact h.le
  · intro h
    rcases lt_or_eq_of_le h with ht | ht
    · exact .single (Or.inl (Or.inl ⟨rfl,ht,hy⟩))
    · change ReflTransGen (ofTrace A.trace).toAbs.serGraph x y
      rw [show x = y from congrArg₂ TxnId.mk rfl ht]

/-- For different choices of write times, two reads in session 1 give a common
continuation in `updateStale d` with different SER verdicts. The session limit
on the counted inputs does not apply to the probe. -/
theorem distinguishable_times {F G : Times d m} (hne : F ≠ G) :
    Distinguishable .ser (Admissible.updateStale d) (timeSchedule F).trace
      (timeSchedule G).trace := by
  by_contra hn
  apply hne
  funext v j
  apply cut_unique
  intro i
  have hv : v.val+1 < d := by omega
  exact (time_path F v i j).symm.trans ((schedule_agree (time_valid F) (time_valid G) hn
    (k := i.val) (v := v.val) (u := m+j.val) (b := v.val+1)
    (by omega) hv hv (by omega) hv hv).trans (time_path G v i j))

/-- For `2*m ≤ K`, `1 ≤ S` and `d ≤ V`, the choices of write times give this bit
bound on `SI.Within d K V S` for each SER checker correct on `Admissible.updateStale d`. -/
theorem needsBits_times (d m K V S : ℕ) (hk : 2*m ≤ K) (hs : 1 ≤ S) (hv : d ≤ V) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
      ((d-1)*m*Nat.log 2 (m+1)) := by
  apply NeedsBits.of_distinguishable_card (fun F : Times d m => (timeSchedule F).trace)
  · exact fun F => ⟨(time_valid F).within.1,(timeSchedule F).names.mono hs hk hv⟩
  · exact fun _ _ => distinguishable_times
  · simp only [Times,Fintype.card_fun,Fintype.card_fin]
    rw [← Nat.pow_mul, Nat.mul_comm ((d-1)*m),Nat.mul_comm m, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)) _

private theorem coords {i n : ℕ} (hi : i < n) (b : ℕ) :
    (i+n*b)%n = i ∧ (i+n*b)/n = b := by
  simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hi),Nat.mod_eq_of_lt hi,
    Nat.div_eq_of_lt hi]

private theorem coord_lt {i n : ℕ} (hi : i < n) (b : Fin B) : i+n*b.val < B*n := by
  have h := Nat.mul_le_mul_left n b.isLt
  rw [Nat.mul_succ,Nat.mul_comm n B] at h
  omega

private theorem block_path (F : Blocks d B m) {x y : TxnId}
    (h : TransGen (ofTrace (blockSchedule F).trace).toAbs.serGraph x y) :
    x.idx < y.idx ∨ (x.idx = y.idx ∧
      selected (matrix F (x.idx/d)) y.sid (x.idx%d) x.sid = true) := by
  have edge {x y} (he : (ofTrace (blockSchedule F).trace).toAbs.serGraph x y) :
      x.idx < y.idx ∨ (x.idx = y.idx ∧
        selected (matrix F (x.idx/d)) y.sid (x.idx%d) x.sid = true) := by
    rcases schedule_edge (block_valid F) he with hh | ⟨ht,_,k,v,_,hv,rfl,hr⟩
    · exact Or.inl hh
    · obtain ⟨h₁,h₂⟩ := coords (show v < d from hv) (k/(2*m))
      refine Or.inr ⟨ht,?_⟩
      simp only [blockSchedule,h₁,h₂]
      exact (Bool.and_eq_true _ _).mp hr |>.2
  induction h with
  | single he => exact edge he
  | tail _ he ih =>
    rcases ih with ht | ⟨ht,ha⟩ <;> rcases edge he with hu | ⟨hu,hb⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · have := selected_bounds ha
      have := selected_bounds hb
      omega

private theorem block_bit (F : Blocks d B m) (b : Fin B) (v : Fin (d-1)) (i j : Fin m) :
    let A := blockSchedule F
    ReflTransGen (ofTrace A.trace).toAbs.serGraph (A.pos (i.val+2*m*b.val) (v.val+1))
      (A.pos (m+j.val+2*m*b.val) (v.val+1)) ↔ F b v i j = true := by
  let A := blockSchedule F
  let k := i.val+2*m*b.val
  let u := m+j.val+2*m*b.val
  let r := v.val+1
  have hi : i.val < 2*m := by omega
  have hj : m+j.val < 2*m := by omega
  have hr : r < d := by unfold r; omega
  have h₁ := coords hi b.val
  have h₂ := coords hj b.val
  have h₃ := coords hr b.val
  have hm : matrix F b.val = F b := by simp [matrix]
  change ReflTransGen (ofTrace A.trace).toAbs.serGraph (A.pos k r) (A.pos u r) ↔ _
  constructor
  · intro hp
    rcases reflTransGen_iff_eq_or_transGen.mp hp with he | hp
    · have := congrArg TxnId.sid he
      simp only [A,blockSchedule,k,u,h₁.1,h₂.1] at this
      omega
    · rcases block_path F hp with h | ⟨_,h⟩
      · simp only [A,blockSchedule,k,u,h₁.2,h₂.2,lt_self_iff_false] at h
      · simpa only [A,blockSchedule,k,u,h₁.1,h₁.2,h₂.1,h₃.1,h₃.2,hm,r,selected_bit] using h
  · intro he
    have hy : A.pos u r ∈ ofTrace A.trace := Schedule.mem.mpr
      ((block_valid F).bounds (k := u) (v := r) (coord_lt hj b) hr)
    refine .single (Or.inl (Or.inr (AbsHistory.wr_iff.mpr ⟨k,(block_valid F).wr.mpr
      ⟨hy,coord_lt hi b,r,hr,rfl,Or.inr ?_⟩⟩)))
    simp [A,blockSchedule,k,u,h₁.1,h₁.2,h₂.1,h₂.2,hm,r,selected_bit,he]

/-- For different tables of block choices, two reads in session `2*m` give a common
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
  exact Bool.eq_iff_iff.mpr ((block_bit F b v i j).symm.trans (he.trans (block_bit G b v i j)))

/-- For `B*(2*m) ≤ K`, `2*m ≤ S` and `d ≤ V`, each checker correct for SER on
`Admissible.updateStale d` needs one bit per choice on `SI.Within d K V S`. -/
theorem needsBits_blocks (d B m K V S : ℕ) (hk : B*(2*m) ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
      (B*(d-1)*m^2) := by
  apply NeedsBits.of_distinguishable_card (fun F : Blocks d B m => (blockSchedule F).trace)
  · exact fun F => ⟨(block_valid F).within.1,(blockSchedule F).names.mono hs hk hv⟩
  · exact fun _ _ => distinguishable_blocks
  · simp only [Blocks,Choices,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.pow_mul]
    exact le_of_eq (congrArg (fun x => 2^x) (by ring))

end IsolationMonitoring.Optimal.SER.Window
