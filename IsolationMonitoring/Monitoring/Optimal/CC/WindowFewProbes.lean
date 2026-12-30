module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowBits
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeTimes
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeBlocks

/-!
# Two reads that test a causal path

The first read names the target. The second read names a version that precedes
the source in its session. A causal path from the source to the target gives a
cycle in CC saturation. For a valid schedule, the absence of a path in the SI graph
gives acceptance at CC. The tests below use these implications on the same pairs.

`time_probe` tests a choice of write time in session 0. It uses session 1.
`block_probe` tests one read between the two groups of a block in sessions below
`2*m`. It uses session `2*m`. For `d ≤ V`, the two lower bounds count the choices
on `Admissible.stale d` with `NamesBelow S K V` for all checkers correct for CC on
all of `Admissible.stale d`. Times require `2*m ≤ K` and `1 ≤ S`. Blocks require
`B*(2*m) ≤ K` and `2*m ≤ S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History Relation OnlineChecker SI.Front

variable {d K V S n k v u b m : ℕ}

/-- Let an input and two reads in session `S` give a differentiated history.
The input has writers `z` of `(u,b)` and `x` of `(k,v)`. The two reads name those
versions in that order. A causal edge leads from
`x` to a writer `y` of key `k`. If `y` reaches the first read's writer by zero
or more causal edges of the input, the extension violates CC. -/
theorem reject_reads {l : List (Arrival ℕ ℕ)} {x y z : TxnId}
    (hd : (ofTrace (l ++ [readProbe S u b, readProbe S k v])).Differentiated)
    (hx : (ofTrace l).writer? k v = some x) (hy : (ofTrace l).toAbs.Writes y k)
    (hz : (ofTrace l).writer? u b = some z) (hxy : (ofTrace l).toAbs.rel x y)
    (hp : ReflTransGen (ofTrace l).toAbs.rel y z) :
    ¬ ofTrace (l ++ [readProbe S u b, readProbe S k v]) ⊨ .cc := by
  let w := [readProbe S u b,readProbe S k v]
  let H := ofTrace (l ++ w)
  have hl : ofTrace l ≤ H := ofTrace_le_of_prefix (List.prefix_append _ _)
  have hm := toAbs_mono hl hd
  obtain ⟨p,q,hs,ht,ht'⟩ := exists_so_of_sublist (List.sublist_append_right l w) rfl
  have h₁ : H.toAbs.wrK u z p := by
    apply mem_toAbs_reads.mpr
    rw [ht]
    exact ⟨b,List.mem_cons_self,writer?_of_le hl hd hz⟩
  have h₂ : H.toAbs.wrK k x q := by
    apply mem_toAbs_reads.mpr
    rw [ht']
    exact ⟨v,List.mem_cons_self,writer?_of_le hl hd hx⟩
  have hpath : TransGen H.toAbs.rel y q :=
    .tail (.tail' (ReflTransGen.mono (AbsHistory.rel_mono hm) _ _ hp) (.inr h₁.wr)) (.inl hs)
  intro h
  have ha := (sat_iff_acyclic le_rfl).mp h
  have hr := AbsHistory.rel_mono hm _ _ hxy
  have hne : y ≠ x := by
    rintro rfl
    exact Acyclic.irrefl' ha _ (Or.inl hr)
  have hi := AbsHistory.inferred_cc_iff.mpr ⟨q,k,h₂,hne,hy.mono hm,hpath⟩
  exact ha.irrefl x (.tail (.single (Or.inl hr)) (Or.inr hi))

private theorem probe {F : Schedule d K S n} (h : F.Valid)
    (hk : k < K) (hv : v+1 < F.count k) (hu : u < K) (hb : b < F.count u)
    (P : Prop)
    (hit : P → ReflTransGen (ofTrace F.trace).toAbs.rel (F.pos k (v+1)) (F.pos u b))
    (only : ReflTransGen (graph F.trace) (F.pos k (v+1)) (F.pos u b) → P) :
    let l := F.trace ++ [readProbe S u b,readProbe S k v]
    Admissible.stale d l ∧ (ofTrace l ⊨ .cc ↔ ¬ P) := by
  obtain ⟨ha,he⟩ := h.probe hk hv hu hb
  refine ⟨⟨ha.1.1,ha.2⟩,fun hs hp => ?_,fun hn =>
    (he.mpr (fun e => hn (only e))).mono (by decide : Level.cc ≤ .si)⟩
  have hy := h.writer.mpr ⟨hk,hv,rfl⟩
  have hw := Txn.writes_of_lastWrite (lastWrite_of_writer? hy)
  have ht := h.order hk (Nat.lt_succ_self v) hv
  exact reject_reads ha.1.1.1 (h.writer.mpr ⟨hk,by omega,rfl⟩) hw
    (h.writer.mpr ⟨hu,hb,rfl⟩) (.inl ⟨ht.1,ht.2,mem_of_writer? hy⟩) (hit hp) hs

/-- Session 0 writes `2*m` keys in the time schedule. Session 1 reads key `m+j`
at version `v+1` and key `i` at version `v`. The extension belongs to
`Admissible.stale d`. It satisfies CC exactly when the selected time is at most `i`. -/
theorem time_probe (F : Times d m) (v : Fin (d-1)) (i j : Fin m) :
    let l := (timeSchedule F).trace ++
      [readProbe 1 (m+j.val) (v.val+1),readProbe 1 i.val v.val]
    Admissible.stale d l ∧ (ofTrace l ⊨ .cc ↔ ¬ i.val < (F v j).val) := by
  let A := timeSchedule F
  let x := A.pos i (v.val+1)
  let y := A.pos (m+j.val) (v.val+1)
  have hv : v.val+1 < d := by omega
  have hi : i.val < 2*m := by omega
  have hj : m+j.val < 2*m := by omega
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
  apply probe (time_valid F) hi hv hj hv
  · intro h
    rcases lt_or_eq_of_le (cmp.mpr h) with ht | ht
    · exact .single (Or.inl ⟨rfl,ht,Schedule.mem.mpr ((time_valid F).bounds hj hv)⟩)
    · change ReflTransGen _ x y
      rw [show x = y from congrArg₂ TxnId.mk rfl ht]
  · intro h
    apply cmp.mp
    have hx : 0 < x.idx := by simp [x,A,timeSchedule,timeOffset,i.isLt]
    rcases reflTransGen_iff_eq_or_transGen.mp h with e | hp
    · exact (congrArg TxnId.idx e.symm).le
    · exact ((time_valid F).local_path (by intros; contradiction) hx hp).2.le

private theorem different_times {F G : Times d m} (hne : F ≠ G) :
    Distinguishable .cc (Admissible.stale d) (timeSchedule F).trace (timeSchedule G).trace := by
  by_contra hn
  apply hne
  funext v j
  apply cut_unique
  intro i
  obtain ⟨hf,ef⟩ := time_probe F v i j
  obtain ⟨hg,eg⟩ := time_probe G v i j
  exact not_iff_not.mp (ef.symm.trans ((not_not.mp fun e => hn ⟨_,hf,hg,e⟩).trans eg))

/-- Assume `2*m ≤ K`, `1 ≤ S` and `d ≤ V`. The choices of write times in session 0
give a lower bound of `(d-1)*m*Nat.log 2 (m+1)` bits on `Admissible.stale d`
with `NamesBelow S K V`.
Each checker must be correct for CC on all of `Admissible.stale d`.
The two reads of each probe use session 1. -/
theorem needsBits_times (d m K V S : ℕ) (hk : 2*m ≤ K) (hs : 1 ≤ S) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      ((d-1)*m*Nat.log 2 (m+1)) := by
  apply NeedsBits.of_distinguishable_card (fun F : Times d m => (timeSchedule F).trace)
  · intro F
    have h := (time_valid F).within.1
    exact ⟨⟨h.1.1,h.2⟩,(timeSchedule F).names.mono hs hk hv⟩
  · exact fun _ _ => different_times
  · simp only [Times,Fintype.card_fun,Fintype.card_fin]
    rw [← Nat.pow_mul,Nat.mul_comm ((d-1)*m),Nat.mul_comm m,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)) _

variable {B : ℕ}

private theorem coords {i n : ℕ} (hi : i < n) (b : ℕ) :
    (i+n*b)%n = i ∧ (i+n*b)/n = b := by
  simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hi),Nat.mod_eq_of_lt hi,
    Nat.div_eq_of_lt hi]

private theorem coord_lt {i n : ℕ} (hi : i < n) (b : Fin B) : i+n*b.val < B*n := by
  have h := Nat.mul_le_mul_left n b.isLt
  rw [Nat.mul_succ,Nat.mul_comm n B] at h
  omega

private theorem block_path (F : Blocks d B m) {x y : TxnId}
    (h : TransGen (graph (blockSchedule F).trace) x y) :
    x.idx < y.idx ∨ (x.idx = y.idx ∧
      selected (matrix F (x.idx/d)) y.sid (x.idx%d) x.sid = true) := by
  have edge {x y} (he : graph (blockSchedule F).trace x y) :
      x.idx < y.idx ∨ (x.idx = y.idx ∧
        selected (matrix F (x.idx/d)) y.sid (x.idx%d) x.sid = true) := by
    rcases (block_valid F).edge he with hh | ⟨ht,_,k,v,_,hv,rfl,hr⟩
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

/-- The block schedule uses sessions below `2*m`. Session `2*m` reads version `v+1`
of key `m+j` and version `v` of key `i` within block `b`.
The extension belongs to `Admissible.stale d`. It satisfies CC exactly when
the transaction of session `m+j` skips the selected read from session `i`. -/
theorem block_probe (F : Blocks d B m) (b : Fin B) (v : Fin (d-1)) (i j : Fin m) :
    let l := (blockSchedule F).trace ++
      [readProbe (2*m) (m+j.val+2*m*b.val) (v.val+1),readProbe (2*m) (i.val+2*m*b.val) v.val]
    Admissible.stale d l ∧ (ofTrace l ⊨ .cc ↔ ¬ F b v i j = true) := by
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
  apply probe (block_valid F) (coord_lt hi b) hr (coord_lt hj b) hr
  · intro h
    have hy : A.pos u r ∈ ofTrace A.trace := Schedule.mem.mpr
      ((block_valid F).bounds (k := u) (v := r) (coord_lt hj b) hr)
    refine .single (Or.inr (AbsHistory.wr_iff.mpr ⟨k,(block_valid F).wr.mpr
      ⟨hy,coord_lt hi b,r,hr,rfl,Or.inr ?_⟩⟩))
    simp [blockSchedule,k,h₁.1,h₁.2,h₂.1,h₂.2,hm,r,selected_bit,h]
  · intro h
    change ReflTransGen (graph A.trace) (A.pos k r) (A.pos u r) at h
    rcases reflTransGen_iff_eq_or_transGen.mp h with e | hp
    · have := congrArg TxnId.sid e
      simp only [A,blockSchedule,k,u,h₁.1,h₂.1] at this
      omega
    · rcases block_path F hp with h | ⟨_,h⟩
      · simp only [A,blockSchedule,k,u,h₁.2,h₂.2,lt_self_iff_false] at h
      · simpa only [A,blockSchedule,k,u,h₁.1,h₁.2,h₂.1,h₃.1,h₃.2,hm,r,selected_bit] using h

private theorem different_blocks {F G : Blocks d B m} (hne : F ≠ G) :
    Distinguishable .cc (Admissible.stale d) (blockSchedule F).trace (blockSchedule G).trace := by
  by_contra hn
  apply hne
  funext b v i j
  obtain ⟨hf,ef⟩ := block_probe F b v i j
  obtain ⟨hg,eg⟩ := block_probe G b v i j
  exact Bool.eq_iff_iff.mpr
    (not_iff_not.mp (ef.symm.trans ((not_not.mp fun e => hn ⟨_,hf,hg,e⟩).trans eg)))

/-- Assume `B*(2*m) ≤ K`, `2*m ≤ S` and `d ≤ V`. The blocks use sessions below
`2*m`. Each probe uses session `2*m`. Each checker correct for CC on all of
`Admissible.stale d` needs at least `B*(d-1)*m^2` bits on the inputs there
with `NamesBelow S K V`. -/
theorem needsBits_blocks (d B m K V S : ℕ) (hk : B*(2*m) ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (B*(d-1)*m^2) := by
  apply NeedsBits.of_distinguishable_card (fun F : Blocks d B m => (blockSchedule F).trace)
  · intro F
    have h := (block_valid F).within.1
    exact ⟨⟨h.1.1,h.2⟩,(blockSchedule F).names.mono hs hk hv⟩
  · exact fun _ _ => different_blocks
  · simp only [Blocks,Choices,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.pow_mul]
    exact le_of_eq (congrArg (fun x => 2^x) (by ring))

end IsolationMonitoring.Optimal.CC.Window.Few
