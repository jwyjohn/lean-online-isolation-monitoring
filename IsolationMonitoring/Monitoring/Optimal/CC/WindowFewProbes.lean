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
    Admissible.updateStale d l ∧ (ofTrace l ⊨ .cc ↔ ¬ P) := by
  obtain ⟨ha,he⟩ := h.probe hk hv hu hb
  refine ⟨ha,fun hs hp => ?_,fun hn =>
    (he.mpr (fun e => hn (only e))).mono (by decide : Level.cc ≤ .si)⟩
  have hy := h.writer.mpr ⟨hk,hv,rfl⟩
  have hw := Txn.writes_of_lastWrite (lastWrite_of_writer? hy)
  have ht := h.order hk (Nat.lt_succ_self v) hv
  exact reject_reads ha.1.1.1 (h.writer.mpr ⟨hk,by omega,rfl⟩) hw
    (h.writer.mpr ⟨hu,hb,rfl⟩) (.inl ⟨ht.1,ht.2,mem_of_writer? hy⟩) (hit hp) hs

private theorem time_test (F : Times d m) (v : Fin (d-1)) (i j : Fin m) :
    let l := (timeSchedule F).trace ++
      [readProbe 1 (m+j.val) (v.val+1),readProbe 1 i.val v.val]
    Admissible.updateStale d l ∧ (ofTrace l ⊨ .cc ↔ ¬ i.val < (F v j).val) := by
  let A := timeSchedule F
  have mono {x y : TxnId} (hx : 0 < x.idx) (hp : TransGen (graph A.trace) x y) :=
    ((time_valid F).local_path (by intros; contradiction) hx hp).2.le
  have hv : v.val+1 < d := by omega
  apply probe (time_valid F) (k := i.val) (u := m+j.val) (by omega) hv (by omega) hv
  · exact (time_path F (R := (ofTrace A.trace).toAbs.rel) (fun e => e)
      (fun h p => mono h (TransGen.mono (fun _ _ e => Or.inl e) _ _ p)) v i j).mpr
  · exact (time_path F (R := graph A.trace) Or.inl mono v i j).mp

/-- Session 0 writes `2*m` keys in the time schedule. Session 1 reads key `m+j`
at version `v+1` and key `i` at version `v`. The extension belongs to
`Admissible.stale d`. It satisfies CC exactly when the selected time is at most `i`. -/
theorem time_probe (F : Times d m) (v : Fin (d-1)) (i j : Fin m) :
    let l := (timeSchedule F).trace ++
      [readProbe 1 (m+j.val) (v.val+1),readProbe 1 i.val v.val]
    Admissible.stale d l ∧ (ofTrace l ⊨ .cc ↔ ¬ i.val < (F v j).val) := by
  obtain ⟨h,e⟩ := time_test F v i j
  exact ⟨⟨h.1.1,h.2⟩,e⟩

private theorem different_times {F G : Times d m} (hne : F ≠ G) :
    Distinguishable .cc (Admissible.updateStale d) (timeSchedule F).trace
      (timeSchedule G).trace := by
  by_contra hn
  apply hne
  funext v j
  apply cut_unique
  intro i
  obtain ⟨hf,ef⟩ := time_test F v i j
  obtain ⟨hg,eg⟩ := time_test G v i j
  exact not_iff_not.mp (ef.symm.trans ((not_not.mp fun e => hn ⟨_,hf,hg,e⟩).trans eg))

private theorem of_update {a : ℕ}
    (h : NeedsBits .cc (Admissible.updateStale d) (SI.Within d K V S) a) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      a := by
  intro C hc b hb
  exact h C (hc.mono fun _ h => ⟨h.1.1,h.2⟩) b
    (hb.mono fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩)

/-- Assume `2*m ≤ K`, `1 ≤ S` and `d ≤ V`. The choices of write times in session 0
give a lower bound of `(d-1)*m*Nat.log 2 (m+1)` bits on `Admissible.stale d`
with `NamesBelow S K V`.
Each checker must be correct for CC on all of `Admissible.stale d`.
The two reads of each probe use session 1. -/
theorem needsBits_times (d m K V S : ℕ) (hk : 2*m ≤ K) (hs : 1 ≤ S) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      ((d-1)*m*Nat.log 2 (m+1)) := by
  exact of_update (needsBits_times_of hk hs hv different_times)

variable {B : ℕ}

private theorem block_test (F : Blocks d B m) (b : Fin B) (v : Fin (d-1)) (i j : Fin m) :
    let l := (blockSchedule F).trace ++
      [readProbe (2*m) (m+j.val+2*m*b.val) (v.val+1),readProbe (2*m) (i.val+2*m*b.val) v.val]
    Admissible.updateStale d l ∧ (ofTrace l ⊨ .cc ↔ ¬ F b v i j = true) := by
  let A := blockSchedule F
  have hv : v.val+1 < d := by omega
  apply probe (block_valid F) (coord_lt (show i.val < 2*m by omega) b) hv
    (coord_lt (show m+j.val < 2*m by omega) b) hv
  · exact (block_bit F (R := (ofTrace A.trace).toAbs.rel) (fun e => e)
      (fun e => (block_valid F).edge (Or.inl e)) b v i j).mpr
  · exact (block_bit F (R := graph A.trace) Or.inl (block_valid F).edge b v i j).mp

/-- The block schedule uses sessions below `2*m`. Session `2*m` reads version `v+1`
of key `m+j` and version `v` of key `i` within block `b`.
The extension belongs to `Admissible.stale d`. It satisfies CC exactly when
the transaction of session `m+j` skips the selected read from session `i`. -/
theorem block_probe (F : Blocks d B m) (b : Fin B) (v : Fin (d-1)) (i j : Fin m) :
    let l := (blockSchedule F).trace ++
      [readProbe (2*m) (m+j.val+2*m*b.val) (v.val+1),readProbe (2*m) (i.val+2*m*b.val) v.val]
    Admissible.stale d l ∧ (ofTrace l ⊨ .cc ↔ ¬ F b v i j = true) := by
  obtain ⟨h,e⟩ := block_test F b v i j
  exact ⟨⟨h.1.1,h.2⟩,e⟩

private theorem different_blocks {F G : Blocks d B m} (hne : F ≠ G) :
    Distinguishable .cc (Admissible.updateStale d) (blockSchedule F).trace
      (blockSchedule G).trace := by
  by_contra hn
  apply hne
  funext b v i j
  obtain ⟨hf,ef⟩ := block_test F b v i j
  obtain ⟨hg,eg⟩ := block_test G b v i j
  exact Bool.eq_iff_iff.mpr
    (not_iff_not.mp (ef.symm.trans ((not_not.mp fun e => hn ⟨_,hf,hg,e⟩).trans eg)))

/-- Assume `B*(2*m) ≤ K`, `2*m ≤ S` and `d ≤ V`. The blocks use sessions below
`2*m`. Each probe uses session `2*m`. Each checker correct for CC on all of
`Admissible.stale d` needs at least `B*(d-1)*m^2` bits on the inputs there
with `NamesBelow S K V`. -/
theorem needsBits_blocks (d B m K V S : ℕ) (hk : B*(2*m) ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (B*(d-1)*m^2) := by
  exact of_update (needsBits_blocks_of hk hs hv different_blocks)

end IsolationMonitoring.Optimal.CC.Window.Few
