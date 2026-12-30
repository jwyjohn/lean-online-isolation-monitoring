module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeSchedule
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeGroups

/-!
# SER lower bound from groups of readers

Assume `2 ≤ d ≤ V`, `1 ≤ S` and `B*S+m ≤ K`. Each session updates its own
`B` keys. For each of the last `m` keys, a cut specifies how many updates
the session has made when it reads that key. The SER reader group includes
the reader itself.

Round one permits a read before all updates. If `B = 0`, there are no updates.
If `0 < B`, the first update occurs in round two.
When a read and an update share a transaction, the cut counts that update.

The choices give a lower bound on bits for states reached on `SI.Within d K V S`
by each checker correct for SER on `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Relation OnlineChecker SI.Front

variable {B m S d : ℕ}

/-- Assign the last `m` keys to session zero in round zero. Assign each other
key a first version in round zero and an update in a round from two through `B+1`. -/
def groupSchedule (d : ℕ) (F : Cuts B m S) : Schedule d (B*S+m) S (B+2) where
  count k := if k < B*S then 2 else 1
  pos k v := if k < B*S then ⟨k/B, if v = 0 then 0 else k%B+2⟩ else ⟨0,0⟩
  extra := cutRead F

private theorem cut_extra {F : Cuts B m S} {t : TxnId} {k v : ℕ} (h : cutRead F t k v = true) :
    B*S ≤ k ∧ v = 0 ∧ 0 < t.idx := by
  unfold cutRead at h
  split at h
  · rw [decide_eq_true_eq] at h
    omega
  · contradiction

/-- With `2 ≤ d` and `1 ≤ S`, each table of cuts gives a valid group schedule. -/
theorem group_valid (F : Cuts B m S) (hd : 2 ≤ d) (hs : 1 ≤ S) :
    (groupSchedule d F).Valid := by
  constructor
  · intros
    simp only [groupSchedule]
    split <;> omega
  · intro k v _ _
    simp only [groupSchedule]
    split
    · rename_i hk
      have hb : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      refine ⟨(Nat.div_lt_iff_lt_mul hb).mpr (by rwa [Nat.mul_comm]), ?_⟩
      have := Nat.mod_lt k hb
      change (if v = 0 then 0 else k%B+2) < B+2
      split <;> omega
    · exact ⟨hs,Nat.zero_lt_succ _⟩
  · intro k v w _ hv hw
    simp only [groupSchedule] at hw ⊢
    split at hw
    · rename_i hk
      simp [hk,show v = 0 by omega,show w ≠ 0 by omega]
    · omega
  · intro t k v _ _ he
    obtain ⟨hk,_,ht⟩ := cut_extra he
    simp [groupSchedule,Nat.not_lt.mpr hk,Schedule.Precedes,ht]

private theorem cut_lt (s : Fin S) (i : Fin B) : cutKey s i < B*S := by
  have h := Nat.mul_le_mul_left B s.isLt
  rw [Nat.mul_succ] at h
  unfold cutKey
  omega

private theorem group_path {F : Cuts B m S} (h : (groupSchedule d F).Valid)
    {x y : TxnId} (hx : 0 < x.idx)
    (hp : ReflTransGen (ofTrace (groupSchedule d F).trace).toAbs.serGraph x y) :
    x.sid = y.sid ∧ x.idx ≤ y.idx := by
  induction hp with
  | refl => exact ⟨rfl,le_rfl⟩
  | @tail a b _ he ih =>
    rcases he with hr | ha
    · rcases h.direct hr with ⟨hs,ht⟩ | ⟨k,v,_,_,he,hr⟩
      · exact ⟨ih.1.trans hs,ih.2.trans ht.le⟩
      · have ha : a.idx = 0 := by
          rw [← he]
          simp [groupSchedule,Nat.not_lt.mpr (cut_extra hr).1]
        omega
    · obtain ⟨_,k,v,_,hv,hr,_⟩ := schedule_anti h ha
      simp [groupSchedule,Nat.not_lt.mpr (cut_extra hr).1] at hv

private theorem group_test (F : Cuts B m S) (hd : 2 ≤ d)
    (s : Fin S) (i : Fin B) (j : Fin m) {z : ℕ}
    (hz : Probes.Unused (groupSchedule d F).trace (B*S+j.val) 0 0 z) :
    Probe d (groupSchedule d F).trace
      [Probes.update S (B*S+j.val) 0 0 z, Probes.read S (cutKey s i,0)]
      (decide (i.val < (F s j).val)) := by
  let A := groupSchedule d F
  let u := B*S+j.val
  have h := group_valid F hd (Nat.zero_lt_of_lt s.isLt)
  have hu : u < B*S+m := by unfold u; omega
  have hc : A.count u = 1 := by simp [A,groupSchedule,u]
  have hv : 0 < A.count u := by omega
  have hk : cutKey s i < B*S+m := (cut_lt s i).trans_le (Nat.le_add_right _ _)
  have hk' : A.count (cutKey s i) = 2 := by simp [A,groupSchedule,cut_lt s i]
  have hx : A.pos (cutKey s i) 1 = ⟨s.val,i.val+2⟩ := by
    simp [A,groupSchedule,cut_lt s i]
    simp [cutKey,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),
      Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt]
  obtain ⟨c,ha⟩ := accepted_of_sat h.within.1 (sat_schedule h)
  have hn : ¬ ∃ t, Target (ofTrace A.trace) (u,0) t := by
    rintro ⟨t,ht⟩
    exact (show ¬ 0+1 < A.count u by omega) ((schedule_target h hu hv).mp ht).1
  have hw := h.writer.mpr ⟨hu,hv,rfl⟩
  have hp := group_probe (t := (cutKey s i,0)) (k := u) (s := S) ha h.within.1.2
    (schedule_retained h hk (show 0 < A.count (cutKey s i) by omega)) (schedule_retained h hu hv)
    (Bool.eq_false_iff.mpr (hn ∘ (ha.model.closed _).mp))
    (show cutKey s i ≠ u by have := cut_lt s i; unfold u; omega)
    (fun a he => (A.names a he).1.ne) hz
  suffices c.reach (cutKey s i,0) (.rg (u,0)) = decide (i.val < (F s j).val) by
    rw [this] at hp
    exact hp
  rw [Bool.eq_iff_iff,decide_eq_true_eq,ha.model.reach]
  have hv' : 0 < A.count (cutKey s i) := by omega
  constructor
  · rintro ⟨x,y,ht,hg,p⟩
    have he := ((schedule_target h hk hv').mp ht).2
    rw [← he,hx] at p
    obtain ⟨hs,hi⟩ := group_path h (Nat.zero_lt_succ _) p
    change s.val = y.sid at hs
    change i.val+2 ≤ y.idx at hi
    rcases hg.2 with hy | hy
    · have hy' : A.pos u 0 = y := Option.some.inj (hw.symm.trans hy)
      rw [← hy'] at hi
      simp [A,groupSchedule,u] at hi
    · have hr : (u,0) ∈ ((ofTrace A.trace).txn y).extReads := hy.2
      rw [Schedule.txn hy.mem] at hr
      have he := (h.ext.mp hr).2.2.resolve_left
        (fun he => (show ¬ 0+1 < A.count u by omega) he.1)
      change cutRead F y u 0 = true at he
      simp [cutRead,u,← hs,s.isLt,j.isLt] at he
      omega
  · intro hi
    let y : TxnId := ⟨s.val,(F s j).val+1⟩
    have hy : y ∈ ofTrace A.trace := Schedule.mem.mpr ⟨s.isLt,Nat.succ_lt_succ (F s j).isLt⟩
    refine ⟨⟨s.val,i.val+2⟩,y,(schedule_target h hk hv').mpr
      ⟨show 0+1 < A.count (cutKey s i) by omega,hx⟩,⟨hn,.inr ?_⟩,?_⟩
    · refine ⟨Option.isSome_iff_exists.mpr ⟨_,hw⟩,?_⟩
      rw [Schedule.txn hy]
      exact h.ext.mpr ⟨hu,hv,Or.inr (by simp [groupSchedule,cutRead,u,y,s.isLt,j.isLt])⟩
    · rcases lt_or_eq_of_le (show i.val+2 ≤ (F s j).val+1 by omega) with he | he
      · exact .single (Or.inl (Or.inl ⟨rfl,he,hy⟩))
      · rw [he]

/-- For `2 ≤ d`, session `S` can separate different tables of cuts at SER.
It updates a key with an unused value and then reads another key.
Both extensions belong to `updateStale d`.
The name limits on the counted inputs do not restrict the probe session or the new value. -/
theorem distinguishable_cuts (hd : 2 ≤ d) {F G : Cuts B m S} (hne : F ≠ G) :
    Distinguishable .ser (Admissible.updateStale d) (groupSchedule d F).trace
      (groupSchedule d G).trace := by
  by_contra hn
  apply hne
  funext s j
  apply cut_unique
  intro i
  obtain ⟨_,hf,hg⟩ := Probes.unused_both (groupSchedule d F).trace (groupSchedule d G).trace
    (B*S+j.val) 0 0
  have he := (group_test F hd s i j hf).eq (group_test G hd s i j hg) hn
  simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp he

/-- For `B*S+m ≤ K`, `1 ≤ S` and `2 ≤ d ≤ V`, each checker correct for SER on
`Admissible.updateStale d` needs this many bits on `SI.Within d K V S`. -/
theorem needsBits_groups (d B m K V S : ℕ) (hd : 2 ≤ d) (hk : B*S+m ≤ K)
    (hs : 1 ≤ S) (hv : d ≤ V) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
      (S*m*Nat.log 2 (B+1)) := by
  apply NeedsBits.of_distinguishable_card (fun F : Cuts B m S => (groupSchedule d F).trace)
  · exact fun F => ⟨(group_valid F hd hs).within.1,(groupSchedule d F).names.mono le_rfl hk hv⟩
  · exact fun _ _ => distinguishable_cuts hd
  · simp only [Cuts,Fintype.card_fun,Fintype.card_fin]
    rw [← Nat.pow_mul,Nat.mul_comm (S*m),Nat.mul_comm m,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero B)) _

end IsolationMonitoring.Optimal.SER.Window
