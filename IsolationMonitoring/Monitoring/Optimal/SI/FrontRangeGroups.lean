module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeTimes
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A lower bound from groups of readers

Assume `2 ≤ d` and `1 ≤ S`. Each of `S` sessions updates its own `B` keys in order
after initialization.
Another `m` keys each have one version. Each session reads each such key after
a selected number of its updates. The read can be in the next update transaction.
The reader group includes the initial writer and the direct predecessors of the
readers. Each probe uses session `S`, outside the sessions of the input.

`needsBits_groups` counts the bits necessary for these choices on `SI.Within d K V S`
for each checker correct for SI on `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Relation OnlineChecker

variable {B m S d K V : ℕ}

/-- Each session selects a prefix of its updates for each of the last `m` keys. -/
abbrev Cuts (B m S : ℕ) := Fin S → Fin m → Fin (B+1)

/-- The additional read is in the round after the selected prefix. -/
def cutRead (F : Cuts B m S) (t : TxnId) (k v : ℕ) : Bool :=
  if h : B*S ≤ k ∧ k < B*S+m ∧ t.sid < S then
    decide (v = 0 ∧ t.idx = (F ⟨t.sid,h.2.2⟩ ⟨k-B*S,by omega⟩).val + 1)
  else false

/-- For `2 ≤ d` and `1 ≤ S`, session 0 initializes the last `m` keys.
Each of the first `B*S` keys has two versions. -/
def cutSchedule (d : ℕ) (F : Cuts B m S) : Schedule d (B*S+m) S (B+2) where
  count k := if k < B*S then 2 else 1
  pos k v := if k < B*S then ⟨k/B, if v = 0 then 0 else k%B+1⟩ else ⟨0,0⟩
  extra := cutRead F

/-- An extra read in a cut schedule reads version zero of a key at or above
`B*S` in a positive round. -/
theorem cut_extra {F : Cuts B m S} {t : TxnId} {k v : ℕ} (h : cutRead F t k v = true) :
    B*S ≤ k ∧ v = 0 ∧ 0 < t.idx := by
  unfold cutRead at h
  split at h
  · rw [decide_eq_true_eq] at h
    omega
  · contradiction

/-- The schedule is valid for a positive session limit and depth at least two. -/
theorem cut_valid (F : Cuts B m S) (hd : 2 ≤ d) (hs : 1 ≤ S) : (cutSchedule d F).Valid := by
  constructor
  · intros
    simp only [cutSchedule]
    split <;> omega
  · intro k v _ _
    simp only [cutSchedule]
    split
    · rename_i hk
      have hb : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      refine ⟨(Nat.div_lt_iff_lt_mul hb).mpr (by rwa [Nat.mul_comm]), ?_⟩
      have := Nat.mod_lt k hb
      change (if v = 0 then 0 else k%B+1) < B+2
      split <;> omega
    · exact ⟨hs,Nat.zero_lt_succ _⟩
  · intro k v w _ hv hw
    simp only [cutSchedule] at hw ⊢
    split at hw
    · rename_i hk
      simp [hk,show v = 0 by omega,show w ≠ 0 by omega]
    · omega
  · intro t k v _ _ he
    obtain ⟨hk,_,ht⟩ := cut_extra he
    simp [cutSchedule,Nat.not_lt.mpr hk,Schedule.Precedes,ht]

/-- In a block of `B` consecutive keys per session, this is the key at index `i`. -/
def cutKey (s : Fin S) (i : Fin B) : ℕ := i.val + B*s.val

/-- Each key of a session block is below `B*S`. -/
theorem cut_lt (s : Fin S) (i : Fin B) : cutKey s i < B*S := by
  rw [Nat.mul_comm B S]
  exact (finProdFinEquiv (s,i)).isLt

private theorem cut_hit (F : Cuts B m S) (hd : 2 ≤ d)
    (s : Fin S) (i : Fin B) (j : Fin m) :
    let A := cutSchedule d F
    _root_.IsolationMonitoring.Reach (graph A.trace) (A.pos (cutKey s i) 1)
      (Group A.trace (.readers (B*S+j.val))) ↔
      i.val < (F s j).val := by
  let A := cutSchedule d F
  let u := B*S+j.val
  have h := cut_valid F hd (Nat.zero_lt_of_lt s.isLt)
  have hu : u < B*S+m := by unfold u; omega
  have hc : A.count u = 1 := by simp [A,cutSchedule,u]
  have hx : A.pos (cutKey s i) 1 = ⟨s.val,i.val+1⟩ := by
    simp [A,cutSchedule,cut_lt s i]
    simp [cutKey, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),
      Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]
  have hw := (h.only hu hc).1
  have loc (t k v) (he : A.extra t k v = true) :
      A.count k ≤ v+1 ∧ (A.pos k v).idx = 0 := by
    obtain ⟨hk,_,_⟩ := cut_extra he
    simp [A,cutSchedule,Nat.not_lt.mpr hk]
  change _root_.IsolationMonitoring.Reach (graph A.trace) (A.pos (cutKey s i) 1)
    (Group A.trace (.readers u)) ↔ _
  rw [hx]
  constructor
  · rintro ⟨w,hp,hw' | ⟨a,t,_,hr,he⟩⟩
    · have he := Writer.unique hw' hw
      have hz : w.idx = 0 := by rw [he]; simp [cutSchedule,u]
      rcases reflTransGen_iff_eq_or_transGen.mp hp with he | hp
      · rw [he] at hz
        contradiction
      · have hh := (h.local_path loc (Nat.zero_lt_succ _) hp).2
        exact (Nat.not_lt_zero _ (hz ▸ hh)).elim
    · have path : TransGen (graph A.trace) ⟨s.val,i.val+1⟩ t := by
        rcases reflTransGen_iff_eq_or_transGen.mp hp with e | p
        · subst w
          exact .single (Or.inl he)
        · exact p.tail (Or.inl he)
      obtain ⟨hs,ht⟩ := h.local_path loc (Nat.zero_lt_succ _) path
      obtain ⟨_,_,v,hv,_,hread⟩ := h.wr.mp hr
      change v < A.count u at hv
      have hct : (cutSchedule d F).count u = 1 := hc
      rcases hread with ⟨he,_⟩ | hread
      · omega
      · change cutRead F t u v = true at hread
        have hsid : t.sid = s.val := hs.symm
        simp [cutRead,u,hsid,j.isLt,s.isLt] at hread
        exact Nat.lt_of_succ_lt_succ (ht.trans_eq hread.2)
  · intro he
    let t : TxnId := ⟨s.val,(F s j).val+1⟩
    have ht : t ∈ ofTrace A.trace := Schedule.mem.mpr ⟨s.isLt,Nat.succ_lt_succ (F s j).isLt⟩
    refine ⟨_,.refl,Or.inr ⟨_,t,hw,h.wr.mpr ⟨ht,hu,0,?_,rfl,Or.inr ?_⟩,
      Or.inl ⟨rfl,Nat.succ_lt_succ he,ht⟩⟩⟩
    · exact hc.symm ▸ Nat.zero_lt_one
    · simp [cutSchedule,cutRead,u,t,s.isLt,j.isLt]

/-- For different cuts and depth at least two, an update and a read in session `S`
separate the inputs for SI on `Admissible.updateStale d`. -/
theorem distinguishable_cuts (hd : 2 ≤ d) {F G : Cuts B m S} (hne : F ≠ G) :
    Distinguishable .si (Admissible.updateStale d) (cutSchedule d F).trace
      (cutSchedule d G).trace := by
  by_contra hn
  apply hne
  funext s j
  apply Fin.ext_of_lt_iff
  intro i
  have hk : cutKey s i < B*S+m := (cut_lt s i).trans_le (Nat.le_add_right _ _)
  have hu : B*S+j.val < B*S+m := by omega
  have probe (H : Cuts B m S) :=
    (cut_valid H hd (Nat.zero_lt_of_lt s.isLt)).group_probe (v := 0)
      hk (by simp [cutSchedule,cut_lt s i]) hu (by simp [cutSchedule])
  obtain ⟨ha,he⟩ := probe F
  obtain ⟨ha',he'⟩ := probe G
  have eq := not_iff_not.mp (he.symm.trans ((not_not.mp fun e => hn ⟨_,ha,ha',e⟩).trans he'))
  exact (cut_hit F hd s i j).symm.trans (eq.trans (cut_hit G hd s i j))

/-- If level `I` separates valid schedules for different cuts, their count gives
a bit bound on `SI.Within d K V S` for checkers correct for `I` on `updateStale d`. -/
theorem needsBits_groups_of {I : Level} (hk : B*S+m ≤ K) (hv : d ≤ V)
    (A : Cuts B m S → Schedule d (B*S+m) S (B+2)) (valid : ∀ F, (A F).Valid)
    (sep : ∀ {F G}, F ≠ G → Distinguishable I (Admissible.updateStale d)
      (A F).trace (A G).trace) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S) (S*m*Nat.log 2 (B+1)) := by
  apply NeedsBits.of_distinguishable_card (fun F => (A F).trace)
  · exact fun F => ⟨(valid F).within.1,(A F).names.mono le_rfl hk hv⟩
  · exact fun _ _ => sep
  · simp only [Cuts,Fintype.card_fun,Fintype.card_fin]
    rw [← Nat.pow_mul,Nat.mul_comm (S*m),Nat.mul_comm m,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero B)) _

/-- With at least `B*S + m` keys, `1 ≤ S` and `2 ≤ d ≤ V`, each checker correct for SI
on `Admissible.updateStale d` needs this number of bits on `SI.Within d K V S`. -/
theorem needsBits_groups (d B m K V S : ℕ) (hd : 2 ≤ d) (hk : B*S+m ≤ K)
    (hs : 1 ≤ S) (hv : d ≤ V) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      (S*m*Nat.log 2 (B+1)) :=
  needsBits_groups_of hk hv (cutSchedule d) (fun F => cut_valid F hd hs) (distinguishable_cuts hd)

end IsolationMonitoring.SI.Front
