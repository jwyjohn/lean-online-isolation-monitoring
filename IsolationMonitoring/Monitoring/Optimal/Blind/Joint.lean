module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewWrites
public import IsolationMonitoring.Monitoring.Staleness.Serial

/-!
# Choices of targets in one session for CC through SER

The input `Few.jointInput` writes one source and selected targets in each transaction.
The CC probe tests whether a source writer wrote a target, even after that write
leaves the window. If the writer omitted the target, a serial execution exists.
It puts the two new writes just before the source writer.

`needsBits_joint` counts these choices for each level from CC through SER.
The checker must monitor all of `Admissible.stale d`. The name limits apply to the
counted inputs in session 0. The probes use sessions 1, 2 and 3.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open History SingleSession Staleness OnlineChecker CC.ManyKeys CC.Window
open CC.Window.Few CC.Window.Tags

variable {m w n q d K S V : ℕ} {I : Level}
variable {l p r : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {x b c : Version}

private theorem fresh_tail (h : Fresh 1 p) (hr : WriteOnly r) : Fresh 1 (p ++ r) := by
  induction r using List.reverseRecOn with
  | nil => simpa
  | append_singleton r z ih =>
    rw [← List.append_assoc, fresh_concat]
    exact ⟨ih (fun t ht => hr t (List.mem_append_left _ ht)), by
      rw [(hr z (by simp)).2.2]
      simp⟩

private def schedule (p r : List (Arrival ℕ ℕ)) (a : Arrival ℕ ℕ) (x b c : Version) :=
  p ++ [writeAt 2 b] ++ [readWriteAt 3 b c] ++ [a] ++ [Probes.read 3 x] ++
    [Probes.read 1 x] ++ [Probes.read 1 b] ++ r

private theorem fresh_schedule (h : WriteOnly (p ++ a :: r))
    (hx : a.txn.lastWrite x.1 = some x.2) (hb : a.txn.lastWrite b.1 = none)
    (hk : b.1 ≠ c.1) : Fresh 1 (schedule p r a x b c) := by
  have hp : Fresh 1 p := fresh_of_extReads_eq_nil fun t ht =>
    (h t (List.mem_append_left _ ht)).2.2
  have ha := (h a (by simp)).2.2
  have hr : WriteOnly r := fun t ht => h t (by simp [ht])
  have hw := Txn.mem_writes.mp (show b ∈ (writeAt 2 b).txn.writes by simp)
  have hn : (readWriteAt 3 b c).txn.lastWrite b.1 = none := by
    simp [readWriteAt, Txn.lastWrite, Txn.bufAux, hk]
  apply fresh_tail _ hr
  simp only [fresh_concat, hp, ha, reads_writeAt, reads_readWriteAt, reads_read,
    List.forall_mem_singleton, versions_concat, hx, hb, hn, hw]
  simp [Probes.read, Txn.lastWrite, Txn.bufAux]

private theorem sessions (h : WriteOnly (p ++ a :: r)) (x b c : Version) (s : ℕ) :
    (ofTrace (p ++ a :: r ++ Probes.read 1 x :: test 2 1 x b c)).session s =
      (ofTrace (schedule p r a x b c)).session s := by
  have ha := (h a (by simp)).1
  by_cases hs : s = 0
  · simp [schedule, session_ofTrace, test, writeAt, readWriteAt, Probes.read, hs, ha]
  have hr : (r.filter fun t => t.sid = s) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    simp [(h t (by simp [ht])).1, Ne.symm hs]
  by_cases h₁ : 1 = s
  · subst s
    simp [schedule, session_ofTrace, test, writeAt, readWriteAt, Probes.read, hr, ha]
  simp [schedule, session_ofTrace, test, writeAt, readWriteAt, Probes.read,
    hr, ha, h₁, Ne.symm hs, List.filter_cons]

/-- Every arrival of `l` is in session 0, is internally consistent and has no
external reads. One transaction writes `x` and omits the key of `b`. Let `c` have a key
different from the key of `b`. Session 1 reads `x`. The test uses sessions 2, 1 and 3.
If the extension is differentiated, it satisfies SER. -/
theorem sat_diagonal (h : WriteOnly l) (ha : a ∈ l) (hx : a.txn.lastWrite x.1 = some x.2)
    (hb : a.txn.lastWrite b.1 = none) (hk : b.1 ≠ c.1)
    (hd : (ofTrace (l ++ Probes.read 1 x :: test 2 1 x b c)).Differentiated) :
    ofTrace (l ++ Probes.read 1 x :: test 2 1 x b c) ⊨ .ser := by
  obtain ⟨p,r,rfl⟩ := List.append_of_mem ha
  have hd' : (ofTrace (schedule p r a x b c)).Differentiated := by
    apply Differentiated.of_le _ hd
    intro s
    rw [sessions h]
  refine Sat.of_le ?_ hd' (sat_of_fresh_one .ser hd' (fresh_schedule h hx hb hk))
  intro s
  rw [sessions h]

private theorem only (R : Writes m n q) : WriteOnly (jointInput w R) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl,writeFun_readsNothing _ _⟩

/-- For `1 ≤ n ≤ V` and `w ≤ V`, session 0 writes the sources and the selected
targets. The probe uses sessions 1, 2 and 3. The extension belongs to `stale (w+1)`.
At each level from CC to SER it satisfies the level exactly when `i` omits `j`. -/
theorem joint_probe_level (hi : .cc ≤ I) (R : Writes m n q) (i : Source m w) (j : Fin m)
    (hn : 0 < n) (hw : w ≤ V) (hv : n ≤ V) :
    Admissible.stale (w+1) (jointInput w R ++ jointProbe V i j) ∧
    (ofTrace (jointInput w R ++ jointProbe V i j) ⊨ I ↔ chosen R i j = false) := by
  obtain ⟨ha,he⟩ := joint_probe R i j hn hw hv
  refine ⟨ha, fun h => he.mp (h.mono hi), fun h => ?_⟩
  apply Sat.mono (Level.le_ser I)
  apply sat_diagonal (only R) (a := joint R i) (x := source i)
    (b := (m+j.val,V)) (c := (i.1.val,V)) _ _ _ _ ha.1.1
  · exact List.mem_map.mpr ⟨_,Subsets.mem_items i,rfl⟩
  · simp [joint,source,lastWrite_writeFun,i.1.isLt]
  · simp [joint,lastWrite_writeFun,show m+j.val ≠ i.1.val by omega,Fin.ext_iff.symm,h]
  · exact show m+j.val ≠ i.1.val by omega

private theorem recover {R R' : Writes m n q} (hn : 0 < n) (hq : n*q ≤ m*w)
    (he : ∀ (i : Source m w) (j : Fin m), chosen R i j = chosen R' i j) : R = R' := by
  funext ⟨j,r⟩
  have test (a : Fin q) : a.val = (R (j,r)).val ↔ a.val = (R' (j,r)).val := by
    have bound : r.val+n*a.val < m*w := by
      have h := Nat.mul_le_mul_left n a.isLt
      rw [Nat.mul_succ] at h
      omega
    let i : Source m w := finProdFinEquiv.symm ⟨_,bound⟩
    have hi : (number i).val = r.val+n*a.val := by
      simp [number,pack,i,Nat.mod_add_div]
    have bit (f : Writes m n q) : chosen f i j = true ↔ a.val = (f (j,r)).val := by
      have hm : (⟨(number i).val % n,Nat.mod_lt _ hn⟩ : Fin n) = r :=
        Fin.ext (by simp [hi,Nat.mod_eq_of_lt r.isLt])
      have hd : (number i).val / n = a.val := by
        simp [hi,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt r.isLt]
      simp only [chosen,dite_eq_left hn,hm,hd,decide_eq_true_eq]
      exact ⟨And.right,fun e => ⟨e ▸ a.isLt,e⟩⟩
    rw [← bit R,← bit R',he]
  apply Fin.ext
  rcases lt_trichotomy (R (j,r)).val (R' (j,r)).val with h | h | h
  · exact (test ⟨_,show (R (j,r)).val < q by omega⟩).mp rfl
  · exact h
  · exact (test ⟨_,show (R' (j,r)).val < q by omega⟩).mpr rfl |>.symm

/-- Assume positive `m,w,n`, with `w ≤ V` and `n ≤ V`. The joint writes in session 0
give an input in `stale (w+1)` with `NamesBelow 1 (2*m) V` that satisfies SER. -/
theorem joint_spec (R : Writes m n q) (hm : 0 < m) (hp : 0 < w)
    (hn : 0 < n) (hw : w ≤ V) (hv : n ≤ V) :
    Admissible.stale (w+1) (jointInput w R) ∧ NamesBelow 1 (2*m) V (jointInput w R) ∧
      ofTrace (jointInput w R) ⊨ .ser := by
  let i : Source m w := (⟨0,hm⟩,⟨0,hp⟩)
  have h := (joint_probe R i i.1 hn hw hv).1.of_prefix (List.prefix_append _ _)
  refine ⟨h, ?_, sat_of_fresh_one .ser h.1.1 (fresh_of_extReads_eq_nil
    (fun a ha => (only R a ha).2.2))⟩
  intro a ha
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
  refine ⟨Nat.zero_lt_one,?_⟩
  intro o ho
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ho
  simp only [Op.key,Op.val]
  have := Nat.mod_lt (number t).val hn
  rcases List.mem_cons.mp hk with rfl | hk
  · split <;> omega
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    split <;> omega

/-- Let `2*m ≤ K`, `w+1 ≤ d`, `w ≤ V`, `1 ≤ n ≤ V`, `n*q ≤ m*w` and `1 ≤ S`.
Each checker correct at a level from CC to SER on all of `stale d` needs at least
`clog₂ ((q+1)^(m*n))` bits there with `NamesBelow S K V`. The writes use session 0.
The probes use sessions 1, 2 and 3 and can exceed the name limits. -/
theorem needsBits_joint (hi : .cc ≤ I) (hk : 2*m ≤ K) (hd : w+1 ≤ d)
    (hw : w ≤ V) (hn : 0 < n) (hv : n ≤ V) (hq : n*q ≤ m*w) (hs : 1 ≤ S) :
    NeedsBits I (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (Nat.clog 2 ((q+1)^(m*n))) := by
  intro C hc b hb
  by_cases hm : m = 0
  · simp [hm]
  by_cases hp : w = 0
  · have : q = 0 := by
      simpa [hp,hn.ne'] using hq
    simp [this]
  apply Nat.clog_le_of_le_pow
  have hcard : Fintype.card (Writes m n q) = (q+1)^(m*n) := by
    simp [Writes]
  rw [← hcard]
  refine hc.card_le_two_pow_of_distinguishable (fun R => jointInput w R) ?_ ?_ hb
  · intro R
    obtain ⟨ha,hb',_⟩ := joint_spec R (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hp) hn hw hv
    exact ⟨ha.mono hd,hb'.mono hs hk le_rfl⟩
  · intro R R' h
    by_contra he
    apply h
    apply recover hn hq
    intro i j
    obtain ⟨ha,ea⟩ := joint_probe_level hi R i j hn hw hv
    obtain ⟨hb',eb⟩ := joint_probe_level hi R' i j hn hw hv
    have e := ea.symm.trans ((not_not.mp fun hh => he ⟨_,ha.mono hd,hb'.mono hd,hh⟩).trans eb)
    cases h₁ : chosen R i j <;> cases h₂ : chosen R' i j <;> simp_all

end IsolationMonitoring.Optimal.Blind
