module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewDiagonal
public import IsolationMonitoring.Monitoring.SingleSession.StoreLowerBound

/-!
# Choices of keys in one session

There are `m*w` transactions in session 0. Each writes a source. For each of the
next `m` keys, each of `n` values has `q` possible source transactions or no write.
Use disjoint groups of sources for the values. The test of a write by a given
transaction uses only the source and two new values. The target can have expired.

`needsBits_writes` counts these choices when `n*q ≤ m*w` and `w+1 ≤ d`.
It applies to every checker correct for CC on all of `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History SingleSession Staleness ManyKeys OnlineChecker Tags

variable {m w n q d K S V : ℕ}

/-- For each target key and each value, choose a number below `q` or skip the write. -/
abbrev Writes (m n q : ℕ) := Fin m × Fin n → Fin (q+1)

/-- A source writes the target if its quotient is the chosen number for this
target and its remainder. The choice `q` skips the write. -/
def chosen (R : Writes m n q) (i : Source m w) (j : Fin m) : Bool :=
  if h : 0 < n then
    let c := R (j,⟨(number i).val % n,Nat.mod_lt _ h⟩)
    decide (c.val < q ∧ (number i).val / n = c.val)
  else false

/-- Session 0 writes the source and all its selected targets in one transaction.
Each target gets the remainder of the source number modulo `n`. -/
def joint (R : Writes m n q) (i : Source m w) :=
  writeFun (i.1.val :: ((List.finRange m).filter (chosen R i)).map fun j => m+j.val)
    fun k => if k < m then i.2.val else (number i).val % n

/-- Write one transaction in session 0 for each of the `m*w` sources. -/
def jointInput (w : ℕ) (R : Writes m n q) :=
  (Subsets.items m w).map (joint R)

/-- Session 1 reads the source. Sessions 2, 1 and 3 then test the target mark.
The two new writes have value `V`. -/
def jointProbe (V : ℕ) (i : Source m w) (j : Fin m) :=
  Probes.read 1 (source i) :: test 2 1 (source i) (m+j.val,V) (i.1.val,V)

private theorem source_write (R : Writes m n q) (i : Source m w) :
    (joint R i).txn.lastWrite i.1.val = some i.2.val := by
  simp [joint,lastWrite_writeFun,i.1.isLt]

private theorem target_write (R : Writes m n q) (i : Source m w) (j : Fin m) :
    (joint R i).txn.lastWrite (m+j.val) =
      if chosen R i j then some ((number i).val % n) else none := by
  simp [joint,lastWrite_writeFun,show m+j.val ≠ i.1.val by omega,Fin.ext_iff.symm]

private theorem classify {R : Writes m n q} {i : Source m w} {k v : ℕ}
    (h : (joint R i).txn.lastWrite k = some v) :
    (k = i.1.val ∧ v = i.2.val) ∨
      ∃ j, k = m+j.val ∧ v = (number i).val % n ∧ chosen R i j = true := by
  have hk : k ∈ i.1.val :: ((List.finRange m).filter (chosen R i)).map fun j => m+j.val := by
    rw [joint,lastWrite_writeFun] at h
    split at h
    · assumption
    · contradiction
  rcases List.mem_cons.mp hk with rfl | hk
  · rw [source_write] at h
    exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    have ht := (List.mem_filter.mp hj).2
    rw [target_write,ite_eq_left ht] at h
    exact .inr ⟨j,rfl,(Option.some.inj h).symm,ht⟩

private theorem diff (hn : 0 < n) (R : Writes m n q) :
    (ofTrace (jointInput w R)).Differentiated := by
  refine differentiated_ofTrace_iff.mpr (List.pairwise_map.mpr ?_)
  have h : (Subsets.items m w).Nodup := List.nodup_dedup _
  refine h.imp fun {i i'} he k v hi hi' => he ?_
  rcases classify hi with ⟨ha,hb⟩ | ⟨j,ha,hb,hc⟩ <;>
    rcases classify hi' with ⟨ha',hb'⟩ | ⟨j',ha',hb',hc'⟩
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · omega
  · omega
  · obtain rfl : j = j' := Fin.ext (by omega)
    have hm := hb.symm.trans hb'
    simp only [chosen,dite_eq_left hn,decide_eq_true_eq] at hc hc'
    have hd : (number i).val / n = (number i').val / n := by
      rw [hc.2,hc'.2]
      exact congrArg (fun r : Fin n => (R (j,r)).val) (Fin.ext hm)
    apply finProdFinEquiv.injective
    apply Fin.ext
    change (number i).val = (number i').val
    rw [← Nat.div_add_mod (number i).val n,hd,hm,Nat.div_add_mod]

private theorem good (hn : 0 < n) (R : Writes m n q) :
    ∃ g, Good (w+1) (jointInput w R) g := by
  have ha (a) (h : a ∈ jointInput w R) : a.txn.IntConsistent ∧ a.txn.extReads = [] := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact writeFun_readsNothing _ _
  have hd := diff (w := w) hn R
  have hf : Fresh 1 (jointInput w R) := fresh_of_extReads_eq_nil fun a h => (ha a h).2
  have hw := Admissible.writerFirst_of_extReads_eq_nil hd ha
  have hs := (monitors_writerFirst _ hw).mpr (sat_of_fresh_one .cc hd hf)
  obtain ⟨g,hg⟩ := verdictAfter_eq_true_iff.mp hs
  exact ⟨g,⟨hw,hf.mono (by omega)⟩,hg⟩

private theorem names (R : Writes m n q) (hn : 0 < n) (hw : w ≤ V) (hv : n ≤ V) :
    NamesBelow 1 (2*m) V (jointInput w R) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  refine ⟨Nat.zero_lt_one,?_⟩
  intro o ho
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ho
  simp only [Op.key,Op.val]
  have := Nat.mod_lt (number i).val hn
  rcases List.mem_cons.mp hk with rfl | hk
  · split <;> omega
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    split <;> omega

private theorem fresh_source (R : Writes m n q) (hn : 0 < n) (i : Source m w) :
    (source i).2 ∈ (versions (jointInput w R) (source i).1).take w := by
  have bound : (versions (jointInput w R) i.1.val).length ≤ w := by
    rw [← List.toFinset_card_of_nodup (versions_nodup (diff hn R) i.1.val)]
    refine (Finset.card_le_card (t := Finset.range w) ?_).trans (Finset.card_range w).le
    intro v hv
    obtain ⟨a,ha,hw⟩ := mem_versions.mp (List.mem_toFinset.mp hv)
    obtain ⟨i',_,rfl⟩ := List.mem_map.mp ha
    rcases classify hw with ⟨_,rfl⟩ | ⟨j,hj,_⟩
    · exact Finset.mem_range.mpr i'.2.isLt
    · omega
  rw [source,List.take_of_length_le bound]
  exact mem_versions.mpr ⟨_,List.mem_map.mpr ⟨i,Subsets.mem_items i,rfl⟩,source_write R i⟩

/-- Assume `1 ≤ n ≤ V` and `w ≤ V`. The input writes all sources and selected
targets in session 0. The probe uses sessions 1, 2 and 3. The extension belongs
to `Admissible.stale (w+1)`. CC holds exactly when source `i` omits target `j`. -/
theorem joint_probe (R : Writes m n q) (i : Source m w) (j : Fin m)
    (hn : 0 < n) (hw : w ≤ V) (hv : n ≤ V) :
    Admissible.stale (w+1) (jointInput w R ++ jointProbe V i j) ∧
    (ofTrace (jointInput w R ++ jointProbe V i j) ⊨ .cc ↔ chosen R i j = false) := by
  obtain ⟨g,hg⟩ := good (w := w) hn R
  have h := names (w := w) R hn hw hv
  have absent (k : ℕ) : (k,V) ∉ g.vers := by
    intro hm
    obtain ⟨a,ha,he⟩ := (vers_run hg.run _).mp hm
    exact Nat.lt_irrefl _ (h.of_lastWrite ha he).2
  obtain ⟨u,hu,_,he⟩ := exists_mem_ofTrace_of_mem
    (show joint R i ∈ jointInput w R from List.mem_map.mpr ⟨i,Subsets.mem_items i,rfl⟩)
  have hx : Writer (ofTrace (jointInput w R)) (source i) u :=
    (writer?_eq_some_iff hg.adm.1.1).mpr ⟨hu,by rw [he]; exact source_write R i⟩
  have ht := diagonal_probe hg (fun a ha => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (h a ha).1)) (absent (m+j.val)) (absent i.1.val) hx (fresh_source R hn i) rfl
    (show i.1.val ≠ m+j.val by omega)
  refine ⟨ht.1,ht.2.trans ?_⟩
  rw [he,target_write]
  cases chosen R i j <;> simp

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

/-- With `2*m ≤ K`, `w+1 ≤ d`, `w ≤ V`, `1 ≤ n ≤ V`, `n*q ≤ m*w` and `1 ≤ S`,
each checker correct for CC on all of `Admissible.stale d` needs this many bits
on the inputs there with `NamesBelow S K V`. The writes use session 0.
The probes use sessions 1, 2 and 3 and may exceed the name limits. -/
theorem needsBits_writes (d K V S m w n q : ℕ) (hk : 2*m ≤ K) (hd : w+1 ≤ d)
    (hw : w ≤ V) (hn : 0 < n) (hv : n ≤ V) (hq : n*q ≤ m*w) (hs : 1 ≤ S) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (m*n * Nat.log 2 (q+1)) := by
  apply NeedsBits.of_distinguishable_card (fun R : Writes m n q => jointInput w R)
  · intro R
    obtain ⟨_,h⟩ := good (w := w) hn R
    exact ⟨h.adm.mono hd,(names R hn hw hv).mono hs hk le_rfl⟩
  · intro R R' h
    by_contra he
    apply h
    apply recover hn hq
    intro i j
    obtain ⟨ha,ea⟩ := joint_probe R i j hn hw hv
    obtain ⟨hb,eb⟩ := joint_probe R' i j hn hw hv
    have e := ea.symm.trans ((not_not.mp fun hn => he ⟨_,ha.mono hd,hb.mono hd,hn⟩).trans eb)
    cases h₁ : chosen R i j <;> cases h₂ : chosen R' i j <;> simp_all
  · simp only [Writes,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm (m*n),Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero q)) _

end IsolationMonitoring.Optimal.CC.Window.Few
