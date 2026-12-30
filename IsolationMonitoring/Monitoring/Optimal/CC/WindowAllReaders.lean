module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllChoices
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeTimes

/-!
# A lower bound from the lengths of prefixes

The first `m` sessions write. Each of the next `n` sessions selects one of
`q+1` prefix lengths per writer. The probe uses the selected reader and
two new sessions. For `2 ≤ d`, `3*m+q ≤ K`, `1 ≤ q ≤ V` and `m+n ≤ S`,
`needsBits_cuts` gives `m*n*Nat.log 2 (q+1)` bits on `Admissible.stale d`
with `NamesBelow S K V`. The checker must be correct for CC on the whole
of `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Tags OnlineChecker

namespace Cuts

variable {m n q : ℕ}

/-- With at least one signal per writer, the period uses sessions below `m+n`,
keys below `r.1+3*m+q` and values below `(r.2+1)*q`. -/
theorem names (r : Offset) (F : Choice m n q) (hq : 1 ≤ q) :
    NamesBelow (m+n) (r.1+3*m+q) ((r.2+1)*q) (period r F) := by
  rw [Nat.add_mul,Nat.one_mul]
  have hr : r.2 ≤ r.2*q := by simpa using Nat.mul_le_mul_left r.2 hq
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simp [writeAt,startAt,Op.key,Op.val]
    omega
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ha
  simp only [step,send,List.mem_cons,List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨u,hu,rfl⟩
  · simp [writeAt,point,Op.key,Op.val]
    omega
  · simp [writeAt,bell,Op.key,Op.val]
    omega
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    simp [Probes.read,bell,Op.key,Op.val]
    omega

/-- Sessions `m+n` and `m+n+1` test the mark from source `i` to its target at
index `j` in the row of reader `m+t`. The new value is `q`. -/
def probe (i : Fin m) (j : Fin q) (t : Fin n) :=
  test (m+n) (m+t.val) (startAt (0,0) i) ((point (0,0) (i,j)).1,q)
    ((startAt (0,0) i).1,q)

/-- Writers below `m` send signals to the next `n` sessions. Append the test
of reader `m+t` with sessions `m+n` and `m+n+1`. The input is admissible at
depth two and satisfies CC exactly when the reader skipped signal `j` of writer `i`. -/
theorem probe_iff (F : Choice m n q) (i : Fin m) (j : Fin q) (t : Fin n) :
    Admissible.stale 2 (input F ++ probe i j t) ∧
      (ofTrace (input F ++ probe i j t) ⊨ .cc ↔ ¬ j.val < (F (i,t)).val) := by
  obtain ⟨g,hg,hx,hr⟩ := record F
  have hn : NamesBelow (m+n) (3*m+q) q (input F) := by
    simpa [input] using names (0,0) F (Nat.zero_lt_of_lt j.isLt)
  have absent (k) : (k,q) ∉ g.vers := by
    intro he
    obtain ⟨a,ha,hw⟩ := (vers_run hg.run _).mp he
    exact Nat.lt_irrefl _ (hn.of_lastWrite ha hw).2
  have h := hg.test_tag (x := startAt (0,0) i) (fun a ha => (hn a ha).1)
    (Nat.add_lt_add_left t.isLt m) (absent (point (0,0) (i,j)).1)
    (absent (startAt (0,0) i).1) (by simpa [startAt] using hx i) rfl
    (by simp only [startAt,point]; omega)
  exact ⟨h.1,h.2.trans (not_congr (hr i j t))⟩

end Cuts

/-- Let `2 ≤ d`, `3*m+q ≤ K`, `1 ≤ q ≤ V` and `m+n ≤ S`. Writers below `m` and
the next `n` readers give `m*n*Nat.log 2 (q+1)` bits on `Admissible.stale d`
with `NamesBelow S K V` for every checker correct for CC on all of
`Admissible.stale d`. Each test uses one reader and sessions `m+n` and `m+n+1`. -/
theorem needsBits_cuts (d K V S m n q : ℕ) (hd : 2 ≤ d) (hk : 3*m+q ≤ K)
    (hq : 1 ≤ q) (hv : q ≤ V) (hs : m+n ≤ S) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (m*n*Nat.log 2 (q+1)) := by
  apply NeedsBits.of_distinguishable_card (fun F : Cuts.Choice m n q => Cuts.input F)
  · intro F
    obtain ⟨_,h,_⟩ := Cuts.record F
    have hn : NamesBelow (m+n) (3*m+q) q (Cuts.input F) := by
      simpa [Cuts.input] using Cuts.names (0,0) F hq
    exact ⟨h.adm.mono hd,hn.mono hs hk hv⟩
  · intro F G he
    by_contra hn
    apply he
    funext ⟨i,t⟩
    apply SI.Front.cut_unique
    intro j
    obtain ⟨ha,ea⟩ := Cuts.probe_iff F i j t
    obtain ⟨hb,eb⟩ := Cuts.probe_iff G i j t
    have h := not_not.mp fun h => hn ⟨_,ha.mono hd,hb.mono hd,h⟩
    exact not_iff_not.mp (ea.symm.trans (h.trans eb))
  · simp only [Cuts.Choice,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm (m*n),Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero q)) _

end IsolationMonitoring.Optimal.CC.Window
