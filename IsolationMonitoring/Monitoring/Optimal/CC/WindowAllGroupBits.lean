module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGroups
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllReaders
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLower

/-!
# Count prefix lengths in groups of writers

Each of `n` readers chooses one of `q+1` prefix lengths per writer.
The `c*b` writers share `c` sources. They use `2*c+2*(b*q)` keys and `c`
values. A reader and two new sessions test one prefix. The terms in
`groupBits` fit all positive name limits at depth at least two.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Tags OnlineChecker

namespace Groups

variable {c b n q : ℕ}

/-- Test the target of writer `p.1` at position `p.2` with reader `c*b+t`
and new sessions `c*b+n+c` and `c*b+n+c+1`. Use fresh value `c`. -/
def probe (p : Fin (c*b) × Fin q) (t : Fin n) :=
  let x := src (group p.1)
  test (c*b+n+c) (c*b+t.val) x ((dst p).1,c) (x.1,c)

/-- For the `c*b` writers, the next `n` readers and the last `c` source
sessions, the probe with reader `c*b+t` and sessions `c*b+n+c` and
`c*b+n+c+1` is admissible at depth two. Its result satisfies CC exactly
when the selected prefix excludes position `p.2` of writer `p.1`. -/
theorem probe_iff (F : Cuts.Choice (c*b) n q) (p : Fin (c*b) × Fin q) (t : Fin n) :
    Admissible.stale 2 (input F ++ probe p t) ∧
      (ofTrace (input F ++ probe p t) ⊨ .cc ↔ ¬ p.2.val < (F (p.1,t)).val) := by
  obtain ⟨g,hg,hx,hr⟩ := record F
  have hn := names F (Nat.zero_lt_of_lt (group p.1).isLt)
  have absent (k) : (k,c) ∉ g.vers := by
    intro h
    obtain ⟨a,ha,hw⟩ := (vers_run hg.run _).mp h
    exact Nat.lt_irrefl _ (hn.of_lastWrite ha hw).2
  have h := hg.test_tag (x := src (group p.1)) (fun a ha => (hn a ha).1)
    (by omega : c*b+t.val < c*b+n+c) (absent (dst p).1) (absent (group p.1).val)
    (hx _) rfl (by simp only [src,dst]; omega)
  exact ⟨h.1,h.2.trans (not_congr (hr p t))⟩

end Groups

/-- Assume `2 ≤ d`, `2*c+2*(b*q) ≤ K`, `1 ≤ c ≤ V` and `c*b+n+c ≤ S`.
Every checker correct for CC on all of `Admissible.stale d` needs at least
`c*b*n*Nat.log 2 (q+1)` bits on `All.Within d K V S`. The first `c*b` sessions
write targets. The next `n` read and the last `c` supply sources. Each test
uses one reader and sessions `c*b+n+c` and `c*b+n+c+1`. -/
theorem needsBits_groups (d K V S c b n q : ℕ) (hd : 2 ≤ d) (hk : 2*c+2*(b*q) ≤ K)
    (hc : 1 ≤ c) (hv : c ≤ V) (hs : c*b+n+c ≤ S) :
    NeedsBits .cc (Admissible.stale d) (All.Within d K V S) (c*b*n*Nat.log 2 (q+1)) := by
  apply NeedsBits.of_distinguishable_card (fun F : Cuts.Choice (c*b) n q => Groups.input F)
  · intro F
    obtain ⟨_,h,_⟩ := Groups.record F
    exact ⟨h.adm.mono hd,(Groups.names F hc).mono hs hk hv⟩
  · intro F G he
    by_contra hn
    apply he
    funext ⟨i,t⟩
    apply SI.Front.cut_unique
    intro j
    obtain ⟨ha,ea⟩ := Groups.probe_iff F (i,j) t
    obtain ⟨hb,eb⟩ := Groups.probe_iff G (i,j) t
    have h := not_not.mp fun h => hn ⟨_,ha.mono hd,hb.mono hd,h⟩
    exact not_iff_not.mp (ea.symm.trans (h.trans eb))
  · simp only [Cuts.Choice,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm (c*b*n),Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero q)) _

namespace All

/-- Use up to a quarter of the sessions for sources, up to a quarter
for writers and half, rounded down, for readers. Each group divides
`K/4` target keys into lists of equal length and drops the remainder. -/
def groupBits (K V S : ℕ) :=
  let c := min (S/4) (min V (K/4))
  let b := min (S/(4*c)) (K/4)
  let q := K/4/b
  c*b*(S/2)*Nat.log 2 (q+1)

/-- For `2 ≤ d` and all name limits, each checker correct for CC on all
of `Admissible.stale d` needs at least `groupBits K V S` bits on `Within d K V S`. -/
theorem needsBits_groupBits {d K V S : ℕ} (hd : 2 ≤ d) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (groupBits K V S) := by
  let c := min (S/4) (min V (K/4))
  let b := min (S/(4*c)) (K/4)
  let q := K/4/b
  change NeedsBits _ _ _ (c*b*(S/2)*Nat.log 2 (q+1))
  by_cases hz : c = 0
  · intro _ _ _ _
    simp [hz]
  have ht : b*q ≤ K/4 := Nat.mul_div_le _ _
  have hu : 4*(c*b) ≤ S := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  have hc : c ≤ S/4 ∧ c ≤ K/4 ∧ c ≤ V := by unfold c; omega
  exact needsBits_groups _ _ _ _ c b _ q hd (by omega) (by omega) hc.2.2 (by omega)

end All

end IsolationMonitoring.Optimal.CC.Window
