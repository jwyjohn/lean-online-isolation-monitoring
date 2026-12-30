module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllRounds

/-!
# A lower bound from several periods

Each block of `5*m` keys has `w` rounds with `m` writers and `m` readers.
Each reader chooses a prefix of `q` signals for each writer in each round.
Three new sessions test a choice using the version that saves the reader's row.
For `1 ≤ q ≤ m`, depth at least `w+1`, and enough keys, values and sessions,
`needsBits_roundCuts` gives `B*w*(m*m)*Nat.log 2 (q+1)` bits for `B` blocks.
The name limits apply to the prefixes. Correctness applies to all admissible inputs.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Tags Staleness OnlineChecker

namespace Cuts

variable {B w m q : ℕ}

/-- Let a run at depth `w+1` succeed with names below `S,K,V`.
Session `S` reads a saved version `y` among the last `w+1`. This session
and the next two test the mark from `x` to a different key `k`. If `x` is
among the last `w` versions of its key, the extension is admissible and
satisfies CC exactly when that mark is absent from the saved row. -/
theorem test_row {S K V k : ℕ} {l : List (Arrival ℕ ℕ)} {g : Graph} {x y : Version}
    (hg : Good (w+1) l g) (hn : NamesBelow S K V l)
    (hy : y.2 ∈ (versions l y.1).take (w+1)) (hx : x.2 ∈ (versions l x.1).take w)
    (hne : x.1 ≠ k) :
    let r := l ++ Probes.read S y :: test (S+1) S x (k,V) (x.1,V)
    Admissible.stale (w+1) r ∧
      (ofTrace r ⊨ .cc ↔ ¬ Hits g.le (g.past y) x (some k)) := by
  have he := hg.live.empty_session (s := S) fun b hb => (hn b hb).1.ne
  let p := g.push S (g.past y) ∅ g.le
  let a := l ++ [Probes.read S y]
  have hp : Good (w+1) a p := by
    refine ⟨stale_append_read_iff.mpr ⟨hg.adm,hy⟩,?_⟩
    rw [run_concat_of_some hg.run,hg.live.first_step (a := Probes.read S y)
      he (reads_read _ _),writes_read]
    rfl
  have he' : p.sess S = g.past y := by
    simpa [p,Graph.sess_push,addWriter_empty] using (hg.live.inv.past y).closed hg.live.inv
  have hs : ∀ b ∈ a, b.sid < S+1 := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact Nat.lt_succ_of_lt (hn b hb).1
    · rw [List.mem_singleton.mp hb,sid_read]; omega
  have hx' : x.2 ∈ (versions a x.1).take w := by rw [versions_concat]; exact hx
  have absent (u) : (u,V) ∉ p.vers := by
    rw [show p.vers = g.vers by simp [p,Graph.push]]
    intro hv
    obtain ⟨b,hb,hw⟩ := (vers_run hg.run _).mp hv
    exact Nat.lt_irrefl _ (hn.of_lastWrite hb hw).2
  have ho : p.le = g.le := addWriter_empty _ _
  have ht := hp.test_tag hs (Nat.lt_succ_self S) (absent k) (absent x.1) hx' rfl hne
  rw [Has,he',ho] at ht
  rw [List.append_cons]
  exact ht

/-- Session `2*m` reads the row saved by reader `m+t` in round `i`. It and
sessions `2*m+1` and `2*m+2` test the mark for signal `a` of writer `j`. -/
def roundProbe (i : Round B w) (t j : Fin m) (a : Fin q) :=
  let r := offset m i
  Probes.read (2*m) (save i t) :: test (2*m+1) (2*m) (startAt r j)
    ((point r (j,a)).1,w*q) ((startAt r j).1,w*q)

/-- For `q ≤ m`, run the periods in the first `2*m` sessions. Use the next
three sessions to test signal `a` of writer `j` for reader `m+t` in round `i`.
The extension is admissible at depth `w+1`. It satisfies CC exactly when
the signal lies outside the chosen prefix. -/
theorem roundProbe_iff (F : Tables B w m q) (hq : q ≤ m) (i : Round B w)
    (t j : Fin m) (a : Fin q) :
    Admissible.stale (w+1) (history F ++ roundProbe i t j a) ∧
      (ofTrace (history F ++ roundProbe i t j a) ⊨ .cc ↔ ¬ a.val < (F i (j,t)).val) := by
  obtain ⟨g,hg,h⟩ := record_rounds F hq
  have hn := names_rounds F (Nat.zero_lt_of_lt a.isLt) hq
  have hg' : Good (w+1) (history F) g := ⟨hg.adm.mono (by have := i.2.isLt; omega),hg.run⟩
  have ht := test_row (y := save i t) (x := startAt (offset m i) j)
    (k := (point (offset m i) (j,a)).1) hg' hn
    (List.take_subset_take_left _ (Nat.le_succ w) ((h i).2 t).1)
    ((h i).1 j) (by simp only [startAt,point]; omega)
  exact ⟨ht.1,ht.2.trans (not_congr (((h i).2 t).2 j a))⟩

end Cuts

/-- For `w+1 ≤ d`, `1 ≤ q ≤ m`, `w*q ≤ V`, `B*(5*m) ≤ K` and `2*m ≤ S`, each
checker correct for CC on all of `Admissible.stale d` needs at least
`B*w*(m*m)*Nat.log 2 (q+1)` bits on that set with `NamesBelow S K V`.
Sessions below `m` write and the next `m` sessions read and save their rows.
The probe uses sessions `2*m`, `2*m+1` and `2*m+2`. -/
theorem needsBits_roundCuts (d K V S B w m q : ℕ) (hd : w+1 ≤ d) (hp : 1 ≤ q)
    (hq : q ≤ m) (hv : w*q ≤ V) (hk : B*(5*m) ≤ K) (hs : 2*m ≤ S) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (B*w*(m*m)*Nat.log 2 (q+1)) := by
  by_cases hw : w = 0
  · intro C _ b _
    simp [hw]
  apply NeedsBits.of_distinguishable_card (fun F : Cuts.Tables B w m q => Cuts.history F)
  · intro F
    obtain ⟨_,h,_⟩ := Cuts.record_rounds F hq
    exact ⟨h.adm.mono (by omega),(Cuts.names_rounds F hp hq).mono hs hk hv⟩
  · intro F G he
    by_contra hn
    apply he
    funext i ⟨j,t⟩
    apply SI.Front.cut_unique
    intro a
    obtain ⟨ha,ea⟩ := Cuts.roundProbe_iff F hq i t j a
    obtain ⟨hb,eb⟩ := Cuts.roundProbe_iff G hq i t j a
    have h := not_not.mp fun h => hn ⟨_,ha.mono hd,hb.mono hd,h⟩
    exact not_iff_not.mp (ea.symm.trans (h.trans eb))
  · simp only [Cuts.Tables,Cuts.Round,Cuts.Choice,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,← Nat.pow_mul]
    rw [Nat.mul_comm (m*m),Nat.mul_comm (B*w*(m*m)),Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero q)) _

end IsolationMonitoring.Optimal.CC.Window
