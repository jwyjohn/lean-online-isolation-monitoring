module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllBands
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyExact

/-!
# Count choices in repeated rounds on shared keys

With `w*m ≤ k*n`, the `m` writers fit `w` rounds into `k` source keys and
`n` values. The `m` readers save their choices in the second group of keys.
Two new sessions recover each bit. For depth at least `2*n+1`, at least
`2*k` keys, `2*n` values and `2*m` sessions, `needsBits_bands` gives
`w*(m*m)` bits for every checker correct for CC on all admissible inputs.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Staleness Tags OnlineChecker

namespace Bands

variable {w m k n : ℕ} (E : Placement w m k n)

/-- All `w` rounds use sessions below `2*m`, keys below `2*k` and values below `2*n`. -/
theorem names (F : Matrix w m) : NamesBelow (2*m) (2*k) (2*n) (input E F) := by
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  simp only [period,List.mem_append,List.mem_map,List.mem_flatMap,Cuts.send,List.mem_cons] at hi
  rcases hi with (⟨j,_,rfl⟩ | ⟨j,_,rfl | ⟨u,hu,rfl⟩⟩) | ⟨j,_,rfl⟩
  · simp [writeAt,src,source,Op.key,Op.val]
    omega
  · simp [writeAt,sig,src,source,Op.key,Op.val]
    omega
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    simp [Probes.read,sig,src,source,Op.key,Op.val]
    omega
  · simp [writeAt,row,sig,src,source,Op.key,Op.val]
    omega

/-- Session `2*m` reads the saved row of reader `m+t` in round `i`.
Session `2*m+1` writes a new value on the source key of writer `j`.
Session `2*m` reads the new value and then the source. -/
def probe (i : Fin w) (j t : Fin m) :=
  let x := src E i j
  let c := (x.1,2*n)
  [Probes.read (2*m) (row E i t),writeAt (2*m+1) c,Probes.read (2*m) c,Probes.read (2*m) x]

/-- After the `w` rounds with writers below `m` and the next `m` readers,
sessions `2*m` and `2*m+1` can test the bit for writer `j` and reader `m+t`
in round `i`. At depth `2*n+1` the test is admissible. It satisfies CC
exactly when the reader skipped the signal. -/
theorem probe_iff (F : Matrix w m) (i : Fin w) (j t : Fin m) :
    Admissible.stale (2*n+1) (input E F ++ probe E i j t) ∧
      (ofTrace (input E F ++ probe E i j t) ⊨ .cc ↔ ¬ F (i,j,t) = true) := by
  obtain ⟨g,hg,h⟩ := record E F
  let x := src E i j
  let y := row E i t
  let c := (x.1,2*n)
  let l := input E F ++ [Probes.read (2*m) y]
  have hn := names E F
  have hx : x.2 < n := (E (i,j)).2.isLt
  obtain ⟨p,hp,he⟩ := hg.live.first_read (s := 2*m)
    (hg.live.empty_session fun a ha => (hn a ha).1.ne) y
  have h₁ : Good (2*n+1) l p :=
    ⟨stale_append_read_iff.mpr ⟨hg.adm.mono (by omega),
      List.take_subset_take_left _ (Nat.le_succ _) (h i t).2.1⟩,hp.run⟩
  have ht : p.sess (2*m+1) = ∅ := by
    apply hp.empty_session
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (Nat.lt_succ_of_lt (hn a ha).1).ne
    · rw [List.mem_singleton.mp ha,sid_read]; omega
  have hc : c ∉ p.vers := by
    intro hv
    obtain ⟨a,ha,hw⟩ := (vers_run hp.run _).mp hv
    rcases List.mem_append.mp ha with ha | ha
    · exact Nat.lt_irrefl _ (hn.of_lastWrite ha hw).2
    · rw [List.mem_singleton.mp ha] at hw
      simp [Probes.read,Txn.lastWrite,Txn.bufAux] at hw
  have fail := hp.session_probe ht (h₁.unused hc) (Nat.lt_succ_self (2*m)).ne
    (x := x) rfl (fun e => by have : 2*n = x.2 := (Prod.mk.inj e).2; omega)
  have ha : Admissible.stale (2*n+1)
      (l ++ [writeAt (2*m+1) c,Probes.read (2*m) c,Probes.read (2*m) x]) := by
    have hw := Txn.mem_writes.mp (show c ∈ (writeAt (2*m+1) c).txn.writes by simp)
    rw [List.append_cons,List.append_cons]
    refine stale_append_read_iff.mpr ⟨stale_append_read_iff.mpr
      ⟨(h₁.write _ hc).adm,by simp [versions_concat,hw]⟩,?_⟩
    have hf : x.2 ∈ (versions l x.1).take (2*n) := by
      rw [versions_concat]
      exact (h i j).1
    change (writeAt (2*m+1) c).txn.lastWrite x.1 = some c.2 at hw
    rw [versions_concat,versions_concat,hw]
    simpa [Probes.read,Txn.lastWrite,Txn.bufAux] using (Or.inr hf : x.2 = c.2 ∨ _)
  rw [run_none_iff ha.1.noLateWriter,he,(h i t).2.2 j] at fail
  rw [probe,List.append_cons]
  exact ⟨ha,not_not.symm.trans (not_congr fail)⟩

end Bands

/-- Assume `w*m ≤ k*n`, `2*n+1 ≤ d`, `2*k ≤ K`, `2*n ≤ V` and `2*m ≤ S`.
Each checker correct for CC on all of `Admissible.stale d` needs at least
`w*(m*m)` bits on this set with `NamesBelow S K V`. Each round uses the first
`m` sessions to write and the next `m` to read and save. The probe uses
sessions `2*m` and `2*m+1`. -/
theorem needsBits_bands (d K V S w m k n : ℕ) (hf : w*m ≤ k*n) (hd : 2*n+1 ≤ d)
    (hk : 2*k ≤ K) (hv : 2*n ≤ V) (hs : 2*m ≤ S) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (w*(m*m)) := by
  by_cases hn : n = 0
  · intro C _ b _
    rw [← Nat.mul_assoc,show w*m = 0 by simpa only [hn,Nat.mul_zero,Nat.le_zero] using hf]
    simp
  obtain ⟨E⟩ : Nonempty (Bands.Placement w m k n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hf)
  apply NeedsBits.of_distinguishable_card (Bands.input E)
  · intro F
    obtain ⟨_,h,_⟩ := Bands.record E F
    exact ⟨h.adm.mono (by omega),(Bands.names E F).mono hs hk hv⟩
  · intro F G he
    by_contra hn'
    apply he
    funext ⟨i,j,t⟩
    obtain ⟨ha,ea⟩ := Bands.probe_iff E F i j t
    obtain ⟨hb,eb⟩ := Bands.probe_iff E G i j t
    have h := not_not.mp fun h => hn' ⟨_,ha.mono hd,hb.mono hd,h⟩
    exact Bool.eq_iff_iff.mpr (not_iff_not.mp (ea.symm.trans (h.trans eb)))
  · simp [Bands.Matrix]

end IsolationMonitoring.Optimal.CC.Window
