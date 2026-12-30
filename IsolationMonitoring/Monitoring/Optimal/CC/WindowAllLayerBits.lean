module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLayerRows
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyExact

/-!
# A lower bound from order tests on one key

The first `2*m` sessions write `2*(w*m)` versions. The next `m*m` sessions
select edges. Each round uses the same sessions. A new session reads two
versions to test one bit. If the versions fit in the window and the names
fit the limits, each correct checker needs at least `w*(m*m)` bits.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Staleness Tags OnlineChecker

namespace Layers

variable {w m : ℕ}

/-- The `w` rounds on key zero use sessions below `2*m+m*m` and values below
`2*(w*m)`. -/
theorem names (F : Bands.Matrix w m) :
    NamesBelow (2*m+m*m) 1 (2*(w*m)) (input F) := by
  intro a ha
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp ha
  simp only [period,List.mem_append,List.mem_flatMap,Cuts.send,List.mem_cons,List.mem_map] at h
  rcases h with ⟨i,_,rfl | ⟨u,hu,rfl⟩⟩ | ⟨j,_,rfl | ⟨u,hu,rfl⟩⟩
  · have h := (finProdFinEquiv (r,i)).isLt
    simp [writeAt,src,Op.key,Op.val] at h ⊢
    omega
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    have h := (finProdFinEquiv (r,i)).isLt
    have e := (finProdFinEquiv (i,j)).isLt
    simp [Probes.read,src,link,Op.key,Op.val] at e h ⊢
    omega
  · have h := (finProdFinEquiv (r,j)).isLt
    simp [writeAt,dst,Op.key,Op.val] at h ⊢
    omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    have h := (finProdFinEquiv (r,j)).isLt
    have e := (finProdFinEquiv (i,j)).isLt
    simp [Probes.read,dst,link,Op.key,Op.val] at e h ⊢
    omega

/-- Session `2*m+m*m` reads the target of column `j` then the source of row
`i` in round `r`. -/
def probe (r : Fin w) (i j : Fin m) :=
  [Probes.read (2*m+m*m) (dst r j),Probes.read (2*m+m*m) (src r i)]

/-- Suppose `2*(w*m) ≤ d`. After the rounds on key zero with the first
`2*m+m*m` sessions, the probe in session `2*m+m*m` is admissible at depth
`d`. The result satisfies CC exactly when the selected bit is false. -/
theorem probe_iff {d : ℕ} (hd : 2*(w*m) ≤ d) (F : Bands.Matrix w m)
    (r : Fin w) (i j : Fin m) :
    Admissible.stale d (input F ++ probe r i j) ∧
      (ofTrace (input F ++ probe r i j) ⊨ .cc ↔ ¬ F (r,i,j) = true) := by
  obtain ⟨g,hg,h⟩ := record F
  obtain ⟨hx,hy,edge⟩ := h r i j
  let x := src r i
  let y := dst r j
  let s := 2*m+m*m
  have hn := names F
  have fresh (z) (hz : z ∈ g.vers) : z.2 ∈ (versions (input F) z.1).take d := by
    rw [List.take_of_length_le ((hn.length_versions_le hg.adm.1.1 z.1).trans hd)]
    exact mem_versions.mpr ((vers_run hg.run z).mp hz)
  have h₂ : 2 ≤ d := by have := (finProdFinEquiv (r,i)).isLt; omega
  have ha : Admissible.stale d (input F ++ [Probes.read s y]) :=
    stale_append_read_iff.mpr ⟨hg.adm.mono h₂,fresh _ hy⟩
  have hb : Admissible.stale d (input F ++ [Probes.read s y] ++ [Probes.read s x]) :=
    stale_append_read_iff.mpr ⟨ha,by rw [versions_concat]; exact fresh _ hx⟩
  have hs : g.sess s = ∅ := hg.live.empty_session fun a h => (hn a h).1.ne
  have he := hg.live.first_step (a := Probes.read s y) hs (reads_read s y)
  rw [writes_read] at he
  have hp : Live (input F ++ [Probes.read s y]) (g.push s (g.past y) ∅ g.le) :=
    ⟨ha.1.noLateWriter,(run_concat_of_some hg.run _).trans he⟩
  have ne : y ≠ x := by
    intro e
    have hxy : w*m+(finProdFinEquiv (r,j)).val = (finProdFinEquiv (r,i)).val :=
      (Prod.mk.inj e).2
    omega
  have fail := hp.last_read (x := x) (c := y) rfl ne
    (Finset.mem_union_left _ (hg.live.inv.past_self hy)) (by
      simp only [Finset.union_empty,addWriter_empty]
      exact fun _ h _ => hg.live.inv.past_le h)
  rw [run_none_iff hb.1.noLateWriter,addWriter_empty,edge] at fail
  rw [probe,List.append_cons]
  exact ⟨hb,not_not.symm.trans (not_congr fail)⟩

end Layers

/-- Assume `2 ≤ d`, `2*(w*m) ≤ d`, `1 ≤ K`, `2*(w*m) ≤ V` and `2*m+m*m ≤ S`.
Each checker correct for CC on all of `Admissible.stale d` needs at least
`w*(m*m)` bits on this set with `NamesBelow S K V`. In each round the first
`2*m` sessions write on key zero. The next `m*m` sessions select edges.
Session `2*m+m*m` tests a bit. -/
theorem needsBits_layers (d K V S w m : ℕ) (h₂ : 2 ≤ d) (hd : 2*(w*m) ≤ d)
    (hk : 1 ≤ K) (hv : 2*(w*m) ≤ V) (hs : 2*m+m*m ≤ S) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (w*(m*m)) := by
  apply NeedsBits.of_distinguishable_card (@Layers.input w m)
  · intro F
    obtain ⟨_,h,_⟩ := Layers.record F
    exact ⟨h.adm.mono h₂,(Layers.names F).mono hs hk hv⟩
  · intro F G he
    by_contra hn
    apply he
    funext ⟨r,i,j⟩
    obtain ⟨ha,ea⟩ := Layers.probe_iff hd F r i j
    obtain ⟨hb,eb⟩ := Layers.probe_iff hd G r i j
    have h := not_not.mp fun h => hn ⟨_,ha,hb,h⟩
    exact Bool.eq_iff_iff.mpr (not_iff_not.mp (ea.symm.trans (h.trans eb)))
  · simp [Bands.Matrix]

end IsolationMonitoring.Optimal.CC.Window
