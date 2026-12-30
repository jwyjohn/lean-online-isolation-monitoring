module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllTargetRows
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllRoundBits

/-!
# A lower bound from a reader prefix per target and source

With `m` writers and `m` readers, each source selects the length of a
reader prefix for each of the `B*m` targets. The `w` rounds fit in four
groups of `B*m` keys when `w ≤ B*n`. The source and saved values are below
`n`. The target and signal values are below `w*m`. Three new sessions
test each choice at depth `n+1`. The name limits apply only to the inputs
before the probe.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Tags Staleness OnlineChecker

namespace Targets

open Bands

variable {w B m n : ℕ} (E : Layout w B m n)

/-- All `w` rounds use sessions below `2*m`, keys below `4*(B*m)` and
values below `max n (w*m)`. -/
theorem names (F : Choices w B m) : NamesBelow (2*m) (4*(B*m)) (max n (w*m)) (input E F) := by
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  simp only [period,List.mem_append,List.mem_map,List.mem_flatMap,step,Cuts.send,
    List.mem_cons] at hi
  rcases hi with (⟨j,_,rfl⟩ | ⟨p,_,rfl | rfl | ⟨u,hu,rfl⟩⟩) | ⟨j,_,rfl⟩
  · simp [writeAt,src,source,Op.key,Op.val]
    omega
  · simp [writeAt,dst,Op.key,Op.val]
    omega
  · simp [writeAt,bell,Op.key,Op.val]
    omega
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    simp [Probes.read,bell,Op.key,Op.val]
    omega
  · simp [writeAt,saved,src,source,Op.key,Op.val]
    omega

/-- Session `2*m` reads the saved version of reader `m+t` in round `i`.
It and the next two sessions test the target mark of the item `p`. -/
def probe (i : Fin w) (p : Item B m) (t : Fin m) :=
  let v := max n (w*m)
  let x := src E i p.1
  Probes.read (2*m) (saved E i t) :: test (2*m+1) (2*m) x ((dst i p).1,v) (x.1,v)

/-- After the rounds with writers below `m` and the next `m` readers, sessions
`2*m`, `2*m+1` and `2*m+2` test item `p` for reader `m+t` in round `i`.
The extension is admissible at depth `n+1` and satisfies CC exactly when
the reader lies outside the selected prefix. -/
theorem probe_iff (F : Choices w B m) (i : Fin w) (p : Item B m) (t : Fin m) :
    Admissible.stale (n+1) (input E F ++ probe E i p t) ∧
      (ofTrace (input E F ++ probe E i p t) ⊨ .cc ↔ ¬ t.val < (F i p).val) := by
  obtain ⟨g,hg,h⟩ := record E F
  have hn := (E (i,t)).2.isLt
  have hg' : Good (n+1) (input E F) g := ⟨hg.adm.mono (by omega),hg.run⟩
  have ht := Cuts.test_row (y := saved E i t) (x := src E i p.1) (k := (dst i p).1)
    hg' (names E F) (List.take_subset_take_left _ (Nat.le_succ n) (h i t).2.1)
    (h i p.1).1 (by simp only [src,source,dst]; omega)
  exact ⟨ht.1,ht.2.trans (not_congr ((h i t).2.2 p))⟩

end Targets

/-- For `1 ≤ n`, `n+1 ≤ d`, `w ≤ B*n`, `4*(B*m) ≤ K`, `max n (w*m) ≤ V`
and `2*m ≤ S`, each checker correct for CC on all of `Admissible.stale d`
needs at least `w*(m*(B*m))*Nat.log 2 (m+1)` bits on that set with
`NamesBelow S K V`. Writers below `m` choose a prefix of the next `m` readers
for each target. Sessions `2*m`, `2*m+1` and `2*m+2` test each choice. -/
theorem needsBits_targets (d K V S B w m n : ℕ) (hp : 1 ≤ n) (hd : n+1 ≤ d) (hw : w ≤ B*n)
    (hk : 4*(B*m) ≤ K) (hv : max n (w*m) ≤ V) (hs : 2*m ≤ S) :
    NeedsBits .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (w*(m*(B*m))*Nat.log 2 (m+1)) := by
  have fit : w*m ≤ B*m*n := by
    rw [Nat.mul_right_comm B]
    exact Nat.mul_le_mul_right _ hw
  obtain ⟨E⟩ : Nonempty (Targets.Layout w B m n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using fit)
  apply NeedsBits.of_distinguishable_card (Targets.input E)
  · intro F
    obtain ⟨_,h,_⟩ := Targets.record E F
    exact ⟨h.adm.mono (by omega),(Targets.names E F).mono hs hk hv⟩
  · intro F G he
    by_contra hn
    apply he
    funext i p
    apply SI.Front.cut_unique
    intro t
    obtain ⟨ha,ea⟩ := Targets.probe_iff E F i p t
    obtain ⟨hb,eb⟩ := Targets.probe_iff E G i p t
    have h := not_not.mp fun h => hn ⟨_,ha.mono hd,hb.mono hd,h⟩
    exact not_iff_not.mp (ea.symm.trans (h.trans eb))
  · simp only [Targets.Choices,Targets.Item,Targets.Key,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,← Nat.pow_mul]
    rw [Nat.mul_comm (m*(B*m)),Nat.mul_comm (w*(m*(B*m))),Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)) _

end IsolationMonitoring.Optimal.CC.Window
