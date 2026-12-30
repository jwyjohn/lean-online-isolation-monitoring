module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewProbes
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeLetters

/-!
# Values on two sides of a common row

Use the rows of the SI front checker with `2*q+1 ≤ d`, `q*(a+2) < V` and `1 ≤ S`.
The old and new letters must differ at each selected coordinate. In session 0
each update reads the previous row. To test a coordinate, session 1 reads a letter
and then zero on the same key. A letter newer than zero gives a cycle in CC
saturation. For an older letter the extension satisfies SI and thus CC.

`values_card` bounds the number of tables by two codes of a CC checker and the
cost of selecting coordinates. It counts states on inputs in `Admissible.stale d`
with `NamesBelow S K V`. The checker must be correct on all of `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History Staleness OnlineChecker Relation SI.Front

variable {d K V S q a i j k v b : ℕ} {l : List (Arrival ℕ ℕ)}

private theorem causal {w t : TxnId} (h : Chains l)
    (hi : Writer l k i w) (hj : Writer l k j t) (he : j ≤ i) :
    ReflTransGen (ofTrace l).toAbs.rel w t := by
  induction i generalizing w with
  | zero =>
    obtain rfl : j = 0 := by omega
    rw [hi.unique hj]
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le he with hlt | rfl
    · obtain ⟨u,hu⟩ := hi.newer (Nat.le_succ i)
      have hc := (h (t := u) hi).mpr ⟨i,rfl,hu⟩
      exact (ih hu (by omega)).head hc.rel
    · rw [hi.unique hj]

/-- Suppose an input in `Admissible.updateStale d` satisfies SI and leaves session 1
unused. Session 1 reads the same key twice, at lags `j` and `i+1` in the window.
The extension belongs to `Admissible.stale d` and satisfies CC exactly when `i < j`. -/
theorem lag_probe (hl : Admissible.updateStale d l) (hs : ofTrace l ⊨ .si)
    (hf : ∀ c ∈ l, c.sid ≠ 1)
    (hb : ((versions l k).take d)[j]? = some b)
    (hv : ((versions l k).take d)[i+1]? = some v) :
    let w := [readProbe 1 k b,readProbe 1 k v]
    Admissible.stale d (l ++ w) ∧ (ofTrace (l ++ w) ⊨ .cc ↔ i < j) := by
  obtain ⟨ha,ht⟩ := SI.Front.lag_probe hl hs hf hb hv
  refine ⟨⟨ha.1.1,ha.2⟩,fun hc => lt_of_not_ge fun hle => ?_,
    fun h => (ht.mpr h).mono (by decide : Level.cc ≤ .si)⟩
  have h := SI.Front.run_spec hl.1 hl.2
  cases he : (SI.Front.checker ℕ ℕ d).run l with
  | none => rw [he] at h; exact h hs
  | some σ =>
    rw [he] at h
    change SI.Front.Inv d l σ at h
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (writer?_ofTrace_isSome_iff.mpr
      (mem_versions.mp (List.mem_of_getElem? (get_version hv).2)))
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (writer?_ofTrace_isSome_iff.mpr
      (mem_versions.mp (List.mem_of_getElem? (get_version hb).2)))
    have hw : Writer l k (i+1) p := ⟨v,(get_version hv).2,hp⟩
    obtain ⟨x,hx⟩ := hw.newer (Nat.le_succ _)
    have ht' := (h.chains hw).mpr ⟨i,rfl,hx⟩
    exact reject_reads ha.1.1.1 hp ht'.writes hz ht'.rel
      (causal h.chains hx ⟨b,(get_version hb).2,hz⟩ hle) hc

/-- Assume `q*(a+2) < V`, `2*q+1 ≤ d` and `1 ≤ S`. Session 0 writes each row.
Session 1 reads a value and then zero. For a checker correct for CC on all of
`Admissible.stale d`, let `b` bits encode its states there with `NamesBelow S K V`.
The table count `(a+1)^(K*q)` is at most the number of pairs of codes times
`(K*q+1)^(K*q)`. -/
theorem values_card (C : OnlineChecker ℕ ℕ) (hc : C.Monitors .cc (Admissible.stale d))
    (hh : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b)
    (hv : q*(a+2) < V) (hd : 2*q+1 ≤ d) (hs : 1 ≤ S) :
    (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b := by
  have lag : Rows.LagTest .cc d := by
    intro l i j k v b hl hs hf hb hv
    have si := hs.mono (Level.le_ser .si)
    exact ⟨(SI.Front.lag_probe hl si hf hb hv).1,(Few.lag_probe hl si hf hb hv).2⟩
  exact Rows.bound lag C (hc.mono fun _ h => ⟨h.1.1,h.2⟩)
    (hh.mono fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩) hv hd hs

end IsolationMonitoring.Optimal.CC.Window.Few
