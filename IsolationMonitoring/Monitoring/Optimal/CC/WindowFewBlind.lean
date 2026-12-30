module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewProbes
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeProjection
public import IsolationMonitoring.Monitoring.SingleSession.StoreLowerBound

/-!
# Two blind writes at depth two

Session 0 writes two rows that differ at every key. It can then read either
written value of any key.
CC permits only the second value. Thus the count for two codes applies even when
there is no space for a third value in the window.

For `a+2 ≤ V` and `1 ≤ S`, `blind_card` bounds the number of rows by two state
codes and a choice of coordinates. The checker must be correct for CC on all of
`Admissible.stale 2`. Count states on inputs there with `NamesBelow S K V`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History Staleness SingleSession OnlineChecker SI.Front

variable {K V S a b : ℕ}

/-- Session 0 writes row `x` at all keys below `K` in a single transaction. -/
def blind (x : Fin K → ℕ) :=
  writeFun (List.range K) fun k => if h : k < K then x ⟨k,h⟩ else 0

private theorem last (x : Fin K → ℕ) (k : Fin K) :
    (blind x).txn.lastWrite k.val = some (x k) := by
  simp [blind,lastWrite_writeFun,k.isLt]

private theorem only (x y : Fin K → ℕ) : WriteOnly [blind x,blind y] := by
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl,writeFun_readsNothing _ _⟩

private theorem allowed {x y : Fin K → ℕ} (hne : ∀ k, x k ≠ y k) :
    Admissible.stale 2 [blind x,blind y] := by
  have h := only x y
  refine ⟨Admissible.writerFirst_of_extReads_eq_nil ?_ (fun c hc => (h c hc).2),
    fresh_of_extReads_eq_nil (fun c hc => (h c hc).2.2)⟩
  rw [differentiated_ofTrace_iff,List.pairwise_cons]
  refine ⟨?_,List.pairwise_singleton _ _⟩
  intro c hc k v hw ht
  obtain rfl := List.mem_singleton.mp hc
  by_cases hk : k < K
  · rw [last x ⟨k,hk⟩] at hw
    rw [last y ⟨k,hk⟩] at ht
    exact hne _ (Option.some.inj (hw.trans ht.symm))
  · simp [blind,lastWrite_writeFun,hk] at hw

/-- Suppose rows `x` and `y` differ at every key. Session 0 writes them in that order
and reads one of the two values of key `k`. This input belongs to `Admissible.stale 2`.
It satisfies CC exactly when the read returns the value in row `y`. -/
theorem blind_probe {x y : Fin K → ℕ} (hne : ∀ k, x k ≠ y k) (k : Fin K)
    {v : ℕ} (hv : v = x k ∨ v = y k) :
    let l := [blind x,blind y,readOne k.val v]
    Admissible.stale 2 l ∧ (ofTrace l ⊨ .cc ↔ y k = v) := by
  have h := allowed hne
  have hw : v ∈ (versions [blind x,blind y] k.val).take 2 := by
    simp [versions,last,hv.symm]
  refine ⟨stale_append_read_iff.mpr ⟨h,hw⟩,?_⟩
  have ht := sat_readOne_iff (by decide : Level.ra ≤ .cc) (only x y) h.1.1
    (mem_versions.mp (List.mem_of_mem_take hw))
  rw [show applyAll Store.empty ([blind x,blind y].map Arrival.txn) k.val = some (y k) from
    applyAll_of_split _ (L₁ := [(blind x).txn]) (L₂ := []) (last y k) (by simp),
    Option.some.injEq] at ht
  exact ht

private theorem names_one {x : Fin K → ℕ} (hx : ∀ k, x k < V) (hs : 1 ≤ S) :
    NamesBelow S K V [blind x] := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  refine ⟨hs,?_⟩
  intro o ho
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ho
  have h := List.mem_range.mp hk
  exact ⟨h,by simpa [Op.val,h] using hx ⟨k,h⟩⟩

/-- For `a+2 ≤ V` and `1 ≤ S`, session 0 can write an old row with entries below
`a+1` and a new row with one extra letter. The probe reads in session 0.
For a checker correct for CC on all of `Admissible.stale 2`, let `b` bits encode
its states there with `NamesBelow S K V`. The row count `(a+1)^K` is at most
the number of pairs of codes times `(K+1)^K`. -/
theorem blind_card (C : OnlineChecker ℕ ℕ) (hc : C.Monitors .cc (Admissible.stale 2))
    (hh : C.UsesBits (fun l => Admissible.stale 2 l ∧ NamesBelow S K V l) b)
    (hv : a+2 ≤ V) (hs : 1 ≤ S) :
    (a+1)^K ≤ (2^b * (K+1)^K) * 2^b := by
  obtain ⟨enc,henc⟩ := hh
  let old (x : SI.Front.Table (Fin K) a) (k : Fin K) := (x k).val
  let new (s : Finset (Fin K)) (y : SI.Front.Table (Fin K) a) (k : Fin K) :=
    if k ∈ s then (y k).val else a+1
  let f x := enc (C.run [blind (old x)])
  let g x s y := enc (C.run [blind (old x),blind (new s y)])
  have diff {s x y} (ha : Avoids s x y) (k : Fin K) : old x k ≠ new s y k := by
    unfold old new
    split
    · exact fun e => ha _ ‹_› (Fin.ext e)
    · exact (x k).isLt.ne
  have both {s x y} (ha : Avoids s x y) :
      let l := [blind (old x),blind (new s y)]
      Admissible.stale 2 l ∧ NamesBelow S K V l := by
    refine ⟨allowed (diff ha),(namesBelow_append (l₁ := [blind (old x)])
      (l₂ := [blind (new s y)])).mpr ⟨names_one ?_ hs,names_one ?_ hs⟩⟩
    · intro k; unfold old; omega
    · intro k; unfold new; split <;> omega
  have first (x : SI.Front.Table (Fin K) a) :=
    within_prefix (both (s := ∅) (x := x) (y := x) (by simp [Avoids]))
      (List.prefix_append [blind (old x)] [blind (new ∅ x)])
  have step (x w s y) (he : f x = f w) (_ : Avoids s x y) (_ : Avoids s w y) :
      g x s y = g w s y :=
    congrArg enc (run_append_of_run_eq (henc _ _ (first x) (first w) he) [blind (new s y)])
  have sep (x w s y z) (ha : Avoids s x y) (hb : Avoids s w z) (he : g x s y = g w s z) :
      Avoids s w y := by
    intro k hk ek
    have eq : new s y k = old w k := by simp [new,old,hk,ek]
    obtain ⟨h₁,e₁⟩ := blind_probe (diff ha) k (.inr rfl)
    obtain ⟨h₂,e₂⟩ := blind_probe (diff hb) k (.inl eq)
    exact hc.not_distinguishable_of_run_eq (henc _ _ (both ha) (both hb) he)
      ⟨[readOne k.val (new s y k)],h₁,h₂,fun e =>
        diff hb k (eq.symm.trans (e₂.mp (e.mp (e₁.mpr rfl))).symm)⟩
  simpa using two_codes f g step sep

end IsolationMonitoring.Optimal.CC.Window.Few
