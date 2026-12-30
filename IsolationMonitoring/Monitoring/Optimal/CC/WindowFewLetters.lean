module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewProbes
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeLetters

/-!
# Values on two sides of a common row

Use the rows of the SI front checker. In session 0 each update reads the previous
row. Session 1 reads a value and then zero. A value newer than zero gives a cycle
in CC saturation. For an older value the extension satisfies SI and thus CC.

For `q*(a+2) < V`, `2*q+1 ≤ d` and `1 ≤ S`, `values_card` bounds the number
of tables by two codes of a CC checker and the
cost of selecting coordinates. It counts states on inputs in `Admissible.stale d`
with `NamesBelow S K V`. The checker must be correct on all of `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History Staleness OnlineChecker Relation SI.Front SI.Front.Rows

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

private theorem letter_eq {i j : Fin q} {v w : ℕ} (he : letter i v = letter j w) :
    i = j ∧ v = w := by
  have hq := Nat.zero_lt_of_lt i.isLt
  have h := Nat.succ.inj he
  have hi := congrArg (· % q) h
  have hv := congrArg (· / q) h
  simp [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hi
  simp [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt] at hv
  exact ⟨Fin.ext hi,hv⟩

private theorem letter_lt (i : Fin q) {v : ℕ} (hv : v < a+2) (hV : q*(a+2) < V) :
    letter i v < V := by
  have := Nat.mul_le_mul_left q hv
  rw [Nat.mul_succ] at this
  unfold letter
  omega

private theorem nodup_pack (f : Coord K q → ℕ) (k : Fin K) :
    ((pack f).map fun x => x k).Nodup := by
  rw [pack,List.map_ofFn,List.nodup_ofFn]
  exact fun _ _ he => (letter_eq he).1

private theorem pack_mem {f : Coord K q → ℕ} {k : Fin K} {v : ℕ}
    (h : v ∈ (pack f).map fun x => x k) : ∃ i, letter i (f (k,i)) = v := by
  rw [pack,List.map_ofFn] at h
  exact List.mem_ofFn.mp h

variable {x w y z : SI.Front.Table (Coord K q) a} {s : Finset (Coord K q)}

private theorem within_one (ha : Avoids s x y) (hv : q*(a+2) < V) :
    SI.Within 1 K V 1 (trace (both x s y)) := by
  apply within
  · intro k
    rw [both,List.map_append,firstRows,List.map_cons,List.nodup_append']
    refine ⟨nodup_pack _ _,List.nodup_cons.mpr ⟨?_,nodup_pack _ _⟩,?_⟩
    · intro hm
      obtain ⟨_,he⟩ := pack_mem hm
      contradiction
    · intro v hn ho
      obtain ⟨i,rfl⟩ := pack_mem hn
      rcases List.mem_cons.mp ho with he | ho
      · contradiction
      obtain ⟨j,he⟩ := pack_mem ho
      obtain ⟨rfl,he⟩ := letter_eq he
      split at he
      · rename_i hs
        exact ha _ hs (Fin.ext he)
      · exact (x _).isLt.ne he
  · intro r hr k
    rcases List.mem_append.mp hr with hn | ho
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      apply letter_lt i _ hv
      change (if (k,i) ∈ s then (y (k,i)).val else a+1) < a+2
      split <;> omega
    rcases List.mem_cons.mp ho with rfl | ho
    · exact Nat.zero_lt_of_lt hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
    exact letter_lt i ((x (k,i)).isLt.trans (Nat.lt_succ_self _)) hv

private theorem packed_get (f : Coord K q → ℕ) (k : Fin K) (i : Fin q) :
    ((pack f).map fun r => r k)[i.val]? = some (letter i (f (k,i))) := by
  rw [pack,List.map_ofFn,List.getElem?_eq_getElem (by simp)]
  simp

private theorem separate (ha : Avoids s x y) (hb : Avoids s w z) (hv : q*(a+2) < V)
    (hd : 2*q+1 ≤ d) {j : Coord K q} (hj : j ∈ s) (he : w j = y j) :
    Distinguishable .cc (Admissible.stale d)
      (trace (both x s y)) (trace (both w s z)) := by
  obtain ⟨k,i⟩ := j
  let v := letter i (y (k,i)).val
  let probe := [readProbe 1 k.val v,readProbe 1 k.val 0]
  have test {x y : SI.Front.Table (Coord K q) a} (h : Avoids s x y) (b : ℕ)
      (hget : ((both x s y).map fun r => r k)[b]? = some v) :
      Admissible.stale d (trace (both x s y) ++ probe) ∧
        (ofTrace (trace (both x s y) ++ probe) ⊨ .cc ↔ q-1 < b) := by
    obtain ⟨⟨hl,hf⟩,hn⟩ := within_one h hv
    have hl' : Admissible.updateStale d (trace (both x s y)) := ⟨hl,hf.mono (by omega)⟩
    have hlen : ((both x s y).map fun r => r k).length ≤ d := by
      simp [both,freshRows,firstRows,pack]
      omega
    apply Few.lag_probe hl' (sat_of_fresh_one _ hl.1.1 hf) (fun c hc => (hn c hc).1.ne)
      (i := q-1) (j := b)
    · rwa [versions_trace,List.take_of_length_le hlen]
    · have hq := i.isLt
      rw [versions_trace,List.take_of_length_le hlen,show q-1+1 = q by omega,both,
        List.map_append,List.getElem?_append_right (by simp [freshRows,pack])]
      simp [freshRows,pack,firstRows]
  have h₁ : ((both x s y).map fun r => r k)[i.val]? = some v := by
    rw [both,List.map_append,List.getElem?_append_left (by simp [freshRows,pack]),freshRows,
      packed_get _ k i,ite_eq_left hj]
  have h₂ : ((both w s z).map fun r => r k)[q+(i.val+1)]? = some v := by
    rw [both,List.map_append,List.getElem?_append_right (by simp [freshRows,pack]),
      show ((freshRows s z).map fun r => r k).length = q by simp [freshRows,pack],
      Nat.add_sub_cancel_left,firstRows,List.map_cons,List.getElem?_cons_succ,
      packed_get _ k i,he]
  obtain ⟨ha',ht⟩ := test ha _ h₁
  obtain ⟨hb',hu⟩ := test hb _ h₂
  exact ⟨probe,ha',hb',fun eq => (show ¬ q-1 < i.val by omega)
    (ht.mp (eq.mpr (hu.mpr (by omega))))⟩

/-- Assume `q*(a+2) < V`, `2*q+1 ≤ d` and `1 ≤ S`. Session 0 writes each row.
Session 1 reads a value and then zero. For a checker correct for CC on all of
`Admissible.stale d`, let `b` bits encode its states there with `NamesBelow S K V`.
The table count `(a+1)^(K*q)` is at most the number of pairs of codes times
`(K*q+1)^(K*q)`. -/
theorem values_card (C : OnlineChecker ℕ ℕ) (hc : C.Monitors .cc (Admissible.stale d))
    (hh : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b)
    (hv : q*(a+2) < V) (hd : 2*q+1 ≤ d) (hs : 1 ≤ S) :
    (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b := by
  obtain ⟨enc,henc⟩ := hh
  let f (x : SI.Front.Table (Coord K q) a) := enc (C.run (trace (firstRows x)))
  let g (x : SI.Front.Table (Coord K q) a) s y := enc (C.run (trace (both x s y)))
  have h₂ {x y : SI.Front.Table (Coord K q) a} {s} (ha : Avoids s x y) :
      Admissible.stale d (trace (both x s y)) ∧ NamesBelow S K V (trace (both x s y)) := by
    obtain ⟨⟨h,hf⟩,hn⟩ := within_one ha hv
    exact ⟨⟨h.1,hf.mono (by omega)⟩,hn.mono hs le_rfl le_rfl⟩
  have h₁ (x : SI.Front.Table (Coord K q) a) :
      Admissible.stale d (trace (firstRows x)) ∧ NamesBelow S K V (trace (firstRows x)) := by
    have hp (r : List (Row K)) : trace (firstRows x) <+: trace (r ++ firstRows x) := by
      induction r with
      | nil => exact List.prefix_refl _
      | cons r rs ih => exact ih.trans (List.prefix_append _ _)
    exact within_prefix (h₂ (x := x) (y := x) (s := ∅) (by simp [Avoids])) (hp _)
  have step (x w s y) (he : f x = f w) (_ : Avoids s x y) (_ : Avoids s w y) :
      g x s y = g w s y :=
    congrArg enc (Rows.append_eq C _ (henc _ _ (h₁ x) (h₁ w) he))
  have sep (x w s y z) (ha : Avoids s x y) (hb : Avoids s w z) (he : g x s y = g w s z) :
      Avoids s w y := by
    intro j hj hj'
    exact hc.not_distinguishable_of_run_eq (henc _ _ (h₂ ha) (h₂ hb) he)
      (separate ha hb hv hd hj hj')
  simpa [Coord] using two_codes f g step sep

end IsolationMonitoring.Optimal.CC.Window.Few
