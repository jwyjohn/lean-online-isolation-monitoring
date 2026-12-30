module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeLag
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeLetters

/-!
# Old and new values in a SER window

Assume `q*(a+2) < V` and `Avoids s x y`. Thus the letters of `x` and `y` differ
at each coordinate in `s`. Session 0 writes the rows of `SI.Front.Rows.both x s y`.
Each update reads the latest value of each key. The trace satisfies SER.
If `2*q+1 ≤ d`, the window holds all versions. At each level from SI to SER,
session 1 can compare a letter at a selected coordinate with zero on the same key.

The theorem `values_card` counts the possible tables for two successive codes
of reached states on `SI.Within d K V S`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Staleness OnlineChecker
open SI.Front (Table Avoids readProbe two_codes)
open SI.Front.Rows

variable {I : Level} {q a K V S d : ℕ}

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

variable {x w y z : Table (Coord K q) a} {s : Finset (Coord K q)}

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

/-- With `q*(a+2) < V` and distinct letters at the selected coordinates,
the trace of both tables belongs to `SI.Within 1 K V 1` and satisfies SER. -/
theorem sat_letters (ha : Avoids s x y) (hv : q*(a+2) < V) :
    SI.Within 1 K V 1 (trace (both x s y)) ∧ ofTrace (trace (both x s y)) ⊨ .ser := by
  have h := within_one ha hv
  exact ⟨h,sat_of_fresh_one .ser h.1.1.1.1 h.1.2⟩

private theorem packed_get (f : Coord K q → ℕ) (k : Fin K) (i : Fin q) :
    ((pack f).map fun r => r k)[i.val]? = some (letter i (f (k,i))) := by
  rw [pack,List.map_ofFn,List.getElem?_eq_getElem (by simp)]
  simp

private theorem separate_letters (hi : Level.si ≤ I) (ha : Avoids s x y) (hb : Avoids s w z)
    (hv : q*(a+2) < V) (hd : 2*q+1 ≤ d) {j : Coord K q} (hj : j ∈ s) (he : w j = y j) :
    Distinguishable I (Admissible.updateStale d)
      (trace (both x s y)) (trace (both w s z)) := by
  obtain ⟨k,i⟩ := j
  let v := letter i (y (k,i)).val
  let probe := [readProbe 1 k.val v,readProbe 1 k.val 0]
  have test {x y : Table (Coord K q) a} (h : Avoids s x y) (b : ℕ)
      (hget : ((both x s y).map fun r => r k)[b]? = some v) :
      Admissible.updateStale d (trace (both x s y) ++ probe) ∧
        (ofTrace (trace (both x s y) ++ probe) ⊨ I ↔ q-1 < b) := by
    obtain ⟨⟨⟨hl,hf⟩,hn⟩,hs⟩ := sat_letters h hv
    have hl' : Admissible.updateStale d (trace (both x s y)) := ⟨hl,hf.mono (by omega)⟩
    have hlen : ((both x s y).map fun r => r k).length ≤ d := by
      simp [both,freshRows,firstRows,pack]
      omega
    apply lag_probe hi hl' hs (fun c hc => (hn c hc).1.ne) (i := q-1) (j := b)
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

/-- Assume `q*(a+2) < V`, `2*q+1 ≤ d` and `1 ≤ S`. At each level from SI to SER,
each code of the states on `SI.Within d K V S` of a checker correct on all of
`Admissible.updateStale d` satisfies this bound on the number of tables. -/
theorem values_card (hi : Level.si ≤ I) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors I (Admissible.updateStale d))
    {b : ℕ} (hh : C.UsesBits (SI.Within d K V S) b)
    (hv : q*(a+2) < V) (hd : 2*q+1 ≤ d) (hs : 1 ≤ S) :
    (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b := by
  obtain ⟨enc,henc⟩ := hh
  let f (x : Table (Coord K q) a) := enc (C.run (trace (firstRows x)))
  let g (x : Table (Coord K q) a) s y := enc (C.run (trace (both x s y)))
  have h₂ {x y : Table (Coord K q) a} {s} (ha : Avoids s x y) :
      SI.Within d K V S (trace (both x s y)) := by
    obtain ⟨⟨h,hf⟩,hn⟩ := within_one ha hv
    exact ⟨⟨h,hf.mono (by omega)⟩,hn.mono hs le_rfl le_rfl⟩
  have h₁ (x : Table (Coord K q) a) : SI.Within d K V S (trace (firstRows x)) := by
    have hp (r : List (Row K)) : trace (firstRows x) <+: trace (r ++ firstRows x) := by
      induction r with
      | nil => exact List.prefix_refl _
      | cons r rs ih => exact ih.trans (List.prefix_append _ _)
    have h := hp (freshRows ∅ x)
    obtain ⟨ha,hn⟩ := h₂ (x := x) (y := x) (s := ∅) (by simp [Avoids])
    exact ⟨ha.of_prefix h,hn.of_prefix h⟩
  have step (x w s y) (he : f x = f w) (_ : Avoids s x y) (_ : Avoids s w y) :
      g x s y = g w s y :=
    congrArg enc (append_eq C _ (henc _ _ (h₁ x) (h₁ w) he))
  have sep (x w s y z) (ha : Avoids s x y) (hb : Avoids s w z) (he : g x s y = g w s z) :
      Avoids s w y := by
    intro j hj hj'
    exact hc.not_distinguishable_of_run_eq (henc _ _ (h₂ ha) (h₂ hb) he)
      (separate_letters hi ha hb hv hd hj hj')
  simpa [Coord] using two_codes f g step sep

end IsolationMonitoring.Optimal.SER.Window
