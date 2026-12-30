module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeRows
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeProjection
public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import Mathlib.Data.List.OfFn

/-!
# Old and new values in one window

Each key has `q` old values, then zero, then `q` new values. Reserve a separate
alphabet for each row. The new entry at a selected coordinate differs from its
old entry. At the other coordinates use a reserved letter. The selected coordinates
and the new table determine the updates after zero.

`values_card` applies the count for two successive codes. It bounds the number of
tables in terms of the bits on `SI.Within d K V S` of any checker correct for SI on
`Admissible.updateStale d`. Assume `1 ≤ S`, `2*q+1 ≤ d` and `q*(a+2) < V`.
The inputs use session 0. The probes use session 1.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Optimal OnlineChecker
open IsolationMonitoring.Projection (Table Avoids two_codes)

variable {q a K V S d : ℕ} {I : Level}

namespace Rows

/-- The coordinates of a table of values. -/
abbrev Coord (K q : ℕ) := Fin K × Fin q

/-- Encode a row index and a letter as a positive value. -/
def letter (i : Fin q) (v : ℕ) := i.val + q*v + 1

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

/-- The rows in order of increasing lag within a table. -/
def pack (f : Coord K q → ℕ) : List (Row K) :=
  List.ofFn fun i : Fin q => fun k => letter i (f (k,i))

/-- The initial input ends with a row of zeros. -/
def firstRows (x : Table (Coord K q) a) : List (Row K) :=
  (fun _ => 0) :: pack (fun j => (x j).val)

/-- Select new letters at the specified coordinates. Use a reserved letter elsewhere. -/
def freshRows (s : Finset (Coord K q)) (y : Table (Coord K q) a) : List (Row K) :=
  pack fun j => if j ∈ s then (y j).val else a+1

/-- All rows in order from newest to oldest. -/
def both (x : Table (Coord K q) a) (s : Finset (Coord K q)) (y : Table (Coord K q) a) :=
  freshRows s y ++ firstRows x

private theorem nodup_pack (f : Coord K q → ℕ) (k : Fin K) :
    ((pack f).map fun x => x k).Nodup := by
  rw [pack,List.map_ofFn,List.nodup_ofFn]
  exact fun _ _ he => (letter_eq he).1

private theorem pack_mem {f : Coord K q → ℕ} {k : Fin K} {v : ℕ}
    (h : v ∈ (pack f).map fun x => x k) : ∃ i, letter i (f (k,i)) = v := by
  rw [pack,List.map_ofFn] at h
  exact List.mem_ofFn.mp h

variable {x w y z : Table (Coord K q) a} {s : Finset (Coord K q)}

/-- With distinct letters at each selected coordinate and `q*(a+2) < V`, both
tables together satisfy the depth one promise and the name limits in one session. -/
theorem within_one (ha : Avoids s x y) (hv : q*(a+2) < V) :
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

private theorem within_both (ha : Avoids s x y) (hv : q*(a+2) < V) (hs : 1 ≤ S)
    (hd : 1 ≤ d) : SI.Within d K V S (trace (both x s y)) := by
  obtain ⟨⟨h,hf⟩,hn⟩ := within_one ha hv
  exact ⟨⟨h,hf.mono hd⟩,hn.mono hs le_rfl le_rfl⟩

private theorem within_first (x : Table (Coord K q) a) (hv : q*(a+2) < V) (hs : 1 ≤ S)
    (hd : 1 ≤ d) : SI.Within d K V S (trace (firstRows x)) := by
  have hp (r : List (Row K)) : trace (firstRows x) <+: trace (r ++ firstRows x) := by
    induction r with
    | nil => exact List.prefix_refl _
    | cons r rs ih => exact ih.trans (List.prefix_append _ _)
  have h := hp (freshRows ∅ x)
  exact (within_both (x := x) (y := x) (s := ∅)
    (by simp [Avoids]) hv hs hd).of_prefix h

private theorem packed_get (f : Coord K q → ℕ) (k : Fin K) (i : Fin q) :
    ((pack f).map fun r => r k)[i.val]? = some (letter i (f (k,i))) := by
  rw [pack,List.map_ofFn,List.getElem?_eq_getElem (by simp)]
  simp

/-- After a serializable input in `updateStale d` that leaves session 1 unused,
two reads there at lags `j` and `i+1` are admissible and satisfy `I` exactly if `i < j`. -/
def LagTest (I : Level) (d : ℕ) : Prop :=
  ∀ {l : List (Arrival ℕ ℕ)} {i j k v b : ℕ},
    Admissible.updateStale d l → ofTrace l ⊨ .ser → (∀ c ∈ l, c.sid ≠ 1) →
    ((versions l k).take d)[j]? = some b → ((versions l k).take d)[i+1]? = some v →
    let w := [OnlineChecker.Probe.readProbe 1 k b, OnlineChecker.Probe.readProbe 1 k v]
    Admissible.updateStale d (l ++ w) ∧ (ofTrace (l ++ w) ⊨ I ↔ i < j)

private theorem separate (lag : LagTest I d)
    (ha : Avoids s x y) (hb : Avoids s w z) (hv : q*(a+2) < V)
    (hd : 2*q+1 ≤ d) {j : Coord K q} (hj : j ∈ s) (he : w j = y j) :
    Distinguishable I (Admissible.updateStale d)
      (trace (both x s y)) (trace (both w s z)) := by
  obtain ⟨k,i⟩ := j
  let v := letter i (y (k,i)).val
  let probe := [OnlineChecker.Probe.readProbe 1 k.val v,
    OnlineChecker.Probe.readProbe 1 k.val 0]
  have test {x y : Table (Coord K q) a} (h : Avoids s x y) (b : ℕ)
      (hget : ((both x s y).map fun r => r k)[b]? = some v) :
      Admissible.updateStale d (trace (both x s y) ++ probe) ∧
        (ofTrace (trace (both x s y) ++ probe) ⊨ I ↔ q-1 < b) := by
    obtain ⟨⟨hl,hf⟩,hn⟩ := within_one h hv
    have hl' : Admissible.updateStale d (trace (both x s y)) := ⟨hl,hf.mono (by omega)⟩
    have hlen : ((both x s y).map fun r => r k).length ≤ d := by
      simp [both,freshRows,firstRows,pack]
      omega
    apply lag hl' (sat_of_fresh_one _ hl.1.1 hf) (fun c hc => (hn c hc).1.ne)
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

/-- Assume the lag test for level `I`, `q*(a+2) < V`, `2*q+1 ≤ d` and `1 ≤ S`.
Each code on `SI.Within d K V S` of a checker correct for `I` on `updateStale d`
gives this bound on the number of tables. -/
theorem bound (lag : LagTest I d) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors I (Admissible.updateStale d))
    {b : ℕ} (hh : C.UsesBits (SI.Within d K V S) b)
    (hv : q*(a+2) < V) (hd : 2*q+1 ≤ d) (hs : 1 ≤ S) :
    (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b := by
  obtain ⟨enc,henc⟩ := hh
  let f (x : Table (Coord K q) a) := enc (C.run (trace (firstRows x)))
  let g (x : Table (Coord K q) a) s y := enc (C.run (trace (both x s y)))
  have h₁ := within_first (K := K) (a := a) (q := q) (d := d) (V := V) (S := S)
  have h₂ {x y : Table (Coord K q) a} {s} (ha : Avoids s x y) :=
    within_both ha hv hs (show 1 ≤ d by omega)
  have step (x w s y) (he : f x = f w) (_ : Avoids s x y) (_ : Avoids s w y) :
      g x s y = g w s y := by
    exact congrArg enc (append_eq C _ (henc _ _ (h₁ x hv hs (by omega))
      (h₁ w hv hs (by omega)) he))
  have sep (x w s y z) (ha : Avoids s x y) (hb : Avoids s w z) (he : g x s y = g w s z) :
      Avoids s w y := by
    intro j hj hj'
    exact hc.not_distinguishable_of_run_eq (henc _ _ (h₂ ha) (h₂ hb) he)
      (separate lag ha hb hv hd hj hj')
  simpa [Coord] using two_codes f g step sep

end Rows

/-- With at least one session, at least `2*q+1` window positions and more than `q*(a+2)`
values, each checker correct for SI on `Admissible.updateStale d` satisfies this
count for each code of its states on `SI.Within d K V S`. -/
theorem values_card (C : OnlineChecker ℕ ℕ) (hc : C.Monitors .si (Admissible.updateStale d))
    {b : ℕ} (hh : C.UsesBits (SI.Within d K V S) b)
    (hv : q*(a+2) < V) (hd : 2*q+1 ≤ d) (hs : 1 ≤ S) :
    (a+1)^(K*q) ≤ (2^b * (K*q+1)^(K*q)) * 2^b :=
  Rows.bound (fun h sat => lag_probe h (sat.mono (Level.le_ser .si))) C hc hh hv hd hs

end IsolationMonitoring.SI.Front
