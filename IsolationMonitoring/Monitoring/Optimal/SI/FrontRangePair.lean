module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontBits
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# A window of two values

For two distinct values store a bit position at which they differ and the bit
of the newer value. For a single value store only the length. On inputs in
`Admissible.updateStale 2`, each external read names a value in the window.
The stored bit determines its lag for a full window. Before an update of a
nonempty window, a successful transaction reads the newest value. This supplies
the value that stays in the window.

`Pair.pack` replaces the values in the front checker by this information.
`Pair.restore` puts the values of the reads back at their lags for one step.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front.Pair

open History Staleness

variable {x y v k i : ℕ} {vs ws : List ℕ} {l : List (Arrival ℕ ℕ)}
  {a : Arrival ℕ ℕ} {σ : Core ℕ ℕ}

/-- Return the first bit position at which the values differ, or zero if they agree. -/
def bit (x y : ℕ) : ℕ :=
  ((List.range (Nat.clog 2 (max x y+1))).find? fun p => x.testBit p != y.testBit p).getD 0

private theorem different (h : x ≠ y) : x.testBit (bit x y) ≠ y.testBit (bit x y) := by
  have hm := Nat.le_pow_clog Nat.one_lt_two (max x y+1)
  obtain ⟨p,hp,he,_⟩ := exists_first_testBit_ne (show x < 2^Nat.clog 2 (max x y+1) by omega)
    (by omega) h
  unfold bit
  cases e : (List.range (Nat.clog 2 (max x y+1))).find? (fun p => x.testBit p != y.testBit p) with
  | none =>
    have := List.find?_eq_none.mp e p (List.mem_range.mpr hp)
    simp [he] at this
  | some q => simpa using List.find?_some e

/-- For values below `V`, the stored bit position is at most `Nat.clog 2 V`. -/
theorem bit_le {V : ℕ} (hx : x < V) (hy : y < V) : bit x y ≤ Nat.clog 2 V := by
  unfold bit
  cases e : (List.range (Nat.clog 2 (max x y+1))).find? (fun p => x.testBit p != y.testBit p) with
  | none => exact Nat.zero_le _
  | some q =>
    exact (List.mem_range.mp (List.mem_of_find?_eq_some e)).le.trans
      (Nat.clog_mono_right _ (by omega))

/-- Use the empty list for no value and `[0]` for one value. For at least two values,
use the bit index for the first two and the bit of the first. -/
def tag : List ℕ → List ℕ
  | [] => []
  | [_] => [0]
  | x :: y :: _ => [bit x y,(x.testBit (bit x y)).toNat]

/-- Select a matching read. An unused position receives a number above all reads. -/
def select (vs : List ℕ) (f : ℕ → Bool) := (vs.find? f).getD (vs.sum+1)

private theorem select_eq (f : ℕ → Bool) (hv : v ∈ vs) (hx : f x = true)
    (hu : ∀ b ∈ vs, f b = true → b = x) : select vs f = v ↔ x = v := by
  unfold select
  cases he : vs.find? f with
  | none =>
    have hn := List.find?_eq_none.mp he v hv
    have := List.le_sum_of_mem hv
    exact iff_of_false (show vs.sum+1 ≠ v by omega) (by rintro rfl; simp [hx] at hn)
  | some b =>
    obtain rfl := hu b (List.mem_of_find?_eq_some he) (List.find?_some he)
    rfl

/-- Restore the values used in the arrival. The other positions are temporary. -/
def fill (vs : List ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => [select vs (fun _ => true)]
  | p :: b :: _ => [select vs (fun x => decide ((x.testBit p).toNat = b)),
    select vs (fun x => decide ((x.testBit p).toNat ≠ b))]

private theorem fill_eq (hn : ws.Nodup) (hl : ws.length ≤ 2)
    (h : ∀ b ∈ vs, b ∈ ws) (hv : v ∈ vs) (hi : i < 2) :
    (fill vs (tag ws))[i]? = some v ↔ ws[i]? = some v := by
  rcases ws with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · exact (List.not_mem_nil (h v hv)).elim
  · have he := select_eq (fun _ => true) hv (x := x) rfl
      (fun b hb _ => List.mem_singleton.mp (h b hb))
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> simp [fill,tag,he]
  · simp only [List.length_cons] at hl
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hne := different (show x ≠ y by simpa using hn)
    let p := bit x y
    have hd : (y.testBit p).toNat ≠ (x.testBit p).toNat := by
      change x.testBit p ≠ y.testBit p at hne
      cases hx : x.testBit p <;> cases hy : y.testBit p <;> simp_all
    have hx := select_eq (fun b => decide ((b.testBit p).toNat = (x.testBit p).toNat))
      hv (x := x) (by simp) (by
        intro b hb
        rcases List.mem_cons.mp (h b hb) with rfl | hb'
        · simp
        obtain rfl := List.mem_singleton.mp hb'
        simp [hd])
    have hy := select_eq (fun b => decide ((b.testBit p).toNat ≠ (x.testBit p).toNat))
      hv (x := y) (by simp [hd]) (by
        intro b hb
        rcases List.mem_cons.mp (h b hb) with rfl | hb'
        · simp
        exact fun _ => List.mem_singleton.mp hb')
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact (Option.some.injEq _ _).to_iff.trans (hx.trans (Option.some.injEq _ _).to_iff.symm)
    · exact (Option.some.injEq _ _).to_iff.trans (hy.trans (Option.some.injEq _ _).to_iff.symm)

/-- Change each nonempty window. Keep the lag table. -/
def replace (σ : Core ℕ ℕ) (f : ℕ → List ℕ → List ℕ) : Core ℕ ℕ :=
  ⟨Core.table σ.windows.keys fun k =>
    match f k (σ.window k) with
    | [] => none
    | v :: vs => some (v,vs),σ.lags⟩

/-- At a key where the function preserves an empty window, the new window is
the result of that function. -/
theorem window_replace {f : ℕ → List ℕ → List ℕ} (h : σ.window k = [] → f k [] = []) :
    (replace σ f).window k = f k (σ.window k) := by
  simp only [replace,Core.window,Core.lookup_table,Finmap.mem_keys]
  by_cases hk : k ∈ σ.windows
  · rw [ite_eq_left hk]
    generalize f k _ = z
    cases z <;> rfl
  · have he := Finmap.lookup_eq_none.mpr hk
    have hw : σ.window k = [] := by simp [Core.window,he]
    simp [hk,he,h hw]

/-- Keep the lags and record the tags of the windows. -/
def pack (σ : Core ℕ ℕ) := replace σ (fun _ => tag)

/-- All values that the arrival reads externally on the key. -/
def values (a : Arrival ℕ ℕ) (k : ℕ) : List ℕ :=
  (a.txn.extReads.filter fun p => p.1 = k).map Prod.snd

/-- Prepare a state for the ordinary front step. -/
def restore (σ : Core ℕ ℕ) (a : Arrival ℕ ℕ) := replace σ fun k => fill (values a k)

/-- Each packed window is the tag of the original window. -/
theorem window_pack (σ : Core ℕ ℕ) (k : ℕ) : (pack σ).window k = tag (σ.window k) :=
  window_replace (fun _ => rfl)

/-- The restored window contains the selected representatives. -/
theorem window_restore (σ : Core ℕ ℕ) (a : Arrival ℕ ℕ) (k : ℕ) :
    (restore (pack σ) a).window k = fill (values a k) (tag (σ.window k)) := by
  rw [restore,window_replace (fun _ => rfl),window_pack]

private theorem mem_values : v ∈ values a k ↔ (k,v) ∈ a.txn.extReads := by
  simp [values]

/-- Under the invariant, an extension in `Admissible.updateStale 2` finds each
external read at the same positions below two after restoration. -/
theorem restore_get (h : Inv 2 l σ) (ha : Admissible.noBlindOverwrite (l ++ [a]))
    (hf : Fresh 2 (l ++ [a])) (hv : (k,v) ∈ a.txn.extReads) (hi : i < 2) :
    ((restore (pack σ) a).window k)[i]? = some v ↔ (σ.window k)[i]? = some v := by
  rw [window_restore,h.window]
  have hd := (Admissible.noBlindOverwrite_concat_iff.mp ha).1.writerFirst.1
  exact fill_eq (versions_nodup hd k).take (by simp)
    (fun b hb => (fresh_concat.mp hf).2 (k,b) (mem_values.mp hb)) (mem_values.mpr hv) hi

/-- Under the invariant, an extension in `Admissible.updateStale 2` gives the
same list of keys and lags after restoration. -/
theorem restore_reads (h : Inv 2 l σ) (ha : Admissible.noBlindOverwrite (l ++ [a]))
    (hf : Fresh 2 (l ++ [a])) : (restore (pack σ) a).reads 2 a = σ.reads 2 a := by
  unfold Core.reads
  congr 1
  refine List.filter_congr fun ⟨⟨k,v⟩,i⟩ hm => ?_
  obtain ⟨hv,hi⟩ := List.mem_product.mp hm
  exact decide_eq_decide.mpr (restore_get h ha hf hv (List.mem_range.mp hi))

end IsolationMonitoring.SI.Front.Pair
