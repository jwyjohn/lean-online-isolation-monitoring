module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCorrect
public import IsolationMonitoring.Monitoring.Optimal.Size

/-!
# A finite code for the SI front checker

The inputs have no blind overwrite and arrival staleness at most `d`. The names are below
the bounds `S`, `K` and `V`. For positive `S`, there is no limit on the number of arrivals.

* `Fits` gives the bounds of the keys, indices and entries in a state.
* `fits_run` gives these bounds for each state that the checker reaches before a violation.
* `Code` uses one cell per key and lag for the window, and one cell per role and key
  for the minimum lags. The code `none` records a violation.
* `encode_inj` shows that the code determines the state.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Optimal

variable {d K V S k i v : ℕ} {l : List (Arrival ℕ ℕ)} {σ τ : Core ℕ ℕ}
  {r : Role ℕ} {w : TxnId}

/-- A session, a version with a lag below `d`, or a reader group. -/
abbrev Index (d K S : ℕ) := Fin S ⊕ (Fin K × Fin d) ⊕ Fin K

/-- The role at the given index. -/
def role : Index d K S → Role ℕ
  | .inl s => .last s
  | .inr (.inl (u, j)) => .version u j
  | .inr (.inr u) => .readers u

/-- All entries of both tables are within the bounds. -/
structure Fits (d K V S : ℕ) (σ : Core ℕ ℕ) : Prop where
  /-- Each value is in a cell of the window. -/
  window : ∀ {k i v}, (σ.window k)[i]? = some v → k < K ∧ i < d ∧ v < V
  /-- Each stored lag is below `d - 1`. The key and role have indices in the code. -/
  front : ∀ {r k i}, σ.front r k = some i →
    k < K ∧ i < d - 1 ∧ ∃ u : Index d K S, role u = r

/-- The key and value of each version satisfy the name limits of the input. -/
theorem version_bounds (hn : NamesBelow S K V l) (hv : v ∈ versions l k) : k < K ∧ v < V := by
  obtain ⟨a, ha, hw⟩ := mem_versions.mp hv
  exact hn.of_lastWrite ha hw

/-- A key with a writer is below the key limit. -/
theorem Writer.key (hn : NamesBelow S K V l) (hw : Writer l k i w) : k < K := by
  obtain ⟨_, hv, _⟩ := hw
  exact (version_bounds hn (List.mem_of_getElem? hv)).1

/-- With bounded names, each valid role with a nonempty group has an index in the code. -/
theorem Group.index (hn : NamesBelow S K V l) (hr : r.valid d = true) (hg : Group l r w) :
    ∃ u : Index d K S, role u = r := by
  cases r with
  | last s =>
    obtain ⟨a, ha, he, _⟩ := exists_arrival_of_mem_ofTrace hg.1
    have hs : s < S := by rw [← hg.2, ← he]; exact (hn a ha).1
    exact ⟨.inl ⟨s, hs⟩, rfl⟩
  | version k i =>
    have hi : i < d := of_decide_eq_true hr
    exact ⟨.inr (.inl (⟨k, Writer.key hn hg⟩, ⟨i, hi⟩)), rfl⟩
  | readers k =>
    obtain hw | ⟨_, _, hw, _⟩ := hg <;> exact ⟨.inr (.inr ⟨k, hw.key hn⟩), rfl⟩

/-- Each stored lag has a valid role. The lag is below `d - 1`.
The window contains the next older entry. -/
theorem stored {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}
    {σ : Core κ ν} {r : Role κ} {k : κ} (hs : (checker κ ν d).run l = some σ)
    (he : σ.front r k = some i) :
    r.valid d = true ∧ i < d - 1 ∧ i + 1 < (σ.window k).length := by
  cases l using List.reverseRecOn with
  | nil =>
    obtain rfl : Core.empty = σ := Option.some.inj hs
    cases he
  | append_singleton l a =>
    rw [OnlineChecker.run_concat] at hs
    cases h : (checker κ ν d).run l with
    | none => rw [h] at hs; cases hs
    | some τ =>
      rw [h] at hs
      change τ.step d a = some σ at hs
      rw [Core.step] at hs
      split at hs
      · cases hs
      obtain rfl := Option.some.inj hs
      simp only [Core.front_update, Core.nextFront, Core.window_update] at he ⊢
      split at he
      · rename_i hr
        have hp := List.find?_some he
        rw [Bool.and_eq_true, decide_eq_true_eq] at hp
        exact ⟨hr, List.mem_range.mp (List.mem_of_find?_eq_some he), hp.1⟩
      · cases he

/-- On inputs without a blind overwrite, with staleness at most `d` and bounded names,
each state before a violation uses only the names and lags in the code. -/
theorem fits_run (ha : Admissible.noBlindOverwrite l) (hf : Fresh d l)
    (hn : NamesBelow S K V l) (hs : (checker ℕ ℕ d).run l = some σ) : Fits d K V S σ := by
  have h := run_spec ha hf
  rw [hs] at h
  change Inv d l σ at h
  constructor
  · intro k i v he
    rw [h.window] at he
    obtain ⟨hi, he⟩ := get_version he
    obtain ⟨hk, hv⟩ := version_bounds hn (List.mem_of_getElem? he)
    exact ⟨hk, hi, hv⟩
  · intro r k i he
    obtain ⟨hr, hi, hi'⟩ := stored hs he
    rw [h.window] at hi'
    have hv := hi'
    rw [List.length_take] at hv
    obtain ⟨w, hw⟩ := writer_of_get (k := k) (l := l) (i := i)
      (List.getElem?_eq_getElem (by omega))
    have hp := (h.covers hw hi' hr).mp (by simp [Core.covers, he])
    obtain ⟨_, _, hg⟩ := hp
    exact ⟨hw.key hn, hi, hg.index hn hr⟩

/-- A finite array for each table. A violation has code `none`. -/
abbrev Code (d K V S : ℕ) := Option ((Fin K × Fin d → Option (Fin V)) ×
  (Index d K S × Fin K → Option (Fin (d - 1))))

/-- Restrict an entry to values below `n`. -/
def entry (n : ℕ) (o : Option ℕ) : Option (Fin n) :=
  o.bind fun b => if h : b < n then some ⟨b, h⟩ else none

/-- If two entries have equal codes and the first has a value below the limit,
the second has the same value. -/
theorem entry_eq {n : ℕ} {o o' : Option ℕ} (he : entry n o = entry n o') (ho : o = some v)
    (hv : v < n) : o' = some v := by
  simp only [entry, ho, Option.bind_some, dite_eq_left hv] at he
  obtain ⟨b, hb, he'⟩ := Option.bind_eq_some_iff.mp he.symm
  split at he'
  · cases he'
    exact hb
  · cases he'

/-- Encode the windows and minimum lags in two finite arrays. -/
def encode (d K V S : ℕ) (o : Option (Core ℕ ℕ)) : Code d K V S :=
  o.map fun σ => (fun p => entry V ((σ.window p.1)[p.2.val]?),
    fun p => entry (d - 1) (σ.front (role p.1) p.2))

/-- If the first state fits and the codes agree, the second state contains each
window entry and lag of the first state. -/
theorem Fits.entries (h : Fits d K V S σ) (he : encode d K V S (some σ) =
    encode d K V S (some τ)) :
    (∀ k i v : ℕ, (σ.window k)[i]? = some v → (τ.window k)[i]? = some v) ∧
    (∀ r k i, σ.front r k = some i → τ.front r k = some i) := by
  obtain ⟨hw, hf⟩ := Prod.mk.inj (Option.some.inj he)
  constructor
  · intro k i v hv
    obtain ⟨hk, hi, hv'⟩ := h.window hv
    exact entry_eq (congrFun hw (⟨k, hk⟩, ⟨i, hi⟩)) hv hv'
  · intro r k i hi
    obtain ⟨hk, hi', u, rfl⟩ := h.front hi
    exact entry_eq (congrFun hf (u, ⟨k, hk⟩)) hi hi'

/-- Equal codes of states within the bounds imply equal states. -/
theorem encode_inj (h : Fits d K V S σ) (h' : Fits d K V S τ)
    (he : encode d K V S (some σ) = encode d K V S (some τ)) : σ = τ := by
  obtain ⟨hw, hf⟩ := h.entries he
  obtain ⟨hw', hf'⟩ := h'.entries he.symm
  have ew : σ.window = τ.window := funext fun k => List.ext_getElem? fun i =>
    Option.ext fun v => ⟨hw k i v, hw' k i v⟩
  have ef : σ.front = τ.front := funext fun r => funext fun k =>
    Option.ext fun i => ⟨hf r k i, hf' r k i⟩
  exact Core.ext ew ef

end IsolationMonitoring.SI.Front
