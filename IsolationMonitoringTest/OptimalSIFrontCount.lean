module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# State counts for the SI front checker

Use as many values as window cells on each key. The window then contains every
version of that key. Enumerate external read sets and final writes from these windows.
Compare states by equality of the two finite maps. Count the rejection state once.
With one key and two sessions, four inputs admit the same continuations.
Their four states give a lower bound of two bits on the whole bounded class for SI and SER.
For four keys and three rounds, test the probe for each of the eight choices between
the two groups of keys.
-/

namespace IsolationMonitoring.OptimalSIFrontCount

open SI.Front

/-- All subsets of a list of distinct values, in the order of the list. -/
def subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | v :: vs =>
    let xs := subsets vs
    xs ++ xs.map (v :: ·)

/-- Read a subset of the versions of the key. A write needs a fresh value and a read
of this key if it already has a version. -/
def actions (σ : Core ℕ ℕ) (d k : ℕ) : List (List (Op ℕ ℕ)) :=
  let w := σ.window k
  (subsets w).flatMap fun r =>
    let ops := r.map (Op.read k)
    if !w.isEmpty && r.isEmpty then [ops]
    else ops :: ((List.range d).filter fun v => !w.contains v).map fun v =>
      ops ++ [.write k v]

/-- Enumerate all combinations on the keys and all choices of a session. -/
def arrivals (σ : Core ℕ ℕ) (d K S : ℕ) : List (Arrival ℕ ℕ) :=
  let txns := (List.range K).foldl (fun ts k =>
    ts.flatMap fun t => (actions σ d k).map (t ++ ·)) [[]]
  (List.range S).flatMap fun s => txns.map fun ops => ⟨s, ⟨ops⟩⟩

/-- Close the set of states under the step. Return no count if the fuel runs out. -/
def count (d K S fuel : ℕ) : Option ℕ := Id.run do
  let c := checker ℕ ℕ d
  let mut states := #[c.init]
  for i in [:fuel] do
    if i == states.size then return some i
    let some σ := states[i]? |>.join | continue
    for a in arrivals σ d K S do
      let t := c.step (some σ) a
      if !states.contains t then states := states.push t
  return none

#guard count 2 1 4 35 = some 34
#guard count 3 1 2 54 = some 53
#guard count 2 2 2 311 = some 310

#guard sessionBits 256 16 = 32
#guard sessionRate 256 16 = 16

/-! ### Four states in one class of admissible continuations -/

open History Staleness Admissible OnlineChecker

/-- An admissible input with the same version lists permits the same extension. -/
theorem append_of_versions {d : ℕ} {l r : List (Arrival ℕ ℕ)} (hr : updateStale d r)
    (he : ∀ k, versions l k = versions r k) (w : List (Arrival ℕ ℕ))
    (h : updateStale d (l ++ w)) : updateStale d (r ++ w) := by
  induction w generalizing l r with
  | nil => simpa using hr
  | cons a w ih =>
    rw [List.append_cons] at h ⊢
    have ha := h.of_prefix (List.prefix_append (l ++ [a]) w)
    refine ih ?_ (fun k => by rw [versions_concat, versions_concat, he]) h
    have old (b : Arrival ℕ ℕ) (hb : b ∈ r) (k v : ℕ) (hw : b.txn.lastWrite k = some v) :
        ∃ c ∈ l, c.txn.lastWrite k = some v := by
      rw [← mem_versions, he]
      exact mem_versions.mpr ⟨b, hb, hw⟩
    have hf : Fresh d (r ++ [a]) := by
      refine fresh_concat.mpr ⟨hr.2, fun p hp => ?_⟩
      rw [← he]
      exact (fresh_concat.mp ha.2).2 p hp
    refine ⟨noBlindOverwrite_concat_iff.mpr ⟨hr.1, hf.writerFirst ?_ ?_, ?_⟩, hf⟩
    · refine differentiated_ofTrace_concat_iff.mpr ⟨hr.1.1.1, fun b hb k v hw => ?_⟩
      obtain ⟨c, hc, hw'⟩ := old b hb k v hw
      exact (differentiated_ofTrace_concat_iff.mp ha.1.1.1).2 c hc k v hw'
    · exact intConsistent_ofTrace_concat_iff.mpr
        ⟨hr.1.1.2.1, (intConsistent_ofTrace_concat_iff.mp ha.1.1.2.1).2⟩
    · intro k hk
      refine (ha.1.2 l a (List.prefix_refl _) k hk).imp_right fun hn b hb hw => ?_
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
      obtain ⟨c, hc, hw'⟩ := old b hb k v hv
      exact hn c hc (Txn.writes_of_lastWrite hw')

/-- In the first three inputs, session 0, session 1 or both sessions see the new version.
In the fourth input, session 0 writes the new version. Its next transaction
reads the old version. Both checkers reject. -/
def four (i : Fin 4) : List (Arrival ℕ ℕ) :=
  let s := if i = 1 then 1 else 0
  [⟨0, ⟨[.write 0 0]⟩⟩, updateProbe s 0 0 1,
    readProbe (if i = 2 then 1 else s) 0 (if i = 3 then 0 else 1)]

example : NeedsBits .si (updateStale 2) (SI.Within 2 1 2 2) 2 ∧
    NeedsBits .ser (updateStale 2) (SI.Within 2 1 2 2) 2 := by
  have hw : ∀ i, SI.Within 2 1 2 2 (four i) := by decide +kernel
  have hQ : ∀ l ∈ Set.range four, SI.Within 2 1 2 2 l := by
    rintro _ ⟨i, rfl⟩
    exact hw i
  have hs : ∀ l ∈ Set.range four, SameFutures (updateStale 2) (four 0) l := by
    rintro _ ⟨i, rfl⟩ w
    have he : ∀ k, versions (four 0) k = versions (four i) k := fun _ => rfl
    exact ⟨append_of_versions (hw i).1 he w, append_of_versions (hw 0).1 (fun k => (he k).symm) w⟩
  have hc (C : OnlineChecker ℕ ℕ) (hi : ∀ i j, C.run (four i) = C.run (four j) → i = j) :
      (C.run '' Set.range four).ncard = 4 := by
    rw [← Set.range_comp', Set.ncard_range_of_injective (fun i j => hi i j),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsi := needsBits_sameFutures hQ hs
  have hser := Optimal.SER.Window.needsBits_sameFutures hQ hs
  have he : Nat.clog 2 4 = 2 := by decide
  rw [hc (checker ℕ ℕ 2) (by decide +kernel), he] at hsi
  rw [hc (Optimal.SER.Window.checker 2) (by decide +kernel), he] at hser
  exact ⟨hsi, hser⟩

/-! ### Choices between two groups of keys -/

/-- In the first update round choose the diagonal. In the second choose the other pairs. -/
def alternating : Choices 3 2 :=
  fun t i j => decide ((t.val = 0) ↔ i = j)

/-- Check that each probe is admissible and that the checker reports the corresponding bit. -/
def testsChoice (t i j : Fin 2) : Bool :=
  let l := rounds alternating 3 ++ roundProbe (d := 3) t i j
  decide (Admissible.updateStale 3 l) && ((checker ℕ ℕ 3).verdictAfter l != alternating t i j)

#guard decide (SI.Within 3 4 3 4 (rounds alternating 3))
#guard (checker ℕ ℕ 3).verdictAfter (rounds alternating 3)
#guard (List.finRange 2).all fun t => (List.finRange 2).all fun i =>
  (List.finRange 2).all fun j => testsChoice t i j
#guard sourceRank (d := 3) (K := 4) (rounds alternating 3) 2 (0,1) <
  sourceRank (d := 3) (K := 4) (rounds alternating 3) 2 (1,1)

end IsolationMonitoring.OptimalSIFrontCount
