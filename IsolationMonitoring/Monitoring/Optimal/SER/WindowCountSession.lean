module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountGraph
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCorrect
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountSession
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCorrect

/-!
# One order per key for SER session columns

Assume that the SER window checker accepts `l` in `SI.Within d K V S`.
The expanded history is differentiated and satisfies `SI.Front.Chains (expand l)`.
A source is a writer with a parent in the window. For each key, order sources by
the first writer of that key they reach. Sources that reach no such writer come
last. The order can have ties.

The theorem `feeds_expand_iff` identifies the paths in the rank table of the
expansion with paths in the original SER graph. The same table serves all sessions.
The theorem `session_code` gives one code per session. An empty column needs no
source. Otherwise the code gives one source, one key and a set of keys. Use a weak
rank comparison on the one key and strict comparisons on the keys in the set.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Staleness Relation Admissible
open SI.Front (Writer Feeds Seen writer_of_get SessionCode sourceRank receives)

variable {d K V S k i : ℕ} {l : List (Arrival ℕ ℕ)} {σ : State} {c : Core} {w : TxnId}

private theorem writer_expand (hl : updateStale d l) (hw : Writer l k i w) :
    Writer (expand l) k i (first w) := by
  obtain ⟨v, hv, hw⟩ := hw
  exact ⟨v, by rwa [versions_expand], writer_first hl hw⟩

/-- Assume `updateStale d l` and no fork. Let `w` occur in the expanded history.
A source feeds `w` exactly when its parent remains in the window and its writer
reaches `base w` in the original SER graph. -/
theorem feeds_expand_iff (hl : updateStale d l) (hf : (ofTrace l).toAbs.NoFork)
    (hw : w ∈ ofTrace (expand l)) (x : SI.Front.Source d K) :
    Feeds (expand l) x w ↔ x.2.val + 1 < ((versions l x.1.val).take d).length ∧
      ∃ t, Writer l x.1.val x.2.val t ∧ ReflTransGen (ofTrace l).toAbs.serGraph t (base w) := by
  rw [Feeds, versions_expand]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u, hu, hp⟩
    have ⟨v, hv, _⟩ := hu
    rw [versions_expand] at hv
    obtain ⟨t, ht⟩ := writer_of_get hv
    rw [← (writer_expand hl ht).unique hu] at hp
    exact ⟨t, ht, (path_expand_iff hl hf hw).mp hp⟩
  · rintro ⟨t, ht, hp⟩
    exact ⟨first t, writer_expand hl ht, (path_expand_iff hl hf hw).mpr hp⟩

private theorem seen_iff (hl : updateStale d l) (h : Inv d l σ c) (s : ℕ)
    (x : SI.Front.Source d K) :
    Seen (expand l) s x ↔ ∃ v, ((x.1.val, v), x.2.val + 1) ∈ σ.slots ∧
      ((x.1.val, v), Src.sess s) ∈ σ.paths := by
  constructor
  · rintro ⟨u, ⟨hu, he⟩, hp⟩
    obtain ⟨hi, t, ht, hp⟩ := (feeds_expand_iff hl h.chains.noFork hu x).mp hp
    rw [List.length_take] at hi
    obtain ⟨hd, hv⟩ := lt_min_iff.mp hi
    let v := (versions l x.1.val)[x.2.val + 1]
    have hs : ((x.1.val, v), x.2.val + 1) ∈ σ.slots :=
      (h.slots _ _).mpr ⟨hd, List.getElem?_eq_getElem hv⟩
    refine ⟨v, hs, (h.paths _ _).mpr ⟨State.mem_live.mpr ⟨_, hs⟩, rfl,
      (h.model.reach _ _).mpr ⟨t, base u, ?_, ⟨mem_base hu, he⟩, hp⟩⟩⟩
    exact (h.target ((h.slots _ _).mp hs).2).mpr ⟨_, rfl, ht⟩
  · rintro ⟨v, hs, hp⟩
    obtain ⟨hd, hv⟩ := (h.slots _ _).mp hs
    obtain ⟨_, _, hr⟩ := (h.paths _ _).mp hp
    obtain ⟨t, u, ht, ⟨hu, he⟩, hp⟩ := (h.model.reach _ _).mp hr
    obtain ⟨j, hj, hw⟩ := (h.target hv).mp ht
    obtain rfl := Nat.succ.inj hj
    refine ⟨first u, ⟨mem_first.mpr hu, he⟩,
      (feeds_expand_iff hl h.chains.noFork (mem_first.mpr hu) x).mpr ⟨?_, t, hw, ?_⟩⟩
    · rw [List.length_take]
      exact lt_min hd (List.getElem?_eq_some_iff.mp hv).1
    · rwa [base_first]

/-- On each accepted input in `SI.Within d K V S`, a session code and the shared
rank table give exactly the rows that reach that session. A row names the parent
of the source by key and value. Its lag is one more than the lag of the source. -/
theorem session_code (hl : SI.Within d K V S l) (hr : (checker d).run l = some σ) (s : ℕ) :
    ∃ a : SessionCode d K, ∀ x, receives (sourceRank (expand l)) a x ↔
      ∃ v, ((x.1.val, v), x.2.val + 1) ∈ σ.slots ∧ ((x.1.val, v), Src.sess s) ∈ σ.paths := by
  obtain ⟨c, h⟩ := inv_run hl.1 hr
  have he := within_expand hl
  have hi := SI.Front.run_spec he.1.1 he.1.2
  cases h' : (SI.Front.checker ℕ ℕ d).run (expand l) with
  | none =>
    rw [h'] at hi
    have hs := (monitors d l hl.1).mp (by rw [OnlineChecker.verdictAfter, hr]; rfl)
    exact absurd ((sat_expand_iff hl.1).mpr hs) hi
  | some τ =>
    rw [h'] at hi
    change SI.Front.Inv d (expand l) τ at hi
    obtain ⟨a, ha⟩ := SI.Front.session_code (d := d) he.1.1.1.1 hi.chains he.2 s
    exact ⟨a, fun x => (ha x).trans (seen_iff hl.1 h s x)⟩

end IsolationMonitoring.Optimal.SER.Window
