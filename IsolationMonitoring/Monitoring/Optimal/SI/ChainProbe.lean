module

public import IsolationMonitoring.Monitoring.Optimal.CC.Checker
public import IsolationMonitoring.Monitoring.Optimal.SI.ChainCorrect

/-!
# Probes of the chain checker

`Chain.Agree` pairs two accepted inputs without a late writer that give the same verdict
after each common admissible continuation. The tests that use a new write assume infinitely
many values.

* `Agree.version` tests for a version with two reads in one transaction.
* `Agree.blocked` tests the current position of a session with one read.
* `Agree.lt` tests the order of two versions with two reads in one unused session.
* `Agree.current` tests which chains are at or before the chain of a session.
  A new write in that session gives the next chain for the test.
* `Agree.chain` tests the order of two chains, including equality.
-/

@[expose] public section

namespace IsolationMonitoring.Chain

open History
open Optimal.CC.OneKey (readTxn writeTxn intConsistent_readTxn intConsistent_writeTxn
  not_writes_readTxn)

variable {ν : Type} [DecidableEq ν] {l k : List (Arrival Unit ν)} {σ τ : Core ν}
  {a b c : ν} {s g : ℕ} {x x' y y' : ν × ℕ}

/-- Set the entry of session `s` to `x` and keep the order. -/
def Core.setCur (σ : Core ν) (s : ℕ) (x : ν × ℕ) : Core ν :=
  { σ with sessions := σ.sessions.insert s x }

omit [DecidableEq ν] in
/-- After `setCur`, the session query gives the new entry. -/
theorem Core.cur_setCur_self : (σ.setCur s x).cur s = some x :=
  Finmap.lookup_insert σ.sessions

/-- The transaction reads two values of the key. -/
def twoReads (a b : ν) : Txn Unit ν := ⟨[.read () a, .read () b]⟩

theorem step_read (ha : σ.ver a = some x) :
    σ.step ⟨s, readTxn a⟩ = σ.move s x := by
  simp [Core.step, Core.readEntries, ha]

theorem step_read_new (ha : σ.ver a = some x) (hg : σ.cur g = none) :
    σ.step ⟨g, readTxn a⟩ = some (σ.setCur g x) := by
  rw [step_read ha]
  simp [Core.move, Core.moved, Core.blocked, Core.joinPairs, hg, Core.setCur]

theorem step_write : σ.step ⟨s, writeTxn c⟩ = some (σ.newRoot s c) := by
  simp [Core.step, Core.readEntries]

theorem step_twoReads (wf : σ.WF) (hc : σ.ver c = some x) (hs : σ.cur s = some x)
    (hne : c ≠ a) : (σ.step ⟨s, twoReads c a⟩).isSome ↔ σ.ver a = none := by
  have he : (twoReads c a).extReads = [((), c), ((), a)] := rfl
  have hw : (twoReads c a).lastWrite () = none := rfl
  cases ha : σ.ver a with
  | none =>
    simp [Core.step, Core.readEntries, he, hw, hc, ha, Core.move, Core.blocked, hs, Core.lt]
  | some y =>
    have hne' : y ≠ x := fun e => hne (wf.ver_inj hc (e ▸ ha))
    simp [Core.step, Core.readEntries, he, hw, hc, ha, hne']

/-- Two runs with a true verdict that agree on each common admissible continuation. -/
structure Agree (l k : List (Arrival Unit ν)) (σ τ : Core ν) : Prop where
  /-- The first input has no late writer. -/
  left : Admissible.noLateWriter l
  /-- The second input has no late writer. -/
  right : Admissible.noLateWriter k
  /-- The first run gives `σ`. -/
  run_left : (chainChecker ν).run l = some σ
  /-- The second run gives `τ`. -/
  run_right : (chainChecker ν).run k = some τ
  /-- Each common admissible continuation gives equal verdicts. -/
  test : ∀ w, Admissible.noLateWriter (l ++ w) → Admissible.noLateWriter (k ++ w) →
    ((chainChecker ν).verdictAfter (l ++ w) = true ↔ (chainChecker ν).verdictAfter (k ++ w) = true)

theorem unused_cur (hl : Admissible.noLateWriter l) (hr : (chainChecker ν).run l = some σ)
    (hg : ∀ a ∈ l, a.sid ≠ g) : σ.cur g = none := by
  obtain ⟨_, h⟩ := (run_spec hl).2 σ hr
  cases hs : σ.cur g with
  | none => rfl
  | some x =>
    obtain ⟨_, t, _, ht, he, _⟩ := h.current hs
    obtain ⟨a, ha, hsid, _⟩ := exists_arrival_of_mem_ofTrace ht
    exact absurd (hsid.trans he) (hg a ha)

namespace Agree

variable (h : Agree l k σ τ)
include h

theorem symm : Agree k l τ σ :=
  ⟨h.right, h.left, h.run_right, h.run_left, fun w hk hl => (h.test w hl hk).symm⟩

theorem wf : σ.WF := wf_run h.left h.run_left

theorem unused : ∃ g, σ.cur g = none ∧ τ.cur g = none := by
  obtain ⟨g, hg⟩ := exists_unused_session (l ++ k)
  exact ⟨g, unused_cur h.left h.run_left (fun a ha => hg a (List.mem_append_left _ ha)),
    unused_cur h.right h.run_right (fun a ha => hg a (List.mem_append_right _ ha))⟩

theorem step {t : Arrival Unit ν} (hl : Admissible.noLateWriter (l ++ [t]))
    (hk : Admissible.noLateWriter (k ++ [t])) : (σ.step t).isSome ↔ (τ.step t).isSome := by
  have he := h.test [t] hl hk
  rw [OnlineChecker.verdictAfter, OnlineChecker.verdictAfter, OnlineChecker.run_concat,
    OnlineChecker.run_concat, h.run_left, h.run_right] at he
  exact he

theorem next {t : Arrival Unit ν} {σ' τ' : Core ν} (hl : Admissible.noLateWriter (l ++ [t]))
    (hk : Admissible.noLateWriter (k ++ [t])) (hs : σ.step t = some σ') (ht : τ.step t = some τ') :
    Agree (l ++ [t]) (k ++ [t]) σ' τ' := by
  refine ⟨hl, hk, ?_, ?_, ?_⟩
  · rw [OnlineChecker.run_concat, h.run_left]
    exact hs
  · rw [OnlineChecker.run_concat, h.run_right]
    exact ht
  · intro w
    rw [List.append_assoc, List.append_assoc]
    exact h.test _

/-- An unused session reads a version. -/
theorem read (ha : σ.ver a = some x) (ha' : τ.ver a = some x') (hg : σ.cur g = none)
    (hg' : τ.cur g = none) :
    Agree (l ++ [⟨g, readTxn a⟩]) (k ++ [⟨g, readTxn a⟩]) (σ.setCur g x) (τ.setCur g x') :=
  h.next (h.left.concat_of_not_writes (intConsistent_readTxn a) (not_writes_readTxn a))
    (h.right.concat_of_not_writes (intConsistent_readTxn a) (not_writes_readTxn a))
    (step_read_new ha hg) (step_read_new ha' hg')

/-- Assume infinitely many values.
The session writes a new value that differs from the value of the test. -/
theorem write [Infinite ν] (s : ℕ) (a : ν) :
    ∃ c, c ≠ a ∧ σ.ver c = none ∧ τ.ver c = none ∧
      Agree (l ++ [⟨s, writeTxn c⟩]) (k ++ [⟨s, writeTxn c⟩]) (σ.newRoot s c) (τ.newRoot s c) := by
  obtain ⟨c, hne, hc⟩ := exists_unused_value (l ++ k) a
  have hl : Admissible.noLateWriter (l ++ [⟨s, writeTxn c⟩]) := by
    refine h.left.concat (intConsistent_writeTxn c) fun u v hv => ?_
    obtain rfl : c = v := by simpa using hv
    exact ⟨by simp, fun b hb => hc b (List.mem_append_left _ hb) u⟩
  have hk : Admissible.noLateWriter (k ++ [⟨s, writeTxn c⟩]) := by
    refine h.right.concat (intConsistent_writeTxn c) fun u v hv => ?_
    obtain rfl : c = v := by simpa using hv
    exact ⟨by simp, fun b hb => hc b (List.mem_append_right _ hb) u⟩
  obtain ⟨_, h₁⟩ := (run_spec h.left).2 _ h.run_left
  obtain ⟨_, h₂⟩ := (run_spec h.right).2 _ h.run_right
  exact ⟨c, hne, h₁.fresh hl (by simp), h₂.fresh hk (by simp),
    h.next hl hk step_write step_write⟩

/-- Assume infinitely many values.
The two inputs have the same versions. After a new write, a transaction reads the new
value and the value under test. The step succeeds exactly when the latter has no writer. -/
theorem version [Infinite ν] (a : ν) : σ.ver a = none ↔ τ.ver a = none := by
  obtain ⟨c, hn, _, _, h'⟩ := h.write 0 a
  have hr : (twoReads c a).IntConsistent := rfl
  have hw : ∀ k, ¬ (twoReads c a).Writes k := fun _ => Txn.lastWrite_eq_none.mp rfl
  have he := h'.step (t := ⟨0, twoReads c a⟩) (h'.left.concat_of_not_writes hr hw)
    (h'.right.concat_of_not_writes hr hw)
  rw [step_twoReads h'.wf (x := (c, 0)) (by simp) (by simp) hn,
    step_twoReads h'.symm.wf (x := (c, 0)) (by simp) (by simp) hn] at he
  simpa [Function.update_of_ne hn.symm] using he

/-- A read of a version tests whether it precedes the current version of the session. -/
theorem blocked (ha : σ.ver a = some x) (ha' : τ.ver a = some x') (s : ℕ) :
    σ.blocked s x = τ.blocked s x' := by
  have he := h.step (t := ⟨s, readTxn a⟩)
    (h.left.concat_of_not_writes (intConsistent_readTxn a) (not_writes_readTxn a))
    (h.right.concat_of_not_writes (intConsistent_readTxn a) (not_writes_readTxn a))
  rw [step_read ha, step_read ha'] at he
  cases h₁ : σ.blocked s x <;> cases h₂ : τ.blocked s x' <;> simp_all [Core.move]

/-- Two reads in an unused session test the strict order of the two versions. -/
theorem lt (ha : σ.ver a = some x) (ha' : τ.ver a = some x')
    (hb : σ.ver b = some y) (hb' : τ.ver b = some y') : σ.lt x y = τ.lt x' y' := by
  obtain ⟨g, hg, hg'⟩ := h.unused
  have he := (h.read hb hb' hg hg').blocked (a := a) (x := x) (x' := x') ha ha' g
  simp only [Core.blocked, Core.cur_setCur_self] at he
  exact he

end Agree

/-- The chain of `p` is the chain of `q` or precedes it. -/
def Core.rootLe (σ : Core ν) (p q : ν) : Prop := p = q ∨ σ.before p q = true

/-- The chain of `p` is at or before the chain of the current version of session `s`. -/
def Core.past (σ : Core ν) (s : ℕ) (p : ν) : Prop :=
  ∃ y, σ.cur s = some y ∧ σ.rootLe p y.1

theorem Core.WF.rootLe_antisymm (wf : σ.WF) (hab : σ.rootLe a b) (hba : σ.rootLe b a) :
    a = b := by
  rcases hab with e | hab
  · exact e
  rcases hba with e | hba
  · exact e.symm
  have h := wf.before_trans hab hba
  rw [wf.before_irrefl] at h
  cases h

theorem Core.WF.ne_fresh (wf : σ.WF) (ha : σ.ver a = some x) (hc : σ.ver c = none) :
    x.1 ≠ c := by
  intro he
  have hv := wf.ver_root_some (r := x.1) (d := x.2) ha
  rw [he, hc] at hv
  cases hv

/-- The predecessors of a new chain are the old chain of the session and its predecessors. -/
theorem Core.WF.lt_newRoot (wf : σ.WF) (ha : σ.ver a = some x) (hc : σ.ver c = none) (s : ℕ) :
    (σ.newRoot s c).lt x (c, 0) = true ↔ σ.past s x.1 := by
  have hn : σ.before x.1 c = false := by
    rw [← Bool.not_eq_true]
    intro h
    rw [(wf.before_root h).2] at hc
    cases hc
  change (if x.1 = c then decide (x.2 < 0) else σ.join s c x.1 c) = true ↔ _
  rw [ite_eq_right (wf.ne_fresh ha hc), Core.join_iff, hn]
  constructor
  · rintro (h | ⟨y, hy, _, he, _⟩)
    · cases h
    · exact ⟨y, hy, he⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨b, hb⟩ := wf.cur_ver hy
    exact Or.inr ⟨y, hy, wf.ne_fresh hb hc, he, Or.inl rfl⟩

namespace Agree

variable (h : Agree l k σ τ)
include h

/-- Assume infinitely many values.
The session writes a new version. Its order relative to an old version tests the order
of that chain relative to the old chain of the session. -/
theorem current [Infinite ν] (ha : σ.ver a = some x) (ha' : τ.ver a = some x') (s : ℕ) :
    σ.past s x.1 ↔ τ.past s x'.1 := by
  obtain ⟨c, hn, hc, hc', h'⟩ := h.write s a
  rw [← h.wf.lt_newRoot ha hc, ← h.symm.wf.lt_newRoot ha' hc']
  have he := h'.lt (a := a) (b := c) (x := x) (x' := x') (y := (c, 0)) (y' := (c, 0))
    (by simp [Function.update_of_ne hn.symm, ha])
    (by simp [Function.update_of_ne hn.symm, ha'])
    (by simp) (by simp)
  rw [he]

/-- Assume infinitely many values.
A read in an unused session makes its version current.
The test of the session now compares the chains of two versions. -/
theorem chain [Infinite ν] (ha : σ.ver a = some x) (ha' : τ.ver a = some x')
    (hb : σ.ver b = some y) (hb' : τ.ver b = some y') :
    σ.rootLe x.1 y.1 ↔ τ.rootLe x'.1 y'.1 := by
  obtain ⟨g, hg, hg'⟩ := h.unused
  have he := (h.read hb hb' hg hg').current (a := a) (x := x) (x' := x') ha ha' g
  simp [Core.past, Core.cur_setCur_self] at he
  exact he

end Agree

end IsolationMonitoring.Chain
