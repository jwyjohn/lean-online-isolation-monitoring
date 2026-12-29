module

public import IsolationMonitoring.Monitoring.Optimal.SI.ChainExtend
public import IsolationMonitoring.Monitoring.Staleness.Basic

/-!
# Correctness of the chain checker for one key

* `Chain.Inv.change` and `Chain.Inv.accept` connect a step to the invariant.
* `Chain.run_spec` gives the invariant at each accepted input without a late writer.
  Each rejected input in this set violates Serializability.
* `Chain.state_size` bounds the data in each accepted state by the versions and sessions
  of the input without a late writer.
* `Chain.monitors_si` and `Chain.monitors_ser` give correctness on all inputs without a late
  writer. Snapshot Isolation and Serializability are the same level with one key.
-/

@[expose] public section

namespace IsolationMonitoring.Chain

open History

variable {ν : Type} [DecidableEq ν] {l : List (Arrival Unit ν)} {a : Arrival Unit ν}
  {σ τ : Core ν} {lab : TxnId → Option (ν × ℕ)} {c : ν} {y : ν × ℕ}

namespace Change

theorem idle (wf : σ.WF) (hr : σ.readEntries a = []) (hw : a.txn.lastWrite () = none) :
    Change σ a σ (σ.bound a.sid) := by
  refine ⟨wf, fun _ _ => rfl, ?_, ?_, Or.inl rfl, LabLe.refl _ _, LabLe.refl _ _,
    fun _ _ => rfl, fun _ h => Or.inl h⟩
  · simp [hw]
  · simp [hr]

theorem root (wf : σ.WF) (hr : σ.readEntries a = []) (hw : a.txn.lastWrite () = some c)
    (hc : σ.ver c = none) : Change σ a (σ.newRoot a.sid c) (some (c, 0)) := by
  refine ⟨wf.newRoot hc, ?_, ?_, ?_, Or.inr ⟨c, rfl, Or.inl hw⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hne : v ≠ c := fun e => hv (e ▸ hw)
    simp [Function.update_of_ne hne]
  · intro v hv
    obtain rfl := Option.some.inj (hw.symm.trans hv)
    exact ⟨c, 0, by simp, rfl, fun i hi => by omega⟩
  · simp [hr]
  · apply Core.labLe_bound_join
    intro x hx e
    obtain ⟨v, hv⟩ := wf.cur_ver hx
    have h := wf.ver_root_some (r := x.1) (d := x.2) hv
    rw [e, hc] at h
    cases h
  · simp [Core.bound, LabLe]
  · intro s hs
    simp [Function.update_of_ne hs]
  · intro x hx
    simp only [Core.cur_newRoot, Function.update_self, Option.some.injEq] at hx
    exact Or.inr (Or.inr ⟨c, hw, by simp [hx]⟩)

theorem move (wf : σ.WF) (hy : y ∈ σ.readEntries a) (hall : ∀ x ∈ σ.readEntries a, x = y)
    (hw : a.txn.lastWrite () = none) (hm : σ.move a.sid y = some τ) :
    Change σ a τ (some (y.1, 2 * y.2 + 1)) := by
  obtain ⟨v, _, hv⟩ := Core.mem_readEntries.mp hy
  have wf' := wf.move hv hm
  obtain ⟨hb, rfl⟩ := Core.move_eq_some_iff.mp hm
  refine ⟨wf', fun _ _ => rfl, ?_, ?_, Or.inr ⟨y.1, rfl, Or.inr ⟨y.2, hy⟩⟩, ?_, ?_, ?_, ?_⟩
  · simp [hw]
  · intro r d h
    obtain rfl := hall (r, d) h
    simp [hw]
  · apply Core.labLe_bound_join
    intro x hx e
    have := Core.le_of_lt_eq_false (Core.blocked_eq_false_iff.mp hb x hx) e.symm
    omega
  · simp [Core.bound, LabLe]
  · intro s hs
    simp [Function.update_of_ne hs]
  · intro x hx
    rw [Core.cur_moved, Function.update_self] at hx
    obtain rfl := Option.some.inj hx
    exact Or.inr (Or.inl hy)

theorem child (wf : σ.WF) (hy : y ∈ σ.readEntries a) (hall : ∀ x ∈ σ.readEntries a, x = y)
    (hw : a.txn.lastWrite () = some c) (hc : σ.ver c = none)
    (hm : σ.move a.sid y = some τ) (hlast : ¬ y.2 + 1 < τ.len y.1) :
    Change σ a (τ.newChild a.sid y c) (some (y.1, 2 * (y.2 + 1))) := by
  obtain ⟨v, _, hv⟩ := Core.mem_readEntries.mp hy
  have wf' := wf.move hv hm
  obtain ⟨hb, rfl⟩ := Core.move_eq_some_iff.mp hm
  refine ⟨wf'.newChild hv hc hlast, ?_, ?_, ?_,
    Or.inr ⟨y.1, rfl, Or.inr ⟨y.2, hy⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hne : v ≠ c := fun e => hv (e ▸ hw)
    simp [Function.update_of_ne hne]
  · intro v hv
    obtain rfl := Option.some.inj (hw.symm.trans hv)
    refine ⟨y.1, y.2 + 1, by simp, rfl, ?_⟩
    intro i hi
    rw [← Nat.succ.inj hi]
    exact hy
  · intro r d h
    obtain rfl := hall (r, d) h
    simp [hw, Nat.mul_add]
  · apply Core.labLe_bound_join
    intro x hx e
    have := Core.le_of_lt_eq_false (Core.blocked_eq_false_iff.mp hb x hx) e.symm
    omega
  · simp [Core.bound, LabLe]
  · intro s hs
    simp [Function.update_of_ne hs]
  · intro x hx
    simp only [Core.cur_newChild, Function.update_self, Option.some.injEq] at hx
    exact Or.inr (Or.inr ⟨c, hw, by simp [hx]⟩)

end Change

namespace Inv

variable (h : Inv (ofTrace l) σ lab) (ha : Admissible.noLateWriter (l ++ [a]))

include h ha

/-- For each successful step, a label for the arrival meets all the conditions of `Change`. -/
theorem change (hs : σ.step a = some τ) : ∃ z, Change σ a τ z := by
  cases hr : σ.readEntries a with
  | nil =>
    cases hw : a.txn.lastWrite () with
    | none =>
      rw [Core.step_nil_none hr hw] at hs
      obtain rfl := Option.some.inj hs
      exact ⟨_, Change.idle h.wf hr hw⟩
    | some c =>
      rw [Core.step_nil_some hr hw] at hs
      obtain rfl := Option.some.inj hs
      exact ⟨_, Change.root h.wf hr hw (h.fresh ha hw)⟩
  | cons y ys =>
    have hy : y ∈ σ.readEntries a := hr.symm ▸ List.mem_cons_self
    rw [Core.step_cons hr] at hs
    split at hs
    · rename_i hy'
      have hall : ∀ x ∈ σ.readEntries a, x = y := by
        rw [hr]
        intro x hx
        exact (List.mem_cons.mp hx).elim id fun hx => of_decide_eq_true
          (List.all_eq_true.mp hy' x hx)
      obtain ⟨τ', hm, hw'⟩ := Option.bind_eq_some_iff.mp hs
      cases hw : a.txn.lastWrite () with
      | none =>
        rw [hw] at hw'
        obtain rfl : τ' = τ := Option.some.inj hw'
        exact ⟨_, Change.move h.wf hy hall hw hm⟩
      | some c =>
        rw [hw] at hw'
        change (if y.2 + 1 < τ'.len y.1 then none else some (τ'.newChild a.sid y c)) =
          some τ at hw'
        split at hw'
        · cases hw'
        · rename_i hl
          obtain rfl := Option.some.inj hw'
          exact ⟨_, Change.child h.wf hy hall hw (h.fresh ha hw) hm hl⟩
    · cases hs

/-- If the new history has a commit order for SER, the step succeeds. -/
theorem accept (hs : ofTrace (l ++ [a]) ⊨ .ser) : (σ.step a).isSome := by
  obtain ⟨co, hc⟩ := hs
  cases hr : σ.readEntries a with
  | nil =>
    cases hw : a.txn.lastWrite () with
    | none => rw [Core.step_nil_none hr hw]; rfl
    | some c => rw [Core.step_nil_some hr hw]; rfl
  | cons y ys =>
    have hy : y ∈ σ.readEntries a := hr.symm ▸ List.mem_cons_self
    have hall : ys.all (fun x => decide (x = y)) = true := by
      refine List.all_eq_true.mpr fun x hx => decide_eq_true ?_
      exact h.unique_read ha hc (by rw [hr]; exact List.mem_cons_of_mem _ hx) hy
    have hb := h.unblocked ha hc hy
    rw [Core.step_cons hr, ite_eq_left hall]
    cases hw : a.txn.lastWrite () with
    | none => simp [Core.move, hb]
    | some c => simp [Core.move, hb, h.last ha hc hy hw]

end Inv

theorem inv_nil : Inv (ofTrace ([] : List (Arrival Unit ν))) Core.empty (fun _ => none) := by
  have hn : ∀ x w, ¬ Slot (∅ : History Unit ν) Core.empty x w :=
    fun _ w h => notMem_empty w h.mem
  refine ⟨Core.wf_empty, ?_, fun hw => absurd hw (hn _ _), fun hw => absurd hw (hn _ _),
    fun hw => absurd hw (hn _ _), fun _ => trivial, fun _ => trivial, ?_, ?_⟩
  · intro c
    simp [Core.empty, Core.ver, writer?_isSome_iff]
  · intro s x hx
    simp [Core.empty, Core.cur] at hx
  · intro co hc r q hb
    simp [Core.empty, Core.before] at hb

/-- On inputs without a late writer, each rejection implies a violation of SER.
At each successful step the labels and the state describe the history. -/
theorem run_spec (hl : Admissible.noLateWriter l) :
    ((chainChecker ν).run l = none → ¬ ofTrace l ⊨ .ser) ∧
      ∀ σ, (chainChecker ν).run l = some σ → ∃ lab, Inv (ofTrace l) σ lab := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun h => absurd h (Option.some_ne_none Core.empty), fun σ he => ?_⟩
    obtain rfl : Core.empty = σ := Option.some.inj he
    exact ⟨_, inv_nil⟩
  | append_singleton l a ih =>
    obtain ⟨hn, hy⟩ := ih (hl.of_prefix (List.prefix_append l [a]))
    rw [OnlineChecker.run_concat]
    cases he : (chainChecker ν).run l with
    | none =>
      refine ⟨fun _ hs => hn he (hs.of_le (ofTrace_le_of_prefix (List.prefix_append l [a]))
        hl.1), fun σ hs => ?_⟩
      cases hs
    | some σ =>
      obtain ⟨lab, h⟩ := hy σ he
      refine ⟨fun hno hs => ?_, fun τ hτ => ?_⟩
      · have hyes := h.accept hl hs
        change σ.step a = none at hno
        simp [hno] at hyes
      · obtain ⟨z, m⟩ := h.change hl hτ
        exact ⟨_, h.extend hl m⟩

/-- Each state after a successful run on an input without a late writer is well-formed. -/
theorem wf_run (hl : Admissible.noLateWriter l) (hr : (chainChecker ν).run l = some σ) :
    σ.WF := by
  obtain ⟨_, h⟩ := (run_spec hl).2 _ hr
  exact h.wf

/-- On an accepted input without a late writer, the checker stores exactly its versions.
The number of versions bounds the number of chains and each chain length. The square of the
number of chains bounds the number of pairs. Only sessions of the input have entries. -/
theorem state_size (hl : Admissible.noLateWriter l) (hr : (chainChecker ν).run l = some σ) :
    σ.versions.keys = (Staleness.versions l ()).toFinset ∧
    σ.ends.keys.card ≤ σ.versions.keys.card ∧ σ.pairs.card ≤ σ.ends.keys.card ^ 2 ∧
    σ.sessions.keys ⊆ (l.map Arrival.sid).toFinset ∧ ∀ r, σ.len r ≤ σ.versions.keys.card := by
  obtain ⟨_, h⟩ := (run_spec hl).2 _ hr
  refine ⟨?_, Finset.card_le_card ?_, ?_, ?_, h.wf.len_le⟩
  · ext v
    rw [Finmap.mem_keys, ← Finmap.lookup_isSome, List.mem_toFinset, Staleness.mem_versions,
      ← writer?_ofTrace_isSome_iff]
    exact h.ver v
  · intro r hr
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (h.wf.mem_ends.mp hr))
  · simpa only [Finset.card_product, sq] using Finset.card_le_card h.wf.pairs_subset
  · intro s hs
    obtain ⟨x, hx⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hs)
    obtain ⟨_, t, _, ht, he, _⟩ := h.current hx
    obtain ⟨a, ha, hsid, _⟩ := exists_arrival_of_mem_ofTrace ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, hsid.trans he⟩)

theorem verdictAfter_eq_true_iff :
    (chainChecker ν).verdictAfter l = true ↔ ∃ σ, (chainChecker ν).run l = some σ :=
  Option.isSome_iff_exists

/-- The chain checker monitors Serializability with one key on inputs without a late writer. -/
theorem monitors_ser : (chainChecker ν).Monitors .ser Admissible.noLateWriter := by
  intro l hl
  obtain ⟨hn, hy⟩ := run_spec hl
  rw [verdictAfter_eq_true_iff]
  constructor
  · rintro ⟨σ, hr⟩
    obtain ⟨_, h⟩ := hy _ hr
    exact h.sat hl.1
  · intro hs
    cases he : (chainChecker ν).run l with
    | none => exact absurd hs (hn he)
    | some σ => exact ⟨σ, rfl⟩

/-- The chain checker monitors Snapshot Isolation with one key on inputs without a late
writer. With one key, Snapshot Isolation and Serializability are the same level. -/
theorem monitors_si : (chainChecker ν).Monitors .si Admissible.noLateWriter :=
  fun l hl => (monitors_ser l hl).trans (siIffSerOneKey l).symm

end IsolationMonitoring.Chain
