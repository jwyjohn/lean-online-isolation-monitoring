module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowExactProbes

/-!
# Recovery of the SER window state from common continuations

Assume two accepted inputs in `Admissible.updateStale d` retain the same set of versions.
Assume also that no common admissible continuation distinguishes the inputs at SER.

* `AcceptedRun.writer` recovers the writer columns with two reads.
* `AcceptedRun.writer_iff` identifies the strict order of lags on one key.
* `AcceptedRun.slots` recovers each lag from the order of the retained versions.
* `AcceptedRun.group_imp` uses the order for a group of the same key as the row.
  For a different key, it uses an update and a read.
* `AcceptedRun.eq` gives equality of both tables, including the session columns.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Admissible Staleness OnlineChecker SI.Front Relation
open Probes (unused_both)

/-- The full port checker accepts the input. The input has staleness at most `d`.
The windows and retained paths satisfy the invariant for that port state. -/
structure AcceptedRun (d : ℕ) (l : List (Arrival ℕ ℕ)) (σ : State) (b : Core) : Prop where
  accepted : Accepted l b
  fresh : Fresh d l
  inv : Inv d l σ b

namespace AcceptedRun

variable {d i j k v : ℕ} {l r : List (Arrival ℕ ℕ)} {σ τ : State} {b c : Core}
  {t x : Version}

private theorem writer_path {u w : TxnId} (h : Chains l) (hi : Writer l k i u)
    (hj : Writer l k j w) (he : j ≤ i) :
    ReflTransGen (ofTrace l).toAbs.serGraph u w :=
  reflTransGen_closed
    (fun _ _ e => (AbsHistory.siGraph_le_transGen_serGraph _ _ e).to_reflTransGen)
    _ _ (h.path hi hj he)

/-- On one key the row of `t` reaches the writer of `x` exactly when `x` has smaller lag. -/
theorem writer_iff (h : AcceptedRun d l σ b) (ht : (t, i) ∈ σ.slots)
    (hx : (x, j) ∈ σ.slots) (hk : t.1 = x.1) :
    b.reach t (.ver x) = true ↔ j < i := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ((h.inv.model.known t).mp
    (h.inv.known (State.mem_live.mpr ⟨i, ht⟩)))
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((h.inv.model.known x).mp
    (h.inv.known (State.mem_live.mpr ⟨j, hx⟩)))
  have he := ((h.inv.slots _ _).mp ht).2
  have hi : Writer l t.1 i u := ⟨_, he, hu⟩
  have hj : Writer l x.1 j w := ⟨_, ((h.inv.slots _ _).mp hx).2, hw⟩
  rw [← hk] at hj
  constructor
  · intro hr
    by_contra hn
    have hp := writer_path h.inv.chains hj hi (Nat.le_of_not_lt hn)
    exact h.accepted.acyclic.irrefl u ((h.accepted.path_to_writer hr hu hw).trans_left hp)
  · intro hlt
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨a, ha⟩ := hi.newer (Nat.le_succ i)
      exact (h.inv.model.reach _ _).mpr ⟨a, w, (h.inv.target he).mpr ⟨i, rfl, ha⟩, hw,
        writer_path h.inv.chains ha hj (Nat.le_of_lt_succ hlt)⟩

variable (hl : AcceptedRun d l σ b) (hr : AcceptedRun d r τ c) (he : σ.live = τ.live)
  (hn : ¬ Distinguishable .ser (updateStale d) l r)

include hl hr he hn

/-- Two reads in the same unused session recover each retained writer entry. -/
theorem writer (ht : t ∈ σ.live) (hx : x ∈ σ.live) :
    b.reach t (.ver x) = c.reach t (.ver x) := by
  obtain ⟨s, hs⟩ := exists_unused_session (l ++ r)
  have pl := writer_probe hl.accepted hl.fresh (hl.inv.mem_take ht) (hl.inv.mem_take hx)
    (s := s) (fun a ha => hs a (List.mem_append_left _ ha))
  have pr := writer_probe hr.accepted hr.fresh (hr.inv.mem_take (he ▸ ht))
    (hr.inv.mem_take (he ▸ hx)) (s := s) (fun a ha => hs a (List.mem_append_right _ ha))
  exact pl.eq pr hn

private theorem lag_le (ht : (t, i) ∈ σ.slots) (ht' : (t, j) ∈ τ.slots) : i ≤ j := by
  induction i generalizing t j with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    obtain ⟨hi, hv⟩ := (hl.inv.slots _ _).mp ht
    obtain ⟨_, hu⟩ := writer_of_get hv
    obtain ⟨_, w, hw, _⟩ := hu.newer (Nat.le_succ i)
    have hx : ((t.1, w), i) ∈ σ.slots := (hl.inv.slots _ _).mpr ⟨by omega, hw⟩
    have hxl := State.mem_live.mpr ⟨i, hx⟩
    obtain ⟨m, hx'⟩ := State.mem_live.mp (show (t.1, w) ∈ τ.live from he ▸ hxl)
    have hp := (hl.writer_iff ht hx rfl).mpr (Nat.lt_succ_self i)
    rw [hl.writer hr he hn (State.mem_live.mpr ⟨_, ht⟩) hxl] at hp
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hx hx') ((hr.writer_iff ht' hx' rfl).mp hp))

private theorem slots_sub : σ.slots ⊆ τ.slots := by
  rintro ⟨t, i⟩ ht
  have ht' : t ∈ τ.live := he ▸ State.mem_live.mpr ⟨i, ht⟩
  obtain ⟨j, hj⟩ := State.mem_live.mp ht'
  have hji := hr.lag_le hl he.symm (fun h => hn (distinguishable_symm h)) hj ht
  rwa [Nat.le_antisymm (hl.lag_le hr he hn ht hj) hji]

/-- The retained versions have the same lags on both inputs. -/
theorem slots : σ.slots = τ.slots :=
  Finset.Subset.antisymm (hl.slots_sub hr he hn)
    (hr.slots_sub hl he.symm fun h => hn (distinguishable_symm h))

/-- A path to a retained group on the left also occurs on the right. For a group on
the same key as the row, the child reaches the newest writer along the writer chain. -/
theorem group_imp (ht : t ∈ σ.live) (hx : (k, v) ∈ σ.live)
    (hp : b.reach t (.rg (k, v)) = true) : c.reach t (.rg (k, v)) = true := by
  obtain ⟨i, hi⟩ := State.mem_live.mp ht
  obtain ⟨j, hj⟩ := State.mem_live.mp hx
  have hc := (hl.accepted.group_current hp).2
  have hj' : ((k, v), j) ∈ τ.slots := hl.slots hr he hn ▸ hj
  have hj0 : ¬ 0 < j := fun h => Bool.noConfusion (hc.symm.trans ((hl.inv.closed hj).mpr h))
  have hc' := Bool.eq_false_iff.mpr (fun h => hj0 ((hr.inv.closed hj').mp h))
  by_cases hk : t.1 = k
  · have hi0 := (hl.inv.closed hi).mp (hl.accepted.reach_closed hp)
    have hw := (hl.writer_iff hi hj hk).mpr (by omega)
    rw [hl.writer hr he hn ht hx] at hw
    exact hr.accepted.writer_group hc' hw
  obtain ⟨z, hzl, hzr⟩ := unused_both l r k v v
  obtain ⟨s, hs⟩ := exists_unused_session (l ++ r)
  have pl := group_probe hl.accepted hl.fresh (hl.inv.mem_take ht) (hl.inv.mem_take hx) hc hk
    (s := s) (fun a ha => hs a (List.mem_append_left _ ha)) hzl
  have pr := group_probe hr.accepted hr.fresh (hr.inv.mem_take (he ▸ ht))
    (hr.inv.mem_take (he ▸ hx)) hc' hk (s := s) (fun a ha => hs a (List.mem_append_right _ ha)) hzr
  exact (pl.eq pr hn).symm.trans hp

private theorem paths_sub : σ.paths ⊆ τ.paths := by
  rintro ⟨t, q⟩ hp
  obtain ⟨ht, hq, hreach⟩ := (hl.inv.paths _ _).mp hp
  refine (hr.inv.paths _ _).mpr ⟨he ▸ ht, he ▸ hq, ?_⟩
  cases q with
  | sess s =>
    have pl := session_probe hl.accepted hl.fresh (hl.inv.mem_take ht) s
    have pr := session_probe hr.accepted hr.fresh (hr.inv.mem_take (he ▸ ht)) s
    exact (pl.eq pr hn).symm.trans hreach
  | ver x => exact (hl.writer hr he hn ht (of_decide_eq_true hq)).symm.trans hreach
  | rg x => exact hl.group_imp hr he hn ht (of_decide_eq_true hq) hreach

/-- If the sets of retained versions agree and no admissible continuation separates
the inputs at SER, both the window entries and the retained paths agree. -/
theorem eq : σ = τ :=
  congrArg₂ State.mk (hl.slots hr he hn)
    (Finset.Subset.antisymm (hl.paths_sub hr he hn)
      (hr.paths_sub hl he.symm fun h => hn (distinguishable_symm h)))

end AcceptedRun

end IsolationMonitoring.Optimal.SER.Window
