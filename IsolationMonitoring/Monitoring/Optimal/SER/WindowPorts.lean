module

public import IsolationMonitoring.Monitoring.Optimal.SER.Window

/-!
# Agreement of SER port queries on a set of versions

`Agreement vs b c` compares queries on the versions in `vs` and all sessions. Let `vs`
contain all versions that an arrival reads. Then the tests for a fork and a cycle agree.
`Agreement.step` shows that the two steps give equal results after restriction to any
windows with versions in `vs`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

/-- The two port states give equal answers on `vs` and the session columns. -/
structure Agreement (vs : Finset Version) (b c : Core) : Prop where
  known : ∀ x ∈ vs, b.known x = c.known x
  closed : ∀ x ∈ vs, b.closed x = c.closed x
  reach : ∀ x ∈ vs, ∀ q, active vs q = true → b.reach x q = c.reach x q

variable {vs ws : Finset Version} {b c : Core} {a : Arrival ℕ ℕ} {x : Version} {q : Src}

theorem active_mono (h : ws ⊆ vs) (hq : active ws q = true) : active vs q = true := by
  cases q with
  | sess => rfl
  | ver | rg => exact decide_eq_true (h (of_decide_eq_true hq))

private theorem any_congr {l : List Version} {f g : Version → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

namespace Agreement

variable (h : Agreement vs b c) (hr : ∀ x ∈ a.txn.extReads, x ∈ vs)

include h

theorem keep (hq : active vs q = true) : b.keep a q = c.keep a q := by
  cases q with
  | sess | ver => rfl
  | rg y =>
    have hy : y ∈ vs := of_decide_eq_true hq
    rw [Core.keep, Core.keep, h.closed y hy, Core.child, Core.child, h.known y hy]

theorem joins (hq : active vs q = true) : b.joins a q = c.joins a q := by
  cases q with
  | sess | ver => rfl
  | rg y => rw [Core.joins, Core.joins, h.known y (of_decide_eq_true hq)]

include hr

theorem fork : b.fork a = c.fork a := by
  apply any_congr
  intro y hy
  rw [h.closed y (hr y hy)]

theorem intoNew (hx : x ∈ vs) : b.intoNew a x = c.intoNew a x := by
  rw [Core.intoNew, Core.intoNew, h.reach x hx (.sess a.sid) rfl]
  apply congrArg (fun z => c.reach x (.sess a.sid) || z)
  apply any_congr
  intro y hy
  rw [h.reach x hx (.ver y) (decide_eq_true (hr y hy)),
    h.reach x hx (.rg y) (decide_eq_true (hr y hy))]

theorem fromNew (hq : active vs q = true) : b.fromNew a q = c.fromNew a q :=
  any_congr fun t ht => h.reach _ (hr t ht) q hq

theorem cycle : b.cycle a = c.cycle a :=
  any_congr fun t ht => h.intoNew hr (hr t ht)

/-- Agreement on the ports of the reads and on the two queried endpoints suffices
to compute a path entry after the update. -/
theorem reach_add (hx : x ∈ vs) (hq : active vs q = true) :
    (b.add a).reach x q = (c.add a).reach x q := by
  rw [Core.reach_add, Core.reach_add, h.keep hq, h.reach x hx q hq, h.joins hq,
    h.intoNew hr hx, h.fromNew hr hq, Core.child, Core.child, h.known x hx]

/-- Both steps have the same verdict and the same data on the new windows. -/
theorem step {slots : Finset (Version × ℕ)} (hs : slots.image Prod.fst ⊆ vs) :
    (b.step a).map (State.trim slots) = (c.step a).map (State.trim slots) := by
  rw [Core.step, Core.step, h.fork hr, h.cycle hr]
  split
  · rfl
  apply congrArg some
  apply congrArg (State.mk slots)
  apply Finset.ext
  rintro ⟨x, q⟩
  rw [Finset.mem_filter, Finset.mem_filter]
  apply and_congr_left
  rintro ⟨hx, hq⟩
  have he := h.reach_add hr (hs hx) (active_mono hs hq)
  simpa only [Core.reach, decide_eq_true_eq] using Bool.eq_iff_iff.mp he

end Agreement

end IsolationMonitoring.Optimal.SER.Window
