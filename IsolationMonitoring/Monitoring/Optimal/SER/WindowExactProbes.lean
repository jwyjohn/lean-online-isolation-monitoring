module

public import IsolationMonitoring.Monitoring.Optimal.SER.Updates
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCorrect

/-!
# Probes of retained ports for Serializability

`Probe` relates a Boolean entry to the SER verdict after an admissible continuation.
The probes assume no blind overwrite and arrival staleness at most `d`.

* `session_probe` tests a session entry with one read.
* `writer_probe` tests a writer entry with two reads in an unused session.
* `group_probe` tests a reader group with an update and a read in an unused session.
  The two keys differ, so the update keeps the version of the final read in its window.
* `Inv.read_iff` characterizes the retained versions by the admissibility of one read.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Admissible Staleness OnlineChecker
open Probes (read update Unused reads_update)

/-- The continuation `w` is admissible after `l`. The result satisfies SER exactly when
the entry `e` is false. -/
def Probe (d : ℕ) (l w : List (Arrival ℕ ℕ)) (e : Bool) : Prop :=
  updateStale d (l ++ w) ∧ (ofTrace (l ++ w) ⊨ .ser ↔ e = false)

variable {d k v s z : ℕ} {l r w : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ}
  {b : Core} {σ : State} {t x : Version} {e f : Bool}

/-- If no common continuation separates the inputs, a common probe gives equal entries. -/
theorem Probe.eq (hl : Probe d l w e) (hr : Probe d r w f)
    (hn : ¬ Distinguishable .ser (updateStale d) l r) : e = f := by
  have he : ofTrace (l ++ w) ⊨ .ser ↔ ofTrace (r ++ w) ⊨ .ser :=
    by_contra fun h => hn ⟨w, hl.1, hr.1, h⟩
  rw [hl.2, hr.2] at he
  cases e <;> cases f <;> simp_all

private theorem Probe.cons (h : Probe d (l ++ [a]) w e) : Probe d l (a :: w) e := by
  simpa only [Probe, List.append_assoc, List.cons_append, List.nil_append] using h

/-- A retained version belongs to the last `d` versions of its key. -/
theorem Inv.mem_take (h : Inv d l σ b) (hx : x ∈ σ.live) :
    x.2 ∈ (versions l x.1).take d := by
  obtain ⟨i, hi⟩ := State.mem_live.mp hx
  obtain ⟨hlt, he⟩ := (h.slots x i).mp hi
  exact List.mem_of_getElem? ((List.getElem?_take_of_lt hlt).trans he)

/-- After an input in `updateStale d`, a read is admissible exactly when its version
is in the window. -/
theorem Inv.read_iff (h : Inv d l σ b) (hl : updateStale d l) (s : ℕ) (x : Version) :
    updateStale d (l ++ [read s x]) ↔ x ∈ σ.live := by
  refine ⟨fun ha => h.reads ha x List.mem_cons_self, fun hx => ?_⟩
  have ha := (stale_append_read_iff (s := s)).mpr
    ⟨⟨hl.1.writerFirst, hl.2⟩, h.mem_take hx⟩
  exact ⟨noBlindOverwrite_concat_iff.mpr ⟨hl.1, ha.1, fun _ hw => nomatch hw⟩, ha.2⟩

private theorem fresh_read (hl : Fresh d l) (hx : x.2 ∈ (versions l x.1).take d) (s : ℕ) :
    Fresh d (l ++ [read s x]) := by
  refine fresh_concat.mpr ⟨hl, fun p hp => ?_⟩
  obtain rfl : p = x := List.mem_singleton.mp hp
  exact hx

/-- Reading a retained version in session `s` tests the path to that session. -/
theorem session_probe (h : Accepted l b) (hl : Fresh d l)
    (ht : t.2 ∈ (versions l t.1).take d) (s : ℕ) :
    Probe d l [read s t] (b.reach t (.sess s)) := by
  have hf := fresh_read hl ht s
  have ha := h.adm_read s t
  refine ⟨⟨ha.noBlindOverwrite hf.readsResolved, hf⟩, ?_⟩
  rw [← SER.monitors _ ha]
  change (serChecker.run _ : Option Core).isSome = true ↔ _
  rw [h.run_read]
  cases b.reach t (.sess s) <;> simp

/-- In an unused session, reading `x` and then `t` tests the path from the child of
`t` to the writer of `x`. Both versions must be in the windows. -/
theorem writer_probe (h : Accepted l b) (hl : Fresh d l)
    (ht : t.2 ∈ (versions l t.1).take d) (hx : x.2 ∈ (versions l x.1).take d)
    (hs : ∀ a ∈ l, a.sid ≠ s) :
    Probe d l [read s x, read s t] (b.reach t (.ver x)) := by
  rw [← h.read_session hs x t]
  apply Probe.cons
  apply session_probe (h.read_unused hs x) (fresh_read hl hx s)
  have hn : ¬ (read s x).txn.Writes t.1 := List.not_mem_nil
  rw [versions_concat, Txn.lastWrite_eq_none.mpr hn]
  exact ht

/-- Update a retained version without a child in an unused session. A read of `t`
on another key then tests the path to the writer and readers of the updated version. -/
theorem group_probe (h : Accepted l b) (hl : Fresh d l)
    (ht : t.2 ∈ (versions l t.1).take d) (hv : v ∈ (versions l k).take d)
    (hc : b.closed (k, v) = false) (hk : t.1 ≠ k)
    (hs : ∀ a ∈ l, a.sid ≠ s) (hz : Unused l k v v z) :
    Probe d l [update s k v v z, read s t] (b.reach t (.rg (k, v))) := by
  have hw : b.known (k, v) = true := h.known_iff.mpr (mem_versions.mp (List.mem_of_mem_take hv))
  have hf : Fresh d (l ++ [update s k v v z]) := by
    refine fresh_concat.mpr ⟨hl, fun p hp => ?_⟩
    obtain rfl : p = (k, v) := by simpa [reads_update] using hp
    exact hv
  rw [← h.update_session hs hc (fun he => hk (congrArg Prod.fst he)) z]
  apply Probe.cons
  apply session_probe (h.accept_update s hz (.inl hw) hc hc) hf
  have hn : ¬ (update s k v v z).txn.Writes t.1 := fun h => hk (List.mem_singleton.mp h)
  rw [versions_concat, Txn.lastWrite_eq_none.mpr hn]
  exact ht

end IsolationMonitoring.Optimal.SER.Window
