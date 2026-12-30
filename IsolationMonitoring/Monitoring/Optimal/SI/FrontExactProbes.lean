module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactWindow

/-!
# Probes for the minimum lags of the SI front checker

* `Inv.read_parent` tests a path to a session. A read of a parent creates a cycle
  exactly when its child reaches the session.
* `Inv.read_version` first reads a version in an unused session. The second read
  tests a path to the writer of the version.
* `Inv.read_group` first updates the newest version in an unused session. A read
  of a parent on a different key then tests a path to the reader group.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Admissible Relation OnlineChecker
open Incremental (newId)

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {d i j s : ℕ} {k u : κ} {v b z : ν} {a : Arrival κ ν} {l : List (Arrival κ ν)}
  {σ : Core κ ν} {r : Role κ} {x : TxnId}

private theorem single_read (he : a.txn.extReads = [(k, v)])
    (hv : (versions l k)[i]? = some v) :
    Reads l a u x ↔ u = k ∧ Writer l k i x := by
  constructor
  · rintro ⟨b, hb, hw⟩
    rw [he, List.mem_singleton, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨rfl, b, hv, hw⟩
  · rintro ⟨rfl, b, hb, hw⟩
    obtain rfl := Option.some.inj (hv.symm.trans hb)
    exact ⟨v, he.symm ▸ List.mem_cons_self, hw⟩

private theorem no_return (h : Acyclic (graph l)) {t : TxnId}
    (hc : (ofTrace l).toAbs.Child k x t) (hp : ReflTransGen (graph l) t x) : False :=
  h.irrefl t (TransGen.tail' hp (.inl hc.rel))

namespace Inv

variable (h : Inv d l σ)
include h

/-- A session reads the parent of the writer at lag `i`. The extension satisfies SI
exactly when this writer has no path to the session. -/
theorem read_parent (hl : updateStale d l) (hv : ((versions l k).take d)[i + 1]? = some v)
    (s : ℕ) :
    updateStale d (l ++ [OnlineChecker.Probe.readProbe s k v]) ∧
      (ofTrace (l ++ [OnlineChecker.Probe.readProbe s k v]) ⊨ .si ↔
        ¬ σ.covers (.last s) k i = true) := by
  have ha := (Admissible.updateStale.read_iff (s := s) hl).mpr (List.mem_of_getElem? hv)
  have he : (OnlineChecker.Probe.readProbe s k v).txn.extReads = [(k, v)] := rfl
  have hg := (get_version hv).2
  obtain ⟨p, hp⟩ := writer_of_get hg
  obtain ⟨w, hw⟩ := hp.newer (Nat.le_succ i)
  have hc := (h.chains (t := w) hp).mpr ⟨i, rfl, hw⟩
  have ht : Target l (OnlineChecker.Probe.readProbe s k v) w :=
    ⟨k, p, (single_read he hg).mpr ⟨rfl, hp⟩, hc⟩
  have hlast : Latest l (OnlineChecker.Probe.readProbe s k v) := fun _ _ h => nomatch h
  refine ⟨ha, ?_⟩
  rw [sat_concat ha.1 h.chains h.acyclic, and_iff_right hlast,
    h.covers hw (List.getElem?_eq_some_iff.mp hv).1 (r := .last s) rfl]
  apply not_congr
  constructor
  · rintro ⟨t, ⟨u, y, hr, hc'⟩, x, hx, hx' | ⟨b, hb⟩⟩
    · obtain ⟨rfl, hy⟩ := (single_read he hg).mp hr
      obtain rfl := hp.unique hy
      obtain rfl := h.chains.noFork _ _ _ _ hc hc'
      exact ⟨x, hx, hx'⟩
    · obtain ⟨rfl, hy⟩ := (single_read he hg).mp hr
      obtain rfl := hy.unique ((single_read he hg).mp hb).2
      exact (no_return h.acyclic hc' hx).elim
  · rintro ⟨x, hx, hx'⟩
    exact ⟨w, ht, x, hx, Or.inl hx'⟩

private theorem two_reads (ha : updateStale d (l ++ [a])) (hl : Latest l a)
    (hs : ∀ c ∈ l, c.sid ≠ a.sid) (he : a.txn.extReads = [(u, b)])
    (hb : (versions l u)[j]? = some b) (hk : ¬ a.txn.Writes k)
    (hr : r.valid d = true)
    (hg : ∀ x, (Writer l u j x ∨ Other l a x) ↔ Group l r x)
    (hv : ((versions l k).take d)[i + 1]? = some v) :
    updateStale d (l ++ [a, OnlineChecker.Probe.readProbe a.sid k v]) ∧
      (ofTrace (l ++ [a, OnlineChecker.Probe.readProbe a.sid k v]) ⊨ .si ↔
        ¬ σ.covers r k i = true) := by
  have pred (x : TxnId) : Pred l a x ↔ Writer l u j x := by
    constructor
    · rintro (⟨hx, e⟩ | ⟨_, hx⟩)
      · obtain ⟨c, hc, hc', _⟩ := exists_arrival_of_mem_ofTrace hx
        exact (hs c hc (hc'.trans e)).elim
      · exact ((single_read he hb).mp hx).2
    · exact fun hx => Or.inr ⟨u, (single_read he hb).mpr ⟨rfl, hx⟩⟩
  have sat : ofTrace (l ++ [a]) ⊨ .si := by
    refine (sat_concat ha.1 h.chains h.acyclic).mpr ⟨hl, ?_⟩
    rintro ⟨_, ⟨_, y, hy, hc⟩, x, hx, hp⟩
    obtain rfl := (((single_read he hb).mp hy).2).unique ((pred x).mp hp)
    exact no_return h.acyclic hc hx
  have hv' : ((versions (l ++ [a]) k).take d)[i + 1]? = some v := by
    simpa only [versions_concat, Txn.lastWrite_eq_none.mpr hk, Option.toList_none,
      List.nil_append] using hv
  have h' := h.update ha.1 ha.2 sat
  obtain ⟨p, hp⟩ := writer_of_get (get_version hv).2
  obtain ⟨w, hw⟩ := hp.newer (Nat.le_succ i)
  have hm : w ≠ newId l a := ne_nextId_of_mem hw.mem
  rw [show l ++ [a, OnlineChecker.Probe.readProbe a.sid k v] =
      (l ++ [a]) ++ [OnlineChecker.Probe.readProbe a.sid k v] by simp]
  obtain ⟨adm, test⟩ := h'.read_parent ha hv' a.sid
  refine ⟨adm, test.trans (not_congr ?_)⟩
  rw [h'.covers ((writer_keep ha.1 hk).mpr hw) (List.getElem?_eq_some_iff.mp hv').1
      (r := .last a.sid) rfl,
    h.covers hw (List.getElem?_eq_some_iff.mp hv).1 hr, last_new ha.1,
    graph_concat ha.1 hl, (new_node l a).reach_new, or_iff_right hm,
    ← _root_.IsolationMonitoring.Reach.or]
  simp only [_root_.IsolationMonitoring.Reach, pred, hg]

/-- An unused session reads the version of `u` at lag `j` and then the parent on `k`.
The extension satisfies SI exactly when the child has no path to the version of `u`. -/
theorem read_version (hl : updateStale d l) (hs : ∀ c ∈ l, c.sid ≠ s)
    (hb : ((versions l u).take d)[j]? = some b)
    (hv : ((versions l k).take d)[i + 1]? = some v) :
    updateStale d (l ++ [OnlineChecker.Probe.readProbe s u b,
        OnlineChecker.Probe.readProbe s k v]) ∧
      (ofTrace (l ++ [OnlineChecker.Probe.readProbe s u b,
        OnlineChecker.Probe.readProbe s k v]) ⊨ .si ↔
        ¬ σ.covers (.version u j) k i = true) := by
  have ha := (Admissible.updateStale.read_iff (s := s) hl).mpr (List.mem_of_getElem? hb)
  obtain ⟨hj, he⟩ := get_version hb
  refine h.two_reads ha (fun _ _ h => nomatch h) hs rfl he (fun h => nomatch h)
    (decide_eq_true hj) ?_ hv
  intro x
  exact or_iff_left fun ⟨_, h, _⟩ => nomatch h

/-- An unused session updates the newest version of `u` and then reads the parent on
a different key `k`. The extension satisfies SI exactly when the child has no path
to the reader group of `u`. -/
theorem read_group (hl : updateStale d l) (hs : ∀ c ∈ l, c.sid ≠ s)
    (hb : ((versions l u).take d)[0]? = some b) (hz : z ∉ versions l u)
    (hk : k ≠ u) (hv : ((versions l k).take d)[i + 1]? = some v) :
    updateStale d (l ++ [OnlineChecker.Probe.updateProbe s u b z,
        OnlineChecker.Probe.readProbe s k v]) ∧
      (ofTrace (l ++ [OnlineChecker.Probe.updateProbe s u b z,
        OnlineChecker.Probe.readProbe s k v]) ⊨ .si ↔
        ¬ σ.covers (.readers u) k i = true) := by
  have ha := Admissible.updateStale.update_probe hl (List.mem_of_getElem? hb) hz s
  have he : (OnlineChecker.Probe.updateProbe s u b z).txn.extReads = [(u, b)] := rfl
  have hu := (get_version hb).2
  have latest : Latest l (OnlineChecker.Probe.updateProbe s u b z) := by
    intro t x ht
    obtain rfl : t = u := List.mem_singleton.mp ht
    rw [single_read he hu, and_iff_right rfl]
  refine h.two_reads ha latest hs he hu (fun ht => hk (List.mem_singleton.mp ht)) rfl ?_ hv
  intro x
  constructor
  · rintro (hw | ⟨t, ht, hg⟩)
    · exact Or.inl hw
    · obtain rfl : t = u := List.mem_singleton.mp ht
      exact hg
  · exact fun hg => Or.inr ⟨u, List.mem_cons_self, hg⟩

/-- A positive path test from a writer with a parent in the window gives a member
of the target group. -/
theorem member_of_covers (hi : i + 1 < ((versions l k).take d).length)
    (hr : r.valid d = true) (hc : σ.covers r k i = true) : ∃ x, Group l r x := by
  obtain ⟨p, hp⟩ := writer_of_get (get_version (List.getElem?_eq_getElem hi)).2
  obtain ⟨w, hw⟩ := hp.newer (Nat.le_succ i)
  obtain ⟨x, _, hx⟩ := (h.covers hw hi hr).mp hc
  exact ⟨x, hx⟩

/-- For a writer with a parent in the window, the path test for the reader group of
its own key succeeds. The group contains the newest writer of the key. -/
theorem readers_self (hi : i + 1 < ((versions l k).take d).length) :
    σ.covers (.readers k) k i = true := by
  obtain ⟨p, hp⟩ := writer_of_get (get_version (List.getElem?_eq_getElem hi)).2
  obtain ⟨w, hw⟩ := hp.newer (Nat.le_succ i)
  obtain ⟨t, ht⟩ := hw.newer (Nat.zero_le _)
  exact (h.covers hw hi (r := .readers k) rfl).mpr
    ⟨t, h.chains.path hw ht (Nat.zero_le _), Or.inl ht⟩

end Inv

end IsolationMonitoring.SI.Front
