module

public import IsolationMonitoring.Monitoring.Optimal.SER.Model

/-!
# Correctness of the port checker

`Model.add` proves the update of each entry of the state. `run_spec` gives the relation
between the state and the dependency graph on inputs without a late writer.
`monitors` and `monitors_noBlindOverwrite` use the graph form of Serializability on
`resolvedUpdate` and `noBlindOverwrite`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open History Admissible Relation
open Rel (Link)

variable {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {c : Core}

namespace Model

variable (m : Model (ofTrace l) c) (h : noLateWriter (l ++ [a]))
include m h

theorem intoNew (hf : ¬ c.fork a = true) (t : Version) :
    c.intoNew a t = true ↔ Link (ofTrace l).toAbs.serGraph (Target (ofTrace l) t)
      (fun u => (ofTrace (l ++ [a])).toAbs.serGraph u (fresh l a)) := by
  simp only [Core.intoNew, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, m.reach]
  constructor
  · rintro (⟨u, v, hu, hv, hp⟩ | ⟨x, hr, ⟨u, v, hu, hv, hp⟩ | ⟨hw, u, v, hu, hv, hp⟩⟩)
    · exact ⟨u, v, hu, (m.incoming h hf).mpr (.inl hv), hp⟩
    · exact ⟨u, v, hu, (m.incoming h hf).mpr (.inr ⟨x, hr, .inl hv⟩), hp⟩
    exact ⟨u, v, hu, (m.incoming h hf).mpr (.inr ⟨x, hr, .inr ⟨hw, hv⟩⟩), hp⟩
  · rintro ⟨u, v, hu, hv, hp⟩
    rcases (m.incoming h hf).mp hv with hs | ⟨x, hr, hw | ⟨hw, hg⟩⟩
    · exact .inl ⟨u, v, hu, hs, hp⟩
    · exact .inr ⟨x, hr, .inl ⟨u, v, hu, hw, hp⟩⟩
    exact .inr ⟨x, hr, .inr ⟨hw, u, v, hu, hg, hp⟩⟩

omit m in
theorem link_outgoing (q : TxnId → Prop) :
    (∃ t ∈ a.txn.extReads, Link (ofTrace l).toAbs.serGraph (Target (ofTrace l) t) q) ↔
      Link (ofTrace l).toAbs.serGraph
        ((ofTrace (l ++ [a])).toAbs.serGraph (fresh l a)) q := by
  constructor
  · rintro ⟨t, ht, u, v, hu, hv, hp⟩
    exact ⟨u, v, (outgoing h).mpr ⟨t, ht, hu⟩, hv, hp⟩
  · rintro ⟨u, v, hu, hv, hp⟩
    obtain ⟨t, ht, hu⟩ := (outgoing h).mp hu
    exact ⟨t, ht, u, v, hu, hv, hp⟩

theorem fromNew (q : Src) :
    c.fromNew a q = true ↔ Link (ofTrace l).toAbs.serGraph
      ((ofTrace (l ++ [a])).toAbs.serGraph (fresh l a)) (Source (ofTrace l) q) := by
  simp only [Core.fromNew, List.any_eq_true, m.reach, link_outgoing h]

/-- Let the old graph be acyclic and the extended input have no late writer.
Both tests return false exactly when the extended graph is acyclic. -/
theorem accepted_iff (ha : Acyclic (ofTrace l).toAbs.serGraph) :
    (¬ (c.fork a || c.cycle a) = true) ↔ Acyclic (ofTrace (l ++ [a])).toAbs.serGraph := by
  rw [Bool.or_eq_true, not_or]
  have key (hf : ¬ c.fork a = true) :
      (¬ c.cycle a = true) ↔ Acyclic (ofTrace (l ++ [a])).toAbs.serGraph := by
    simp only [Core.cycle, List.any_eq_true, m.intoNew h hf, link_outgoing h,
      (extension h).acyclic_iff ha]
  exact ⟨fun ⟨hf, hc⟩ => (key hf).mp hc, fun hs =>
    ⟨m.not_fork h hs, (key (m.not_fork h hs)).mpr hs⟩⟩

/-- If the extended input has no late writer and the step gives no fork, the new state
records the versions, children and paths of the extended history. -/
theorem add (hf : ¬ c.fork a = true) : Model (ofTrace (l ++ [a])) (c.add a) where
  known x := by
    simp only [Core.known_add, Bool.or_eq_true, decide_eq_true_eq, m.known,
      writer?_ofTrace_concat_isSome_iff]
  closed _ := m.closed_add h
  reach t q := by
    rw [(extension h).link_iff (fun _ => m.target h) (fun _ => m.source h)
      (fun ht => nextId_notMem _ _ ht.mem) (fun hs => nextId_notMem _ _ hs.mem)]
    simp only [Core.reach_add, Bool.and_eq_true, Bool.or_eq_true, m.reach, m.intoNew h hf,
      m.fromNew h]

end Model

theorem model_empty : Model ∅ Core.empty where
  known x := by
    rw [Option.isSome_iff_exists]
    exact ⟨fun h => (by cases h), fun ⟨u, hw⟩ => absurd (mem_of_writer? hw) (notMem_empty u)⟩
  closed _ := ⟨fun h => (by cases h), fun ⟨u, hu⟩ => absurd hu.mem (notMem_empty u)⟩
  reach _ _ := ⟨fun h => (by cases h), fun ⟨u, _, hu, _⟩ => absurd hu.mem (notMem_empty u)⟩

theorem acyclic_empty : Acyclic (∅ : History ℕ ℕ).toAbs.serGraph := by
  refine acyclic_iff.mpr fun u h => ?_
  obtain ⟨v, (hs | hw) | ha, -⟩ := TransGen.head'_iff.mp h
  · exact notMem_empty u (History.so.mem_left hs)
  · obtain ⟨x, hw, -⟩ := wr_iff.mp hw
    exact notMem_empty u (mem_of_writer? hw)
  · obtain ⟨x, hr, -⟩ := anti_iff.mp ha
    exact notMem_empty u hr.mem

/-- On inputs without a late writer, the checker accepts exactly the acyclic graphs.
On acceptance, it stores the paths between the ports of the graph. -/
theorem run_spec (hl : noLateWriter l) :
    (serChecker.run l = none → ¬ Acyclic (ofTrace l).toAbs.serGraph) ∧
      ∀ c, serChecker.run l = some c →
        Acyclic (ofTrace l).toAbs.serGraph ∧ Model (ofTrace l) c := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun h => absurd h (Option.some_ne_none Core.empty), fun c h => ?_⟩
    obtain rfl : Core.empty = c := Option.some.inj h
    exact ⟨acyclic_empty, model_empty⟩
  | append_singleton l a ih =>
    obtain ⟨hn, hs⟩ := ih (hl.of_prefix (List.prefix_append _ _))
    cases hr : serChecker.run l with
    | none =>
      rw [run_concat_of_none hr]
      exact ⟨fun _ ha => hn hr (Acyclic.mono (extension hl).mono ha), fun _ h => by cases h⟩
    | some c =>
      obtain ⟨ha, m⟩ := hs _ hr
      rw [run_concat_of_some hr, Core.step]
      split
      · rename_i hb
        exact ⟨fun _ h => (m.accepted_iff hl ha).mpr h hb, fun _ h => by cases h⟩
      · rename_i hb
        refine ⟨fun h => (by cases h), fun c' he => ?_⟩
        obtain rfl := Option.some.inj he
        exact ⟨(m.accepted_iff hl ha).mp hb, m.add hl (fun hf => hb (by simp [hf]))⟩

/-- The port checker is correct for SER on `resolvedUpdate`, including reads without writers. -/
theorem monitors : serChecker.Monitors .ser resolvedUpdate := by
  intro l hl
  rw [hl.sat_ser_iff]
  change (serChecker.run l : Option Core).isSome = true ↔ _
  obtain ⟨hn, hs⟩ := run_spec hl.1
  cases hr : serChecker.run l with
  | none => exact ⟨fun h => (by cases h), fun ha => absurd ha (hn hr)⟩
  | some c => exact ⟨fun _ => (hs _ hr).1, fun _ => rfl⟩

/-- The port checker is correct for SER on the writer-first set `noBlindOverwrite`. -/
theorem monitors_noBlindOverwrite : serChecker.Monitors .ser noBlindOverwrite :=
  monitors.mono fun _ h => h.resolvedUpdate

end IsolationMonitoring.Optimal.SER
