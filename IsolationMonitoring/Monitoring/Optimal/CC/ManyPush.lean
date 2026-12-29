module

public import IsolationMonitoring.Monitoring.Optimal.CC.ManyModel
public import IsolationMonitoring.Monitoring.Optimal.CC.Model

/-!
# The writes of one arrival

Assume `Inv H g` and `GoodArrival H s T`. Given the writer order after inference,
`addWriter_rep` proves the formula for the order of the writers after the arrival.
`Front.close_union` updates a frontier when the order grows and new versions enter the past.
`Inv.push` proves that the new graph describes the history after the arrival.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

open History Relation Staleness
open Txn (writes mem_writes)

variable {H : History ℕ ℕ} {s : ℕ} {T : Txn ℕ ℕ} {g : Graph} {r : Order}
  {x y : Version} {u v p : TxnId}

theorem writer_push (ha : GoodArrival H s T) :
    Writer (H.push s T) x u ↔ Writer H x u ∨ x ∈ writes T ∧ u = H.nextId s := by
  unfold Writer
  rw [writer?_eq_some_iff ha.diff, writer?_eq_some_iff
    (Differentiated.of_le (le_push H s T) ha.diff), mem_push, mem_writes]
  constructor
  · rintro ⟨hu | rfl, hw⟩
    · exact Or.inl ⟨hu, by rwa [txn_push_of_mem s T hu] at hw⟩
    · exact Or.inr ⟨by rwa [txn_push_nextId] at hw, rfl⟩
  · rintro (⟨hu, hw⟩ | ⟨hw, rfl⟩)
    · exact ⟨Or.inl hu, by rwa [txn_push_of_mem s T hu]⟩
    · exact ⟨Or.inr rfl, by rwa [txn_push_nextId]⟩

theorem new_not_old (ha : GoodArrival H s T) (hx : x ∈ writes T) (hu : Writer H x u) : False :=
  ne_nextId_of_mem (mem_of_writer? hu) (writer_unique ((writer_push ha).mpr (Or.inl hu))
    ((writer_push ha).mpr (Or.inr ⟨hx, rfl⟩)))

theorem sat_path_push (ha : GoodArrival H s T) :
    ReflTransGen (satRel (H.push s T)) u v ↔ ReflTransGen (stage H s T) u v ∨
      (∃ p, Par H s T p ∧ ReflTransGen (stage H s T) u p) ∧ v = H.nextId s := by
  rw [satRel_push ha, reflTransGen_iff_eq_or_transGen, transGen_sup_into
    (fun _ h => nextId_notMem _ _ (stage_mem h).1) (fun h => nextId_notMem _ _ h.mem),
    reflTransGen_iff_eq_or_transGen, or_assoc]

theorem stage_to_new (h : ReflTransGen (stage H s T) u (H.nextId s)) : u = H.nextId s := by
  rcases reflTransGen_iff_eq_or_transGen.mp h with e | h
  · exact e.symm
  obtain ⟨_, _, he⟩ := TransGen.tail'_iff.mp h
  exact (nextId_notMem _ _ (stage_mem he).2).elim

theorem new_to_old (ha : GoodArrival H s T)
    (h : ReflTransGen (satRel (H.push s T)) (H.nextId s) u) : u = H.nextId s := by
  rcases (sat_path_push ha).mp h with h | h
  · rcases reflTransGen_iff_eq_or_transGen.mp h with e | h
    · exact e
    obtain ⟨_, he, _⟩ := TransGen.head'_iff.mp h
    exact (nextId_notMem _ _ (stage_mem he).1).elim
  · exact h.2

/-- Assume `Inv H g` and `GoodArrival H s T`. Let `r` represent writer paths after inference.
Then `addWriter` gives all writer paths in CC saturation after the arrival. -/
theorem addWriter_rep (h : Inv H g) (ha : GoodArrival H s T) (hr : Rep H (stage H s T) r) :
    Rep (H.push s T) (satRel (H.push s T))
      (addWriter r (g.parents s T.extReads) (writes T)) := by
  intro a b
  simp only [addWriter_apply, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hab | ⟨hb, ha' | ⟨y, hy, hay⟩⟩)
    · obtain ⟨u, v, hu, hv, huv⟩ := (hr a b).mp hab
      exact ⟨u, v, (writer_push ha).mpr (Or.inl hu), (writer_push ha).mpr (Or.inl hv),
        (sat_path_push ha).mpr (Or.inl huv)⟩
    · exact ⟨_, _, (writer_push ha).mpr (Or.inr ⟨ha', rfl⟩),
        (writer_push ha).mpr (Or.inr ⟨hb, rfl⟩), .refl⟩
    · obtain ⟨u, _, hu, _, _⟩ := (hr a y).mp hay
      exact ⟨u, _, (writer_push ha).mpr (Or.inl hu), (writer_push ha).mpr (Or.inr ⟨hb, rfl⟩),
        (sat_path_push ha).mpr (Or.inr ⟨(path_to_parent h hr hu).mpr ⟨y, hy, hay⟩, rfl⟩)⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    rcases (writer_push ha).mp hv with hb | ⟨hb, rfl⟩
    · have hn : v ≠ H.nextId s := ne_nextId_of_mem (mem_of_writer? hb)
      rcases (writer_push ha).mp hu with hx | ⟨_, rfl⟩
      · exact Or.inl ((hr.path hx hb).mpr
          (((sat_path_push ha).mp huv).resolve_right fun he => hn he.2))
      · exact (hn (new_to_old ha huv)).elim
    · refine Or.inr ⟨hb, ?_⟩
      rcases (writer_push ha).mp hu with hx | ⟨hx, _⟩
      · rcases (sat_path_push ha).mp huv with h' | ⟨h', _⟩
        · exact (ne_nextId_of_mem (mem_of_writer? hx) (stage_to_new h')).elim
        · exact Or.inr ((path_to_parent h hr hx).mp h')
      · exact Or.inl hx

/-- The versions in the causal past of a transaction, including its writes. -/
def Before (H : History ℕ ℕ) (p : TxnId) : Version → Prop :=
  From H fun u => ReflTransGen H.toAbs.rel u p

theorem before_old (ha : GoodArrival H s T) (hp : p ∈ H) :
    Before (H.push s T) p y ↔ Before H p y := by
  have hn : p ≠ H.nextId s := ne_nextId_of_mem hp
  constructor
  · rintro ⟨u, hu, hup⟩
    rcases (writer_push ha).mp hu with hu | ⟨_, rfl⟩
    · exact ⟨u, hu, (reflTransGen_rel_push_of_ne ha hn).mp hup⟩
    · rcases hup.cases_head with e | ⟨_, he, _⟩
      · exact (hn e.symm).elim
      · exact (not_rel_push_nextId ha he).elim
  · rintro ⟨u, hu, hup⟩
    exact ⟨u, (writer_push ha).mpr (Or.inl hu), (reflTransGen_rel_push_of_ne ha hn).mpr hup⟩

theorem before_new (ha : GoodArrival H s T) :
    Before (H.push s T) (H.nextId s) y ↔ Anc H s T y ∨ y ∈ writes T := by
  constructor
  · rintro ⟨u, hu, hup⟩
    rcases (writer_push ha).mp hu with hu | ⟨hy, _⟩
    · have hn : u ≠ H.nextId s := ne_nextId_of_mem (mem_of_writer? hu)
      have he := (reflTransGen_iff_eq_or_transGen.mp hup).resolve_left hn.symm
      rcases (transGen_rel_push ha).mp he with h | ⟨h, _⟩
      · exact (nextId_notMem _ _ (mem_of_transGen_rel h).2).elim
      · exact Or.inl ⟨u, hu, h⟩
    · exact Or.inr hy
  · rintro (⟨u, hu, h⟩ | hy)
    · exact ⟨u, (writer_push ha).mpr (Or.inl hu),
        ((transGen_rel_push ha).mpr (Or.inr ⟨h, rfl⟩)).to_reflTransGen⟩
    · exact ⟨_, (writer_push ha).mpr (Or.inr ⟨hy, rfl⟩), .refl⟩

theorem past_push (ha : GoodArrival H s T) (x : Version) :
    Past (H.push s T) x =
      if x ∈ writes T then fun y => Anc H s T y ∨ y ∈ writes T else Past H x := by
  funext y
  split
  next hx =>
    have hw : Writer (H.push s T) x (H.nextId s) := (writer_push ha).mpr (Or.inr ⟨hx, rfl⟩)
    refine propext ⟨?_, fun h => ⟨_, hw, (before_new ha).mpr h⟩⟩
    rintro ⟨p, hp, h⟩
    obtain rfl := writer_unique hp hw
    exact (before_new ha).mp h
  next hx =>
    refine propext ⟨?_, ?_⟩
    · rintro ⟨p, hp, h⟩
      have hp' := ((writer_push ha).mp hp).resolve_right fun h => hx h.1
      exact ⟨p, hp', (before_old ha (mem_of_writer? hp')).mp h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, (writer_push ha).mpr (Or.inl hp), (before_old ha (mem_of_writer? hp)).mpr h⟩

theorem session_iff {t : ℕ} :
    Session H t y ↔ ∃ p, (p ∈ H ∧ p.sid = t) ∧ Before H p y := by
  constructor
  · rintro ⟨u, hu, p, hp, hup⟩
    exact ⟨p, hp, u, hu, hup⟩
  · rintro ⟨p, hp, u, hu, hup⟩
    exact ⟨u, hu, p, hp, hup⟩

theorem session_push (ha : GoodArrival H s T) (t : ℕ) :
    Session (H.push s T) t =
      if t = s then fun y => Anc H s T y ∨ y ∈ writes T else Session H t := by
  funext y
  refine propext ?_
  rw [session_iff]
  split
  next e =>
    subst t
    refine ⟨?_, fun h => ⟨_, ⟨mem_push.mpr (Or.inr rfl), rfl⟩, (before_new ha).mpr h⟩⟩
    rintro ⟨p, ⟨hp, hs⟩, h⟩
    rcases mem_push.mp hp with hp | rfl
    · exact Or.inl (anc_iff.mpr (Or.inl (session_iff.mpr
        ⟨p, ⟨hp, hs⟩, (before_old ha hp).mp h⟩)))
    · exact (before_new ha).mp h
  next e =>
    rw [session_iff]
    constructor
    · rintro ⟨p, ⟨hp, hs⟩, h⟩
      rcases mem_push.mp hp with hp | rfl
      · exact ⟨p, ⟨hp, hs⟩, (before_old ha hp).mp h⟩
      · exact (e hs.symm).elim
    · rintro ⟨p, ⟨hp, hs⟩, h⟩
      exact ⟨p, ⟨mem_push.mpr (Or.inl hp), hs⟩, (before_old ha hp).mpr h⟩

theorem vers_push (h : Inv H g) (ha : GoodArrival H s T) (x : Version) :
    x ∈ g.vers ∪ writes T ↔ ∃ u, Writer (H.push s T) x u := by
  simp only [Finset.mem_union, h.vers, writer_push ha, exists_or, exists_eq_right]

/-- Assume `Inv H g` and `GoodArrival H s T`. Let the new writer order `r` extend the old one.
Let each member of `A` have an old writer and let `P` be the old frontier of `A`. For any `W`,
closing `P ∪ W` under `r` gives the frontier of `fun i => A i ∨ i ∈ W`. The closure contains
only versions with writers in the new history. -/
theorem Front.close_union {A : Version → Prop} {P : Finset Version}
    (hp : Front g.le A P) (h : Inv H g) (ha : GoodArrival H s T)
    (hr : Rep (H.push s T) (satRel (H.push s T)) r)
    (hm : ∀ i j, g.le i j = true → r i j = true)
    (hv : ∀ i, A i → ∃ u, Writer H i u) (W : Finset Version) :
    Front r (fun i => A i ∨ i ∈ W) (close (g.vers ∪ writes T) r (P ∪ W)) := by
  intro i
  rw [close, Finset.mem_filter]
  constructor
  · rintro ⟨_, j, hj, hk, hij⟩
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨z, hz, hk', hjz⟩ := (hp j).mp hj
      exact ⟨z, Or.inl hz, hk'.trans hk, hr.trans hij (hm _ _ hjz)⟩
    · exact ⟨j, Or.inr hj, hk, hij⟩
  · rintro ⟨j, hj, hk, hij⟩
    obtain ⟨u, _, hu, _, _⟩ := (hr i j).mp hij
    refine ⟨(vers_push h ha i).mpr ⟨u, hu⟩, j, Finset.mem_union.mpr ?_, hk, hij⟩
    refine hj.imp_left fun hj => ?_
    obtain ⟨_, hw⟩ := hv j hj
    exact hp.mem h.rep hw hj

/-- Assume `Inv H g` and `GoodArrival H s T`. If `r` represents writer paths in `stage H s T`,
the graph after `push` satisfies `Inv` for the new history. -/
theorem Inv.push (h : Inv H g) (ha : GoodArrival H s T) (hr : Rep H (stage H s T) r) :
    Inv (H.push s T) (g.push s (g.parents s T.extReads) (writes T) r) := by
  have hr' := addWriter_rep h ha hr
  have hm : ∀ i j, g.le i j = true →
      addWriter r (g.parents s T.extReads) (writes T) i j = true := by
    intro i j hij
    simp [addWriter_apply, h.rep.mono hr le_sup_left i j hij]
  have hnew := (h.parents s T).close_union h ha hr' hm
    (fun _ ⟨u, hu, _⟩ => ⟨u, hu⟩) (writes T)
  refine ⟨vers_push h ha, hr', fun t => ?_, fun x => ?_⟩
  · rw [session_push ha, Graph.sess_push]
    dsimp only [Graph.push]
    split
    · exact hnew
    · simpa using (h.sess t).close_union h ha hr' hm (fun _ ⟨u, hu, _⟩ => ⟨u, hu⟩) ∅
  · rw [past_push ha, Graph.past_push]
    dsimp only [Graph.push]
    split
    · exact hnew
    · simpa using (h.past x).close_union h ha hr' hm
        (fun _ ⟨_, _, u, hu, _⟩ => ⟨u, hu⟩) ∅

end IsolationMonitoring.Optimal.CC.ManyKeys
