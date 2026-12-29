module

public import IsolationMonitoring.Monitoring.Optimal.CC.ManyReads
public import IsolationMonitoring.Monitoring.GoodArrival

/-!
# Versions and paths of a history

`Inv` specifies the order and the frontiers of the graph of a history. Given this invariant,
`Inv.parents` gives the frontier for the next arrival. Under `GoodArrival`, `satRel_push`
separates the inferred edges from the edges into the new transaction. With `Inv` and the
writer order after inference, `path_to_parent` shows why the frontier suffices to add a writer.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

open History Relation Staleness

/-- The saturated relation for CC. -/
abbrev satRel (H : History ℕ ℕ) := H.toAbs.saturation .cc

/-- The versions in the causal past of a session, including its own writes. -/
def Session (H : History ℕ ℕ) (s : ℕ) : Version → Prop :=
  From H fun u => ∃ p, (p ∈ H ∧ p.sid = s) ∧ ReflTransGen H.toAbs.rel u p

/-- The versions in the causal past of the writer of `x`, including its own writes. -/
def Past (H : History ℕ ℕ) (x y : Version) : Prop :=
  ∃ p, Writer H x p ∧ From H (fun u => ReflTransGen H.toAbs.rel u p) y

/-- The graph gives the versions, writer order and causal frontiers of the history. -/
structure Inv (H : History ℕ ℕ) (g : Graph) : Prop where
  /-- Each version has a writer and each last write gives a version. -/
  vers : ∀ x, x ∈ g.vers ↔ ∃ u, Writer H x u
  /-- The graph gives paths in CC saturation between writers, including paths of length zero. -/
  rep : Rep H (satRel H) g.le
  /-- The session frontiers. -/
  sess : ∀ s, Front g.le (Session H s) (g.sess s)
  /-- The version frontiers. -/
  past : ∀ x, Front g.le (Past H x) (g.past x)

/-- The transactions with a causal edge into the new transaction. -/
abbrev Par (H : History ℕ ℕ) (s : ℕ) (T : Txn ℕ ℕ) := Parent H s (newReads H T)

/-- The versions in the causal past of the new transaction, before its writes. -/
def Anc (H : History ℕ ℕ) (s : ℕ) (T : Txn ℕ ℕ) : Version → Prop :=
  From H fun u => ∃ p, Par H s T p ∧ ReflTransGen H.toAbs.rel u p

/-- The relation on the old transactions after the addition of the inferred edges. -/
def stage (H : History ℕ ℕ) (s : ℕ) (T : Txn ℕ ℕ) :=
  satRel H ⊔ Links H (Anc H s T) T.extReads

variable {H : History ℕ ℕ} {s : ℕ} {T : Txn ℕ ℕ} {g : Graph} {r : Order}
  {x y : Version} {u v p : TxnId}

theorem mem_newReads {k : ℕ} :
    (k, p) ∈ newReads H T ↔ ∃ x ∈ T.extReads, x.1 = k ∧ Writer H x p := by
  simp only [newReads, List.mem_filterMap, resolve, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, w, hw, hk, rfl⟩
    exact ⟨x, hx, hk, hw⟩
  · rintro ⟨x, hx, hk, hw⟩
    exact ⟨x, hx, p, hw, hk, rfl⟩

theorem anc_iff : Anc H s T y ↔ Session H s y ∨ ∃ x ∈ T.extReads, Past H x y := by
  constructor
  · rintro ⟨u, hu, p, hp | hp, hup⟩
    · exact Or.inl ⟨u, hu, p, hp, hup⟩
    · obtain ⟨⟨k, w⟩, hw, rfl⟩ := List.mem_map.mp hp
      obtain ⟨x, hx, _, hxw⟩ := mem_newReads.mp hw
      exact Or.inr ⟨x, hx, w, hxw, u, hu, hup⟩
  · rintro (⟨u, hu, p, hp, hup⟩ | ⟨x, hx, p, hxp, u, hu, hup⟩)
    · exact ⟨u, hu, p, Or.inl hp, hup⟩
    · exact ⟨u, hu, p, Or.inr (List.mem_map.mpr
        ⟨(x.1, p), mem_newReads.mpr ⟨x, hx, rfl, hxp⟩, rfl⟩), hup⟩

/-- With `Inv`, the union of the session frontier and the read source frontiers gives
the frontier of the causal past before the new writes. -/
theorem Inv.parents (h : Inv H g) (s : ℕ) (T : Txn ℕ ℕ) :
    Front g.le (Anc H s T) (g.parents s T.extReads) := by
  intro z
  simp only [Graph.parents, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
    h.sess s z, h.past _ z, anc_iff]
  constructor
  · rintro (⟨y, hy, hk, hz⟩ | ⟨x, hx, y, hy, hk, hz⟩)
    · exact ⟨y, Or.inl hy, hk, hz⟩
    · exact ⟨y, Or.inr ⟨x, hx, hy⟩, hk, hz⟩
  · rintro ⟨y, hy | ⟨x, hx, hy⟩, hk, hz⟩
    · exact Or.inl ⟨y, hy, hk, hz⟩
    · exact Or.inr ⟨x, hx, y, hy, hk, hz⟩

/-- Under `GoodArrival`, saturation after an arrival consists of `stage` and the edges from
the parents to the new transaction. -/
theorem satRel_push (ha : GoodArrival H s T) :
    satRel (H.push s T) = stage H s T ⊔ fun u v => Par H s T u ∧ v = H.nextId s := by
  have hd := Differentiated.of_le (le_push H s T) ha.diff
  unfold satRel
  rw [saturation_push (le_refl _) ha]
  funext u v
  refine propext ?_
  constructor
  · rintro (h | h | ⟨j, k, hj, hne, hw, p, hp, hup⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · obtain ⟨x, hx, hk, hv⟩ := mem_newReads.mp (List.mem_of_getElem? hj)
      obtain ⟨b, hb⟩ := exists_writer_of_writes hd hw
      have hy : Writer H (k, b) u := hb
      exact Or.inl (Or.inr ⟨x, hx, hv, (k, b), ⟨u, hy, p, hp, hup⟩, hk.symm,
        fun e => hne (writer_unique (e ▸ hy) hv), hy⟩)
  · rintro ((h | ⟨x, hx, hv, y, ⟨w, hw, p, hp, hwp⟩, hk, hn, hu⟩) | h)
    · exact Or.inl h
    · obtain rfl := writer_unique hu hw
      obtain ⟨j, hj⟩ := List.getElem?_of_mem (mem_newReads.mpr ⟨x, hx, rfl, hv⟩)
      refine Or.inr (Or.inr ⟨j, x.1, hj, fun e => hn (version_unique (e ▸ hu) hv hk),
        ?_, p, hp, hwp⟩)
      rw [← hk]
      exact Txn.writes_of_lastWrite (lastWrite_of_writer? hu)
    · exact Or.inr (Or.inl h)

theorem stage_mem (h : stage H s T u v) : u ∈ H ∧ v ∈ H := by
  rcases h with h | ⟨_, _, hv, _, _, _, _, hu⟩
  · exact mem_of_saturation h
  · exact ⟨mem_of_writer? hu, mem_of_writer? hv⟩

theorem acyclic_push_iff (ha : GoodArrival H s T) :
    Acyclic (satRel (H.push s T)) ↔ Acyclic (stage H s T) := by
  rw [satRel_push ha]
  refine ⟨Acyclic.mono le_sup_left, fun h => acyclic_sup_of_no_out (t := H.nextId s) h
    (fun _ _ he => he.2) (fun _ he => nextId_notMem _ _ (stage_mem he).1) ?_⟩
  exact fun _ he => nextId_notMem _ _ he.1.mem

theorem stage_cases (h : stage H s T u v) :
    H.toAbs.rel u v ∨ ∃ y, Writer H y v := by
  rcases h with (h | h) | ⟨x, _, hv, _⟩
  · exact Or.inl h
  · obtain ⟨t, k, hwr, _⟩ := AbsHistory.inferred_cc_iff.mp h
    obtain ⟨b, _, hb⟩ := mem_toAbs_reads.mp hwr
    exact Or.inr ⟨(k, b), hb⟩
  · exact Or.inr ⟨x, hv⟩

/-- If a writer reaches `p` in `stage`, it reaches a writer with a causal path to `p`.
Either path can have length zero. The causal path can pass through other writers. -/
theorem last_writer (hx : Writer H x u) (h : ReflTransGen (stage H s T) u p) :
    ∃ y v, Writer H y v ∧ ReflTransGen (stage H s T) u v ∧ ReflTransGen H.toAbs.rel v p := by
  induction h with
  | refl => exact ⟨x, u, hx, .refl, .refl⟩
  | tail h e ih =>
    rcases stage_cases e with he | ⟨y, hy⟩
    · obtain ⟨y, v, hy, huv, hvp⟩ := ih
      exact ⟨y, v, hy, huv, hvp.tail he⟩
    · exact ⟨y, _, hy, h.tail e, .refl⟩

theorem Rep.mono {R R' : TxnId → TxnId → Prop} {r' : Order}
    (h : Rep H R r) (h' : Rep H R' r') (hm : R ≤ R') (x y : Version)
    (hxy : r x y = true) : r' x y = true := by
  obtain ⟨u, v, hu, hv, huv⟩ := (h x y).mp hxy
  exact (h'.path hu hv).mpr (ReflTransGen.mono hm _ _ huv)

/-- Assume `Inv H g` and let `r` represent writer paths in `stage H s T`. The writer of `x`
reaches a parent in `stage` exactly when `r` relates `x` to a member of the frontier. -/
theorem path_to_parent (h : Inv H g)
    (hr : Rep H (stage H s T) r) (hx : Writer H x u) :
    (∃ p, Par H s T p ∧ ReflTransGen (stage H s T) u p) ↔
      ∃ y ∈ g.parents s T.extReads, r x y = true := by
  constructor
  · rintro ⟨p, hp, hup⟩
    obtain ⟨y, v, hy, huv, hvp⟩ := last_writer hx hup
    exact ⟨y, (h.parents s T).mem h.rep hy ⟨v, hy, p, hp, hvp⟩, (hr.path hx hy).mpr huv⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨z, ⟨v, hv, p, hp, hvp⟩, _, hyz⟩ := (h.parents s T y).mp hy
    have hxz := hr.trans hxy (h.rep.mono hr le_sup_left _ _ hyz)
    exact ⟨p, hp, ((hr.path hx hv).mp hxz).trans
      (ReflTransGen.mono (fun _ _ he => Or.inl (Or.inl he)) _ _ hvp)⟩

end IsolationMonitoring.Optimal.CC.ManyKeys
