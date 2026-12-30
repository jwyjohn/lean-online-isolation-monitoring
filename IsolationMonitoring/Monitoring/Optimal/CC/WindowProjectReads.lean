module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowProject

/-!
# Inference with a restricted path table

An inferred edge can give a new possible incoming path only by joining two
possible paths. Thus a closed set of sources stays closed. A new conflict for
a source needs two possible paths in opposite directions. Both sources must
belong to each closed set. `scan_trim` proves that a restriction to such a set
commutes with the scan of the external reads on a valid window.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Projection

open ManyKeys

variable {C : Finset Cell} {B : Table} {A I L : Finset Version}
  {a b x : Version} {i : Index} {t : Option ℕ} {s : ℕ} {rs : List Version}
  {H : History ℕ ℕ} {g : Graph} {r : Order}

theorem parent_iff : (a, t) ∈ Window.parents B s rs ↔
    (Sum.inl s, a, t) ∈ B ∨ ∃ y ∈ rs, (Sum.inr y, a, t) ∈ B := by
  simp [Window.parents, mem_lookup]

theorem parent_trim : (a, t) ∈ Window.parents (trim A B) s rs ↔
    (a, t) ∈ Window.parents B s rs ∧ (a ∈ A ∨ t = none) := by
  simp only [parent_iff, mem_trim]
  by_cases h : a ∈ A ∨ t = none <;> simp [h]

private theorem incoming_trim :
    a ∈ incoming (trim A B) L (Window.parents (trim A B) s rs) x ↔
      a ∈ incoming B L (Window.parents B s rs) x ∧ a ∈ A := by
  simp only [incoming, Finset.mem_filter, parent_trim, mem_lookup, mem_trim]
  by_cases h : a ∈ A <;> simp [h]

private theorem canAdd_of_incoming (hn : (x, none) ∉ Window.parents B s rs)
    (ha : a ∈ incoming B L (Window.parents B s rs) x) : CanAdd B a x := by
  obtain ⟨_, hm, he⟩ := Finset.mem_filter.mp ha
  refine canAdd_iff.mpr ⟨mt mem_lookup.mpr he, ?_⟩
  rcases parent_iff.mp hm with h | ⟨y, hy, h⟩
  · exact ⟨_, h, fun hf => hn (parent_iff.mpr (.inl hf))⟩
  · exact ⟨_, h, fun hf => hn (parent_iff.mpr (.inr ⟨y, hy, hf⟩))⟩

private theorem Closed.next (h : Closed C B A) (ha : a ∈ C.image Prod.fst)
    (hx : x ∈ C.image Prod.fst) (he : CanAdd B a x)
    (hb : a ∈ A ∨ CanAdd B x a) : x ∈ A := by
  have hsub : ({x, a} : Finset Version) ⊆ C.image Prod.fst :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr ha)
  apply h _ hsub _ (Finset.mem_insert_self _ _)
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact .inr ⟨a, by simp, he⟩
  obtain rfl := Finset.mem_singleton.mp hy
  exact hb.imp_right fun e => ⟨x, by simp, e⟩

private theorem add_spread (h : CanAdd (spread B I x) a b) :
    CanAdd B a b ∨ a ∈ I ∧ CanAdd B x b := by
  obtain ⟨hn, i, hi, hf⟩ := canAdd_iff.mp h
  have hn' := mt (fun h => mem_spread.mpr (.inl h)) hn
  have hf' := mt (fun h => mem_spread.mpr (.inl h)) hf
  rcases mem_spread.mp hi with hi | ⟨ha, k, hk, ht⟩
  · exact .inl (canAdd_iff.mpr ⟨hn', i, hi, hf'⟩)
  obtain rfl : b.1 = k := by simpa [Tag] using ht
  exact .inr ⟨ha, canAdd_iff.mpr ⟨fun e => hn (mem_spread.mpr
    (.inr ⟨ha, b.1, e, .inl rfl⟩)), i, hk, hf'⟩⟩

private theorem Closed.after_read (h : Closed C B A) (hx : x ∈ C.image Prod.fst)
    (hi : ∀ a ∈ I, CanAdd B a x) : Closed C (spread B I x) A := by
  intro U hu hs
  by_cases ha : ∃ a ∈ U, a ∈ I
  · obtain ⟨a, ha, he⟩ := ha
    have hv : insert x U ⊆ C.image Prod.fst := Finset.insert_subset hx hu
    suffices insert x U ⊆ A from fun y hy => this (Finset.mem_insert_of_mem hy)
    apply h _ hv
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact .inr ⟨a, Finset.mem_insert_of_mem ha, hi a he⟩
    refine (hs _ hy).imp_right ?_
    rintro ⟨b, hb, hg⟩
    rcases add_spread hg with h' | ⟨_, h'⟩
    · exact ⟨b, Finset.mem_insert_of_mem hb, h'⟩
    · exact ⟨x, Finset.mem_insert_self _ _, h'⟩
  · apply h U hu
    intro y hy
    exact (hs _ hy).imp_right fun ⟨b, hb, e⟩ =>
      ⟨b, hb, (add_spread e).resolve_right fun z => ha ⟨b, hb, z.1⟩⟩

private theorem reverse_path (hg : Inv H g) (hr : Extends g r)
    (hl : L ⊆ g.vers) (hrs : ∀ x ∈ rs, x ∈ L) (hx : x ∈ L)
    (ht : Tracks g L r B) (hc : ¬ conflict r (g.parents s rs) x = true)
    (ha : a ∈ incoming B L (Window.parents B s rs) x)
    (hm : (i, x, some a.1) ∈ B) (hf : (i, a, none) ∉ B) : CanAdd B x a := by
  obtain ⟨h, hp, hn⟩ := (ht.incoming hg hr hl hrs hx).mp ha
  refine canAdd_iff.mpr ⟨fun e => hc ?_, i, hm, hf⟩
  have hxa := (hits_past hg hr (hl h)).mp ((ht _ _ _).mp e).2.2
  obtain ⟨z, hz, he, haz⟩ := hits_key.mp hp
  exact hits_conflict.mp ⟨z, hz, hr.trans hxa haz,
    .inr ⟨rfl, he, fun eq => hn (eq ▸ haz)⟩⟩

private theorem spread_trim (h : Closed C B A) (hx : x ∈ C.image Prod.fst)
    (hi : ∀ a ∈ I, a ∈ C.image Prod.fst ∧ CanAdd B a x)
    (hf : ∀ a ∈ I, ∀ i, (i, x, some a.1) ∈ B → (i, a, none) ∉ B → CanAdd B x a)
    (he : ∀ a, a ∈ L ↔ a ∈ I ∧ a ∈ A) :
    spread (trim A B) L x = trim A (spread B I x) := by
  ext ⟨i, a, t⟩
  rw [mem_spread, mem_trim, mem_trim, mem_spread]
  constructor
  · rintro (⟨hm, hp⟩ | ⟨ha, k, hk, ht⟩)
    · exact ⟨.inl hm, hp⟩
    · obtain ⟨ha, hv⟩ := (he _).mp ha
      exact ⟨.inr ⟨ha, k, (mem_trim.mp hk).1, ht⟩, .inl hv⟩
  · rintro ⟨hm | ⟨ha, k, hk, ht⟩, hp⟩
    · exact .inl ⟨hm, hp⟩
    by_cases hv : (i, a, t) ∈ B
    · exact .inl ⟨hv, hp⟩
    obtain ⟨hl, hg⟩ := hi _ ha
    have hu : a ∈ A := by
      rcases hp with hp | rfl
      · exact hp
      obtain rfl : k = a.1 := by simpa [Tag] using ht
      exact h.next hx hl (hf _ ha i hk hv) (.inr hg)
    have hx' := h.next hl hx hg (.inl hu)
    exact .inr ⟨(he _).mpr ⟨ha, hu⟩, k, mem_trim.mpr ⟨hk, .inl hx'⟩, ht⟩

/-- Assume a valid graph, an extension of its order and a tracking table.
The graph contains the live versions, which include both lists of reads.
For a closed set of sources, both scans fail together or give tables related
by the same restriction. The set stays closed after a successful scan. -/
theorem scan_trim (hg : Inv H g) (hr : Extends g r)
    (hl : C.image Prod.fst ⊆ g.vers) (hrs : ∀ x ∈ rs, x ∈ C.image Prod.fst)
    (s : ℕ) (xs : List Version) (hs : ∀ x ∈ xs, x ∈ C.image Prod.fst)
    (ht : Tracks g (C.image Prod.fst) r B) (h : Closed C B A) :
    scan (C.image Prod.fst) s rs (trim A B) xs =
      (scan (C.image Prod.fst) s rs B xs).map (trim A) ∧
    ∀ D ∈ scan (C.image Prod.fst) s rs B xs, Closed C D A := by
  induction xs generalizing B r with
  | nil => simpa [scan] using h
  | cons x xs ih =>
    have hx := hs x List.mem_cons_self
    simp only [scan, parent_trim, or_true, and_true]
    split
    · simp
    next hn =>
      have hc : ¬ conflict r (g.parents s rs) x = true :=
        fun e => hn ((ht.parents hrs).mpr ⟨hx, hits_conflict.mpr e⟩)
      have he {a : Version} := canAdd_of_incoming (L := C.image Prod.fst) (a := a) hn
      rw [spread_trim h hx (fun a ha => ⟨(Finset.mem_filter.mp ha).1, he ha⟩)
        (fun a ha _ => reverse_path hg hr hl hrs hx ht hc ha) (fun _ => incoming_trim)]
      exact ih (hr.extend _ _) (fun y hy => hs y (List.mem_cons_of_mem x hy))
        (ht.spread hg hr hl hrs hx hc) (h.after_read hx fun _ => he)

end IsolationMonitoring.Optimal.CC.Window.Projection
