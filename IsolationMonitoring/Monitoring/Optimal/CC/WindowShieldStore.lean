module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldReads

/-!
# Covered tags after a write

When a last source stays in the window, the transaction has no last write
of its key. Each new supplier then had a witness before the write.
If a covered tag reaches a new writer, all the suppliers also reach it.
`Related.store` proves that the two updated tables still differ only by
covered tags.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Shield

open ManyKeys
open Projection (Room parent_iff)

variable {d s k : ℕ} {C : Finset Cell} {B D : Table} {a b : Version} {i j : Index}
  {W L : Finset Version} {rs : List Version} {T : Txn ℕ ℕ} {t : Option ℕ}

/-- If a source without room stays live and is not a new version, its key
has no write in this transaction. -/
theorem untouched (ha : a ∈ (slide d C T).image Prod.fst) (hw : a ∉ T.writes)
    (hr : ¬ Room d C a) : ¬ T.Writes a.1 := by
  intro he
  obtain ⟨⟨x, n⟩, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ht, ⟨u, hu, hn⟩ | ⟨hm, _⟩⟩ := mem_slide.mp hx
  · rw [ite_eq_left he] at hn
    exact hr ⟨_, hu, rfl, hn.symm ▸ ht⟩
  · exact hw hm

/-- Each cell of a key without a write has the same lag as before. -/
theorem cell_untouched (h : ¬ T.Writes a.1) (n : ℕ) :
    (a, n) ∈ slide d C T ↔ n < d ∧ (a, n) ∈ C := by
  have hn : a ∉ T.writes := fun m => h (Txn.writes_of_lastWrite (Txn.mem_writes.mp m))
  simp [mem_slide, h, hn]

/-- On a key without a write, a version with room after the step had room before it. -/
theorem room_untouched (h : ¬ T.Writes a.1) :
    Room d (slide d C T) a ↔ Room d C a := by
  constructor
  · rintro ⟨⟨b, n⟩, hm, rfl, hn⟩
    exact ⟨_, ((cell_untouched h _).mp hm).2, rfl, hn⟩
  · rintro ⟨⟨b, n⟩, hm, rfl, hn⟩
    exact ⟨(b, n), (cell_untouched h _).mpr ⟨by change n + 1 < d at hn; omega, hm⟩,
      rfl, hn⟩

private theorem Last.slide (h : Last d C a) (hw : ¬ T.Writes a.1) :
    Last d (Window.slide d C T) a := by
  refine ⟨mt (room_untouched hw).mp h.1, ?_⟩
  intro b hb he hk
  have hw' : ¬ T.Writes b.1 := hk.symm ▸ hw
  apply (room_untouched hw').mpr
  apply h.2 _ _ he hk
  exact (Finset.mem_union.mp (slide_subset hb)).resolve_right
    fun hm => hw' (Txn.writes_of_lastWrite (Txn.mem_writes.mp hm))

/-- A supplier of a live source after a row update already supplied that
source before the update if the update has no write of the source key. -/
theorem supplier_store (h : Supplies (store B s rs W L) b a)
    (ha : a ∈ L) (hw : ∀ z ∈ W, z.1 ≠ a.1) : Supplies B b a := by
  obtain ⟨hne, j, hm, hn⟩ := supplies_iff.mp h
  obtain ⟨hi, hb, he⟩ := mem_replaceRows.mp hm
  apply supplies_iff.mpr
  split at he
  next hidx =>
    have hf : (a, none) ∉ parents B s rs := by
      intro hh
      exact hn (mem_replaceRows.mpr ⟨hi, ha, by
        rw [ite_eq_left hidx]
        exact mem_written.mpr (.inl hh)⟩)
    rcases mem_written.mp he with hp | ⟨_, z, hz, ht⟩
    · rcases parent_iff.mp hp with h | ⟨x, hx, h⟩
      · exact ⟨hne, _, h, fun m => hf (parent_iff.mpr (.inl m))⟩
      · exact ⟨hne, _, h, fun m => hf (parent_iff.mpr (.inr ⟨x, hx, m⟩))⟩
    · exact (hw z hz (by simpa [Tag, eq_comm] using ht)).elim
  next hidx =>
    exact ⟨hne, j, he, fun m => hn (mem_replaceRows.mpr ⟨hi, ha, by
      rwa [ite_eq_right hidx]⟩)⟩

private theorem Isolated.store (h : Isolated B k) (hw : ∀ z ∈ W, z.1 ≠ k) :
    Isolated (Window.store B s rs W L) k := by
  rintro ⟨i, a, t⟩ hm he
  change t = some k at he
  subst t
  obtain ⟨_, _, hu⟩ := mem_replaceRows.mp hm
  split at hu
  · rcases mem_written.mp hu with hp | ⟨_, z, hz, ht⟩
    · exact h.parent hp
    · exact (hw z hz (by simpa [Tag, eq_comm] using ht)).elim
  · exact h _ hu rfl

private theorem stored_sub (h : Related d C B D) :
    store D s rs W L ⊆ store B s rs W L := by
  rintro ⟨i, a, t⟩ hm
  obtain ⟨hi, ha, he⟩ := mem_replaceRows.mp hm
  refine mem_replaceRows.mpr ⟨hi, ha, ?_⟩
  split at he
  next hit =>
    rw [ite_eq_left hit]
    exact mem_written.mpr ((mem_written.mp he).imp (fun e => h.parent_sub e)
      fun ⟨hw, hh⟩ => ⟨hw.imp_right (fun e => Finset.image_mono _ h.parent_sub e), hh⟩)
  next miss =>
    rw [ite_eq_right miss]
    exact h.sub he

private theorem from_row (hm : (j, a, t) ∈ B)
    (hj : j = Sum.inl s ∨ ∃ z ∈ rs, j = Sum.inr z) : (a, t) ∈ parents B s rs := by
  rcases hj with rfl | ⟨z, hz, rfl⟩
  · exact parent_iff.mpr (.inl hm)
  · exact parent_iff.mpr (.inr ⟨z, hz, hm⟩)

private theorem Guard.store {C' : Finset Cell} (hg : Guard C B j a)
    (hi : keep (C'.image Prod.fst) i = true) (ha : a ∈ C'.image Prod.fst)
    (hl : C'.image Prod.fst ⊆ C.image Prod.fst ∪ W) (hw : ∀ z ∈ W, z.1 ≠ a.1)
    (he : Isolated B a.1)
    (hj : if i ∈ indices s W then j = Sum.inl s ∨ ∃ z ∈ rs, j = Sum.inr z else j = i) :
    Guard C' (Window.store B s rs W (C'.image Prod.fst)) i a := by
  let L := C'.image Prod.fst
  have old (b) (hb : b ∈ L) (hk : b.1 = a.1) : b ∈ C.image Prod.fst :=
    (Finset.mem_union.mp (hl hb)).resolve_right (fun m => hw _ m hk)
  have carry (b) (hb : b ∈ L) (hm : (j, b, none) ∈ B) :
      (i, b, none) ∈ Window.store B s rs W L := by
    refine mem_replaceRows.mpr ⟨hi, hb, ?_⟩
    split at hj
    next hit =>
      rw [ite_eq_left hit]
      exact mem_written.mpr (.inl (from_row hm hj))
    next miss => rw [ite_eq_right miss, ← hj]; exact hm
  refine ⟨?_, fun b hb hk => ?_, fun b hb hs => ?_⟩
  · split at hj
    next hit =>
      rcases Finset.mem_insert.mp hit with rfl | h
      · rfl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      simp [Outside, hw b hb]
    · exact hj ▸ hg.1
  · rcases hg.2.1 b (old b hb hk) hk with hm | hm
    · have hn : b ∉ W := fun m => hw b m hk
      exact .inl (mem_replaceRows.mpr ⟨by simp [keep, hb], ha, by simp [indices, hn, hm]⟩)
    · exact .inr (carry _ hb hm)
  · have hs' := supplier_store hs ha hw
    obtain ⟨_, _, hm, _⟩ := supplies_iff.mp hs'
    exact carry _ hb (hg.2.2 b (old b hb (he _ hm rfl)) hs')

private theorem Covered.store {u : ℕ} (h : Covered d C B j a k)
    (hi : keep ((slide d C T).image Prod.fst) i = true)
    (ha : a ∈ (slide d C T).image Prod.fst) (hf : a ∉ T.writes)
    (hj : u = a.1 → k = a.1 ∧
      if i ∈ indices s T.writes then j = Sum.inl s ∨ ∃ z ∈ rs, j = Sum.inr z else j = i)
    (hrow : ∀ b ∈ C.image Prod.fst, Supplies B b a → (j, b, some k) ∈ B →
      if i ∈ indices s T.writes then (b, some u) ∈ written (parents B s rs) T.writes
      else (i, b, some u) ∈ B) :
    Covered d (slide d C T) (Window.store B s rs T.writes ((slide d C T).image Prod.fst))
      i a u := by
  have hu := untouched ha hf h.1.1
  have hw : ∀ z ∈ T.writes, z.1 ≠ a.1 :=
    fun z hz he => hu (he ▸ Txn.writes_of_lastWrite (Txn.mem_writes.mp hz))
  refine ⟨h.1.slide hu, h.2.1.store hw, fun e =>
    (h.2.2.1 (hj e).1).store hi ha slide_subset hw h.2.1 (hj e).2, ?_⟩
  intro b hb hs
  have hs' := supplier_store hs ha hw
  obtain ⟨_, _, hm, _⟩ := supplies_iff.mp hs'
  have he : b.1 = a.1 := h.2.1 _ hm rfl
  have hl := (Finset.mem_union.mp (slide_subset hb)).resolve_right fun e => hw b e he
  exact mem_replaceRows.mpr ⟨hi, hb, hrow _ hl hs' (h.2.2.2 _ hl hs')⟩

/-- If the new last writes are fresh and all sources are live, related
tables stay related after the window and the rows change. -/
theorem Related.store (h : Related d C B D) (hb : Projection.Bounded C B)
    (hf : ∀ a ∈ C.image Prod.fst, a ∉ T.writes) (s : ℕ) (rs : List Version) :
    Related d (slide d C T)
      (Window.store B s rs T.writes ((slide d C T).image Prod.fst))
      (Window.store D s rs T.writes ((slide d C T).image Prod.fst)) := by
  refine ⟨stored_sub h, ?_⟩
  intro i a t hm hn
  obtain ⟨hi, ha, he⟩ := mem_replaceRows.mp hm
  have nope : ¬ (if i ∈ indices s T.writes then (a, t) ∈ written (parents D s rs) T.writes
      else (i, a, t) ∈ D) := fun m => hn (mem_replaceRows.mpr ⟨hi, ha, m⟩)
  have fresh {u : Option ℕ} (hp : (a, u) ∈ parents B s rs) : a ∉ T.writes := by
    rcases parent_iff.mp hp with hp | ⟨_, _, hp⟩ <;> exact hf _ (hb _ _ _ hp)
  split at he
  next hit =>
    rw [ite_eq_left hit, mem_written, not_or] at nope
    rcases mem_written.mp he with hp | ⟨hw, z, hz, ht⟩
    · obtain ⟨j, k, hj, rfl, hc⟩ := h.parent hp nope.1
      refine ⟨k, rfl, hc.store hi ha (fresh hp) (fun e => ⟨e, by rwa [ite_eq_left hit]⟩) ?_⟩
      intro b _ _ m
      rw [ite_eq_left hit]
      exact mem_written.mpr (.inl (from_row m hj))
    · have no : ¬ (a ∈ T.writes ∨ a ∈ (parents D s rs).image Prod.fst) :=
        fun e => nope.2 ⟨e, z, hz, ht⟩
      obtain ⟨⟨b, u⟩, hp, eq⟩ := Finset.mem_image.mp (hw.resolve_left (not_or.mp no).1)
      change b = a at eq
      subst b
      obtain ⟨j, k, hj, rfl, hc⟩ := h.parent hp
        (fun m => no (.inr (Finset.mem_image.mpr ⟨_, m, rfl⟩)))
      have hk : z.1 ≠ a.1 := fun e => untouched ha (fresh hp) hc.1.1
        (e ▸ Txn.writes_of_lastWrite (Txn.mem_writes.mp hz))
      obtain rfl := ht.resolve_right (fun m => hk m.2.1)
      refine ⟨z.1, rfl, hc.store hi ha (fresh hp) (fun e => (hk e).elim) ?_⟩
      intro b _ _ m
      rw [ite_eq_left hit]
      exact mem_written.mpr (.inr ⟨.inr (Finset.mem_image.mpr
        ⟨_, from_row m hj, rfl⟩), z, hz, .inl rfl⟩)
  next miss =>
    rw [ite_eq_right miss] at nope
    obtain ⟨k, rfl, hc⟩ := h.lost he nope
    refine ⟨k, rfl, hc.store hi ha (hf _ (hb _ _ _ he)) (fun e => ⟨e, by simp [miss]⟩) ?_⟩
    intro b _ _ m
    rwa [ite_eq_right miss]

end IsolationMonitoring.Optimal.CC.Window.Shield
