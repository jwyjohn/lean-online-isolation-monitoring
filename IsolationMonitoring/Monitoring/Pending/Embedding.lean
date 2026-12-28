module

public import IsolationMonitoring.Isolation.Restrict
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Maps between abstract histories

A sub-history of a history that satisfies a level satisfies the level
(`AbsHistory.Sat.of_le`). In that statement, the two histories have the same transaction
identifiers. This file gives a more general statement: a map between the transactions is
sufficient. The map can send two writers of different keys to the same transaction.

## Main definitions

* `Embeds H H' f`: the map `f` sends the session order, the writes, and the reads of `H` into
  `H'`. It keeps two writers of the same key apart if a transaction reads from one of them. It
  keeps each reader apart from all other transactions.
* `pullback f co`: the order that compares the images of two transactions in `co`. If the images are
  equal, it uses a fixed strict total order.

## Main statements

* `pullback_strictTotal`: if `co` is a strict total order, then `pullback f co` is a strict total
  order.
* `Embeds.sat`: if `Embeds H H' f` and `H'` satisfies `I`, then `H` satisfies `I`. This holds for
  all six levels.
-/

@[expose] public section

namespace IsolationMonitoring.Pending

open Relation

variable {τ τ' κ : Type*} {H : AbsHistory τ κ} {H' : AbsHistory τ' κ} {f : τ → τ'}
  {co : τ' → τ' → Prop} {t₂ t₃ : τ} {j : ℕ} {I : Level}

/-- The map `f` sends the abstract history `H` into the abstract history `H'`. -/
structure Embeds (H : AbsHistory τ κ) (H' : AbsHistory τ' κ) (f : τ → τ') : Prop where
  /-- The map keeps the session order. -/
  so : ∀ {a b}, H.so a b → H'.so (f a) (f b)
  /-- The map keeps the writes. -/
  writes : ∀ {t k}, H.Writes t k → H'.Writes (f t) k
  /-- The map keeps the reads and their order. -/
  reads : ∀ t, ((H.reads t).map (Prod.map id f)).Sublist (H'.reads (f t))
  /-- The map keeps the writer of a read apart from the other writers of the key. -/
  writer_inj : ∀ {t₁ t₂ t₃ k}, H.wrK k t₁ t₃ → H.Writes t₂ k → f t₂ = f t₁ → t₂ = t₁
  /-- The map keeps a reader apart from the other transactions. -/
  reader_inj : ∀ {a b}, H.reads b ≠ [] → f a = f b → a = b

/--
The commit order that a map gives: compare the images. If the images are equal, use a fixed
strict total order.
-/
def pullback (f : τ → τ') (co : τ' → τ' → Prop) (a b : τ) : Prop :=
  co (f a) (f b) ∨ f a = f b ∧ WellOrderingRel a b

theorem pullback_strictTotal [IsStrictTotalOrder τ' co] :
    IsStrictTotalOrder τ (pullback f co) where
  trichotomous a b hab hba := by
    by_cases h : f a = f b
    · exact Std.Trichotomous.trichotomous (r := WellOrderingRel) a b
        (fun h' => hab (Or.inr ⟨h, h'⟩)) (fun h' => hba (Or.inr ⟨h.symm, h'⟩))
    · exact absurd (Std.Trichotomous.trichotomous (r := co) (f a) (f b)
        (fun h' => hab (Or.inl h')) (fun h' => hba (Or.inl h'))) h
  irrefl a h := by
    rcases h with h | ⟨-, h⟩
    · exact Std.Irrefl.irrefl (r := co) _ h
    · exact Std.Irrefl.irrefl (r := WellOrderingRel) _ h
  trans a b c hab hbc := by
    rcases hab with hab | ⟨e, hab⟩
    · rcases hbc with hbc | ⟨e', -⟩
      · exact Or.inl (IsTrans.trans _ _ _ hab hbc)
      · exact Or.inl (e' ▸ hab)
    · rcases hbc with hbc | ⟨e', hbc⟩
      · exact Or.inl (e ▸ hbc)
      · exact Or.inr ⟨e.trans e', IsTrans.trans _ _ _ hab hbc⟩

theorem reflTransGen_of_pullback {a b : τ} (h : ReflTransGen (pullback f co) a b) :
    ReflTransGen co (f a) (f b) := by
  refine ReflTransGen.lift' f (fun a b hab => ?_) _ _ h
  rcases hab with hab | ⟨e, -⟩
  · exact ReflTransGen.single hab
  · change ReflTransGen co (f a) (f b)
    exact e ▸ ReflTransGen.refl

namespace Embeds

theorem rel (h : Embeds H H' f) {a b : τ} (hab : H.rel a b) : H'.rel (f a) (f b) := by
  rcases hab with hab | hab
  · exact Or.inl (h.so hab)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hab
    refine Or.inr (List.mem_map.mpr ⟨(x.1, f x.2), ?_, rfl⟩)
    exact (h.reads b).subset (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- A reader is after another transaction only if the images have the same order. -/
theorem co_reader (h : Embeds H H' f) {a : τ} (hr : H.reads t₃ ≠ [])
    (hab : pullback f co a t₃) : co (f a) (f t₃) := by
  rcases hab with hab | ⟨e, hab⟩
  · exact hab
  · rw [h.reader_inj hr e] at hab
    exact absurd hab (Std.Irrefl.irrefl (r := WellOrderingRel) _)

/-- The map keeps the premise of each level. The map `e` moves the read index. -/
theorem premise (h : Embeds H H' f) (hr : H.reads t₃ ≠ []) (e : ℕ ↪o ℕ)
    (he : ∀ i, ((H.reads t₃).map (Prod.map id f))[i]? = (H'.reads (f t₃))[e i]?)
    (hp : I.premise H (pullback f co) t₂ t₃ j) : I.premise H' co (f t₂) (f t₃) (e j) := by
  have hpc : Premise.pc H (pullback f co) t₂ t₃ j → Premise.pc H' co (f t₂) (f t₃) (e j) :=
    fun ⟨t', h₁, h₂⟩ => ⟨f t', reflTransGen_of_pullback h₁, h.rel h₂⟩
  cases I with
  | rc =>
    obtain ⟨i, hij, hi⟩ := hp
    refine ⟨e i, e.lt_iff_lt.mpr hij, ?_⟩
    obtain ⟨x, hx, hx₂⟩ := Option.map_eq_some_iff.mp hi
    rw [← he i, List.getElem?_map, hx]
    simp [hx₂]
  | ra => exact h.rel hp
  | cc => exact TransGen.lift f (fun _ _ => h.rel) _ _ hp
  | pc => exact hpc hp
  | si =>
    rcases hp with hp | ⟨t', y, h₁, h₂, h₃, h₄⟩
    · exact Or.inl (hpc hp)
    · exact Or.inr ⟨f t', y, reflTransGen_of_pullback h₁, h.co_reader hr h₂, h.writes h₃,
        h.writes h₄⟩
  | ser => exact h.co_reader hr hp

/-- **Maps keep violations.** If `f` sends `H` into `H'` and `H'` satisfies `I`, then `H`
satisfies `I`. -/
theorem sat (h : Embeds H H' f) (hs : H'.Sat I) : H.Sat I := by
  obtain ⟨co, hco⟩ := hs
  have := hco.strictTotal
  refine ⟨pullback f co, pullback_strictTotal,
    fun a b hab => Or.inl (hco.rel_le _ _ (h.rel hab)), ?_⟩
  intro t₃ j k t₁ t₂ hr hne hw hp
  have hmem := List.mem_of_getElem? hr
  obtain ⟨e, he⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp (h.reads t₃)
  refine Or.inl (hco.ax (f t₃) (e j) k (f t₁) (f t₂) ?_
    (fun heq => hne (h.writer_inj hmem hw heq)) (h.writes hw)
    (h.premise (List.ne_nil_of_mem hmem) e he hp))
  rw [← he j, List.getElem?_map, hr]
  rfl

end Embeds

end IsolationMonitoring.Pending
