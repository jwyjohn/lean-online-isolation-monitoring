module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowOrigins

/-!
# A normal form for two kinds of redundant CC tags

First keep conflicts and tags of origins. A key is isolated in this table if
only sources of that key can have a tag for the key. Consider a source with
no room on an isolated key whose other live versions all have room.
Remove a tag in a row if each live supplier already has that tag in the row.
For a tag of the source key, also require the conflict test in `Guard`.
This second restriction keeps the tag in the version rows of the source key.

`shield` performs both restrictions. `shield_idem` proves idempotence.
`Related.same` shows that removing any subset of the covered tags gives
the same normal form.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys
open Projection (Room trim mem_trim)

namespace Shield

/-- The source has no room. All other live versions of its key have room. -/
def Last (d : ℕ) (C : Finset Cell) (x : Version) : Prop :=
  ¬ Room d C x ∧ ∀ b ∈ C.image Prod.fst, b ≠ x → b.1 = x.1 → Room d C b

/-- Only sources of key `k` have tags for `k`. -/
def Isolated (B : Table) (k : ℕ) : Prop :=
  ∀ p ∈ B, p.2.2 = some k → p.2.1.1 = k

/-- The row is outside the version rows of key `k`. -/
def Outside (i : Index) (k : ℕ) : Bool :=
  i.elim (fun _ => true) (fun x => x.1 != k)

/-- The row is outside the version rows of the source key. Every live supplier
has a conflict there. Each live version of that key has a path from the
source or has a conflict in this row. -/
def Guard (C : Finset Cell) (B : Table) (i : Index) (a : Version) : Prop :=
  Outside i a.1 = true ∧
  (∀ b ∈ C.image Prod.fst, b.1 = a.1 → (.inr b, a, some a.1) ∈ B ∨ (i, b, none) ∈ B) ∧
  ∀ b ∈ C.image Prod.fst, Supplies B b a → (i, b, none) ∈ B

/-- Test the row, all live versions of the source key and all live suppliers. -/
instance (C : Finset Cell) (B : Table) (i : Index) (a : Version) :
    Decidable (Guard C B i a) := by
  unfold Guard
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)
  · infer_instance
  · infer_instance
  exact @Finset.decidableDforallFinset _ _ _ (fun _ _ => inferInstance)

/-- A tag of the last source on an isolated key is covered if every live supplier
has it in the same row. A tag of the source key must also satisfy `Guard`. -/
def Covered (d : ℕ) (C : Finset Cell) (B : Table) (i : Index) (a : Version) (k : ℕ) : Prop :=
  Last d C a ∧ Isolated B a.1 ∧ (k = a.1 → Guard C B i a) ∧
    ∀ b ∈ C.image Prod.fst, Supplies B b a → (i, b, some k) ∈ B

/-- Decide the test with the live versions and the marks in the table. -/
instance (d : ℕ) (C : Finset Cell) (B : Table) (i : Index) (a : Version) (k : ℕ) :
    Decidable (Covered d C B i a k) := by
  unfold Covered Last Isolated
  infer_instance

/-- Delete the covered tags. Keep every conflict. -/
def cut (d : ℕ) (C : Finset Cell) (B : Table) : Table :=
  B.filter fun p => ∀ k ∈ p.2.2, ¬ Covered d C B p.1 p.2.1 k

/-- Apply the supply test before the coverage test. -/
def normal (d : ℕ) (C : Finset Cell) (B : Table) :=
  cut d C (trim (origins d C B) B)

/-- The smaller table lacks at most covered tags of the larger table. -/
structure Related (d : ℕ) (C : Finset Cell) (B D : Table) : Prop where
  /-- Every remaining mark occurs in the original table. -/
  sub : D ⊆ B
  /-- Each missing mark is a covered tag. -/
  lost : ∀ {i a t}, (i, a, t) ∈ B → (i, a, t) ∉ D → ∃ k, t = some k ∧ Covered d C B i a k

variable {d k : ℕ} {C : Finset Cell} {A : Finset Version} {B D : Table}
  {i : Index} {a b x : Version} {t : Option ℕ}

/-- Each live supplier of the last source on an isolated key has room. -/
theorem Isolated.room (h : Isolated B a.1) (ha : Last d C a)
    (hb : b ∈ C.image Prod.fst) (hs : Supplies B b a) : Room d C b := by
  obtain ⟨hn, j, hj, _⟩ := supplies_iff.mp hs
  exact ha.2 b hb hn (h _ hj rfl)

/-- The two tables agree on conflicts and on each source with room. -/
theorem Related.mem (h : Related d C B D) (he : Room d C a ∨ t = none) :
    (i, a, t) ∈ B ↔ (i, a, t) ∈ D := by
  refine ⟨fun m => by_contra fun hn => ?_, fun m => h.sub m⟩
  obtain ⟨k, rfl, hc⟩ := h.lost m hn
  exact hc.1.1 (he.resolve_right (by simp))

/-- Deletion of all covered tags gives related tables. -/
theorem related_cut : Related d C B (cut d C B) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro i a t hm hn
  cases t with
  | none => exact (hn (Finset.mem_filter.mpr ⟨hm, by simp⟩)).elim
  | some k =>
    refine ⟨k, rfl, by_contra fun h => hn (Finset.mem_filter.mpr ⟨hm, ?_⟩)⟩
    simpa using h

private theorem Related.origins_eq (h : Related d C B D) :
    origins d C B = origins d C D := by
  apply Finset.Subset.antisymm <;> apply maximal live
  · intro x hx
    by_cases hr : Room d C x
    · exact .inl hr
    obtain ⟨a, ha, hs⟩ := (supported x hx).resolve_left hr
    right
    obtain ⟨hn, i, hi, hf⟩ := supplies_iff.mp hs
    have hf' := mt (fun m => h.sub m) hf
    by_cases hm : (i, a, some x.1) ∈ D
    · exact ⟨a, ha, supplies_iff.mpr ⟨hn, i, hm, hf'⟩⟩
    obtain ⟨_, e, hc⟩ := h.lost hi hm
    obtain rfl := Option.some.inj e
    obtain ⟨b, hb, hs⟩ := (supported a ha).resolve_left hc.1.1
    have hroom := hc.2.1.room hc.1 (live hb) hs
    have hne : b ≠ x := by
      exact fun eq => hr (eq ▸ hroom)
    exact ⟨b, hb, supplies_iff.mpr
      ⟨hne, i, (h.mem (.inl hroom)).mp (hc.2.2.2 _ (live hb) hs), hf'⟩⟩
  · intro x hx
    refine (supported x hx).imp_right ?_
    rintro ⟨b, hb, hs⟩
    obtain ⟨hn, i, hi, hf⟩ := supplies_iff.mp hs
    exact ⟨b, hb, supplies_iff.mpr ⟨hn, i, h.sub hi, mt (h.mem (.inr rfl)).mp hf⟩⟩

private theorem Related.trim (h : Related d C B D) (ha : ∀ b, Room d C b → b ∈ A) :
    Related d C (Projection.trim A B) (Projection.trim A D) := by
  refine ⟨Finset.filter_subset_filter _ h.sub, ?_⟩
  intro i a t hm hn
  obtain ⟨hm, hh⟩ := mem_trim.mp hm
  obtain ⟨k, rfl, hl, hi, hk, hc⟩ := h.lost hm fun m => hn (mem_trim.mpr ⟨m, hh⟩)
  have hu {b} (hs : Supplies (Projection.trim A B) b a) : Supplies B b a := by
    obtain ⟨hne, j, hj, hf⟩ := supplies_iff.mp hs
    exact supplies_iff.mpr
      ⟨hne, j, (mem_trim.mp hj).1, fun m => hf (mem_trim.mpr ⟨m, .inr rfl⟩)⟩
  refine ⟨k, rfl, hl, fun p hp => hi p (Finset.filter_subset _ _ hp), ?_, ?_⟩
  · intro e
    refine ⟨(hk e).1, fun b hb he => ?_, fun b hb hs =>
      mem_trim.mpr ⟨(hk e).2.2 b hb (hu hs), .inr rfl⟩⟩
    exact ((hk e).2.1 b hb he).imp (fun m => mem_trim.mpr ⟨m, .inl (hh.resolve_right (by simp))⟩)
      (fun m => mem_trim.mpr ⟨m, .inr rfl⟩)
  intro b hb hs
  exact mem_trim.mpr ⟨hc b hb (hu hs), .inl (ha _ (hi.room hl hb (hu hs)))⟩

private theorem Related.isolated (h : Related d C B D)
    (hs : ∀ {i a k}, (i, a, some k) ∈ B → ¬ Room d C a →
      ∃ b ∈ C.image Prod.fst, Supplies B b a) :
    Isolated B k ↔ Isolated D k := by
  refine ⟨fun hi p hp => hi p (h.sub hp), ?_⟩
  rintro hi ⟨i, a, t⟩ hm he
  change t = some k at he
  subst t
  by_cases m : (i, a, some k) ∈ D
  · exact hi _ m rfl
  obtain ⟨_, e, hc⟩ := h.lost hm m
  obtain rfl := Option.some.inj e
  obtain ⟨b, hb, hu⟩ := hs hm hc.1.1
  have hr := hc.2.1.room hc.1 hb hu
  have hh := (h.mem (i := i) (.inl hr)).mp (hc.2.2.2 b hb hu)
  obtain ⟨_, j, hj, _⟩ := supplies_iff.mp hu
  exact (show b.1 = a.1 from hc.2.1 _ hj rfl).symm.trans (hi _ hh rfl)

/-- Related tables agree on tags of the source key in all version rows of that key. -/
theorem Related.own (h : Related d C B D) (hk : b.1 = a.1) :
    (Sum.inr b, a, some a.1) ∈ B ↔ (Sum.inr b, a, some a.1) ∈ D := by
  refine ⟨fun m => by_contra fun hn => ?_, fun m => h.sub m⟩
  obtain ⟨_, e, hc⟩ := h.lost m hn
  have he := (hc.2.2.1 (Option.some.inj e).symm).1
  simp [Outside, hk] at he

private theorem Related.covered (h : Related d C B D) (he : Isolated B a.1 ↔ Isolated D a.1) :
    Covered d C B i a k ↔ Covered d C D i a k := by
  have hs (hl : Last d C a) (hi : Isolated B a.1) (b : Version)
      (hb : b ∈ C.image Prod.fst) : Supplies B b a ↔ Supplies D b a := by
    simp only [supplies_iff, h.mem (.inr rfl)]
    refine and_congr_right fun hn => exists_congr fun j => and_congr ?_ Iff.rfl
    exact ⟨fun m => (h.mem (.inl (hl.2 b hb hn (hi _ m rfl)))).mp m, fun m => h.sub m⟩
  unfold Covered
  rw [← he]
  refine and_congr_right fun hl => and_congr_right fun hi => and_congr ?_ ?_
  · refine forall_congr' fun _ => and_congr Iff.rfl (and_congr ?_ ?_)
    · exact forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun hk => or_congr (h.own hk) (h.mem (.inr rfl))
    · exact forall_congr' fun b => forall_congr' fun hb =>
        imp_congr (hs hl hi b hb) (h.mem (.inr rfl))
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  rw [← hs hl hi b hb]
  exact forall_congr' fun hu =>
    h.mem (.inl (hi.room hl hb hu))

/-- Removing any subset of the covered tags gives the same normal form. -/
theorem Related.same (h : Related d C B D) : normal d C B = normal d C D := by
  unfold normal
  rw [← h.origins_eq]
  have ht := h.trim (A := origins d C B) fun _ => room_mem
  have he (k : ℕ) := ht.isolated (k := k) (by
    intro i a t hm hr
    have ha := (mem_trim.mp hm).2.resolve_right (by simp)
    obtain ⟨b, hb, hs⟩ := (supported a ha).resolve_left hr
    obtain ⟨hn, j, hj, hf⟩ := supplies_iff.mp hs
    exact ⟨b, live hb, supplies_iff.mpr ⟨hn, j, mem_trim.mpr ⟨hj, .inl hb⟩,
      fun m => hf (mem_trim.mp m).1⟩⟩)
  ext ⟨i, a, t⟩
  simp only [cut, Finset.mem_filter, ht.covered (i := i) (a := a) (he a.1)]
  exact and_congr_left fun ho => ⟨fun hm => by_contra fun hn => by
    obtain ⟨k, rfl, hc⟩ := ht.lost hm hn
    exact ho k (by simp) ((ht.covered (he _)).mp hc), fun hm => ht.sub hm⟩

/-- If two tables agree on conflicts and on the key tags of all origins of
both tables, they have the same normal form. -/
theorem normal_eq (hb : origins d C B ⊆ A) (hd : origins d C D ⊆ A)
    (he : ∀ i a t, a ∈ A ∨ t = none → ((i, a, t) ∈ B ↔ (i, a, t) ∈ D)) :
    normal d C B = normal d C D := by
  have hs (a x : Version) (ha : a ∈ A) : Supplies B a x ↔ Supplies D a x := by
    simp only [supplies_iff, he _ _ _ (.inl ha), he _ _ _ (.inr rfl)]
  have hA : origins d C B = origins d C D := by
    apply Finset.Subset.antisymm <;> apply maximal live
    · intro x hx
      exact (supported _ hx).imp_right fun ⟨b, h, e⟩ => ⟨b, h, (hs b _ (hb h)).mp e⟩
    · intro x hx
      exact (supported _ hx).imp_right fun ⟨b, h, e⟩ => ⟨b, h, (hs b _ (hd h)).mpr e⟩
  unfold normal
  rw [hA]
  congr 1
  ext ⟨i, a, t⟩
  rw [mem_trim, mem_trim]
  exact and_congr_left fun h => he _ _ _ (h.imp_left fun e => hd e)

private theorem normal_trim :
    normal d C (trim (origins d C B) B) = normal d C B := by
  apply normal_eq _ (Finset.Subset.refl _)
  · intro i a t h
    exact mem_trim.trans (and_iff_left h)
  · apply maximal live
    intro x hx
    refine (supported x hx).imp_right ?_
    rintro ⟨b, hb, hs⟩
    obtain ⟨hn, i, hi, hf⟩ := supplies_iff.mp hs
    exact ⟨b, hb, supplies_iff.mpr ⟨hn, i, (mem_trim.mp hi).1,
      fun m => hf (mem_trim.mpr ⟨m, .inr rfl⟩)⟩⟩

end Shield

/-- Keep the cells and apply the two restrictions to the path table. -/
def shield (d : ℕ) (σ : State) : State :=
  ⟨σ.cells, Shield.normal d σ.cells σ.paths⟩

/-- Applying both restrictions twice gives the same state as applying them once.
This holds for every table, including tables outside the image of the checker. -/
theorem shield_idem (d : ℕ) (σ : State) : shield d (shield d σ) = shield d σ := by
  change State.mk _ (Shield.normal d σ.cells (Shield.cut d σ.cells _)) = _
  rw [← Shield.related_cut.same, Shield.normal_trim]
  rfl

end IsolationMonitoring.Optimal.CC.Window
