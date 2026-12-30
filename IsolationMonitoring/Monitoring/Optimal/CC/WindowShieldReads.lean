module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShield

/-!
# Read inference with covered tags

If a read supplies a new path through an isolated key, the source has that key.
A live supplier of a last source already has each covered tag of the source.
A covered tag of the source key cannot supply a new path. A read would
either use an existing path or encounter a conflict.
A read of another key can propagate a covered tag to a new key. The same
read propagates the tag of each live supplier.

`Related.scan` proves that the two scans fail together or return related tables.
It requires live reads in `xs`, bounded sources and transitive key tags in the larger table.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Shield

open ManyKeys
open Projection (Room parent_iff)

/-- A path to the writer of `x` gives all key tags of `x` in each row. -/
def Follows (B : Table) : Prop :=
  ∀ {i a x k}, (Sum.inr x, a, some x.1) ∈ B → (i, x, some k) ∈ B → (i, a, some k) ∈ B

/-- Add the paths through `x` before the step updates the session. -/
def link (C : Finset Cell) (s : ℕ) (rs : List Version) (B : Table) (x : Version) :=
  spread B (incoming B (C.image Prod.fst) (parents B s rs) x) x

variable {C : Finset Cell} {B D : Table} {a b x y : Version} {i : Index}
  {t : Option ℕ} {d k s : ℕ} {rs : List Version}

private theorem key_link : (i, a, some k) ∈ link C s rs B x ↔
    (i, a, some k) ∈ B ∨ a ∈ incoming B (C.image Prod.fst) (parents B s rs) x ∧
      (i, x, some k) ∈ B := by
  simp [link, mem_spread, Tag]

private theorem follow (h : Follows B) (ha : a ∈ C.image Prod.fst)
    (hp : (a, some x.1) ∈ parents B s rs) (hm : (i, x, some k) ∈ B) :
    (i, a, some k) ∈ link C s rs B x := by
  apply key_link.mpr
  by_cases he : (a, some x.1) ∈ lookup B (.inr x)
  · exact .inl (h (mem_lookup.mp he) hm)
  · exact .inr ⟨Finset.mem_filter.mpr ⟨ha, hp, he⟩, hm⟩

private theorem link_bound (h : Projection.Bounded C B) :
    Projection.Bounded C (link C s rs B x) := by
  intro i a t hm
  rcases mem_spread.mp hm with hm | ⟨ha, _⟩
  · exact h _ _ _ hm
  · exact (Finset.mem_filter.mp ha).1

private theorem link_follows (h : Follows B) (hb : Projection.Bounded C B) :
    Follows (link C s rs B x) := by
  intro i a y k hay hy
  rcases key_link.mp hay with he | ⟨ha, hx⟩
  · rcases key_link.mp hy with hy | ⟨hi, hx⟩
    · exact key_link.mpr (.inl (h he hy))
    apply follow h (hb _ _ _ he) _ hx
    rcases parent_iff.mp (Finset.mem_filter.mp hi).2.1 with hy | ⟨z, hz, hy⟩
    · exact parent_iff.mpr (.inl (h he hy))
    · exact parent_iff.mpr (.inr ⟨z, hz, h he hy⟩)
  · exact key_link.mpr (.inr ⟨ha, (key_link.mp hy).elim (h hx) And.right⟩)

/-- Only sources of an isolated key can supply it through the parent rows. -/
theorem Isolated.parent (h : Isolated B k) (hm : (a, some k) ∈ parents B s rs) :
    a.1 = k := by
  rcases parent_iff.mp hm with hm | ⟨_, _, hm⟩ <;> exact h _ hm rfl

private theorem Isolated.link (h : Isolated B k) : Isolated (Shield.link C s rs B x) k := by
  rintro ⟨i, a, t⟩ hm he
  change t = some k at he
  subst t
  rcases key_link.mp hm with hm | ⟨ha, hx⟩
  · exact h _ hm rfl
  have he : x.1 = k := h _ hx rfl
  exact h.parent (he ▸ (Finset.mem_filter.mp ha).2.1)

private theorem supplies_link (hs : Supplies (link C s rs B x) b a) :
    Supplies B b a ∨ b ∈ incoming B (C.image Prod.fst) (parents B s rs) x ∧
      (x = a ∨ Supplies B x a) := by
  obtain ⟨hne, j, hm, hf⟩ := supplies_iff.mp hs
  have hf' : (j, a, none) ∉ B := fun m => hf (mem_spread.mpr (.inl m))
  rcases key_link.mp hm with hm | ⟨hi, hm⟩
  · exact .inl (supplies_iff.mpr ⟨hne, j, hm, hf'⟩)
  · exact .inr ⟨hi, or_iff_not_imp_left.mpr fun hn =>
      supplies_iff.mpr ⟨hn, j, hm, hf'⟩⟩

/-- A parent tag from `b ≠ x` to the key of `x` gives a supplier of `x`
when the parent marks contain no conflict for `x`. -/
theorem supplies_parent (hn : (x, none) ∉ parents B s rs)
    (hp : (b, some x.1) ∈ parents B s rs) (hne : b ≠ x) : Supplies B b x := by
  apply supplies_iff.mpr
  rcases parent_iff.mp hp with hp | ⟨y, hy, hp⟩
  · exact ⟨hne, _, hp, fun m => hn (parent_iff.mpr (.inl m))⟩
  · exact ⟨hne, _, hp, fun m => hn (parent_iff.mpr (.inr ⟨y, hy, m⟩))⟩

private theorem Covered.link (h : Covered d C B i a k)
    (hn : (x, none) ∉ parents B s rs) (hx : x ∈ C.image Prod.fst) :
    Covered d C (Shield.link C s rs B x) i a k := by
  refine ⟨h.1, h.2.1.link, ?_, fun b hb hs => ?_⟩
  · intro e
    have hg := h.2.2.1 e
    refine ⟨hg.1, fun b hb he => ?_, fun b hb hs => ?_⟩
    · exact (hg.2.1 b hb he).imp (fun m => mem_spread.mpr (.inl m))
        (fun m => mem_spread.mpr (.inl m))
    rcases supplies_link hs with hu | ⟨hi, rfl | hu⟩
    · exact mem_spread.mpr (.inl (hg.2.2 b hb hu))
    · have hp := (Finset.mem_filter.mp hi).2.1
      exact mem_spread.mpr (.inl (hg.2.2 b hb (supplies_parent hn hp hs.1)))
    · have he : b.1 = a.1 := by
        obtain ⟨_, _, m, _⟩ := supplies_iff.mp hs
        exact h.2.1.link _ m rfl
      exact mem_spread.mpr (.inr ⟨hi, k, h.2.2.2 _ hx hu, .inr ⟨rfl, e.trans he.symm, trivial⟩⟩)
  rcases supplies_link hs with hu | ⟨hi, rfl | hu⟩
  · exact key_link.mpr (.inl (h.2.2.2 b hb hu))
  · have hp := (Finset.mem_filter.mp hi).2.1
    exact key_link.mpr (.inl (h.2.2.2 b hb (supplies_parent hn hp hs.1)))
  · exact key_link.mpr (.inr ⟨hi, h.2.2.2 x hx hu⟩)

private theorem Covered.follow {j : Index} (h : Covered d C B j a x.1) (ht : Follows B)
    (hne : x.1 ≠ a.1)
    (hp : j = Sum.inl s ∨ ∃ z ∈ rs, j = Sum.inr z) (hm : (i, x, some k) ∈ B) :
    Covered d C (Shield.link C s rs B x) i a k := by
  have hk : k ≠ a.1 := fun e => hne (h.2.1 _ hm (congrArg some e))
  refine ⟨h.1, h.2.1.link, fun e => (hk e).elim, fun b hb hs => ?_⟩
  have hu : Supplies B b a := by
    rcases supplies_link hs with hu | ⟨_, rfl | hu⟩
    · exact hu
    · exact (hne rfl).elim
    obtain ⟨_, _, hh, _⟩ := supplies_iff.mp hu
    exact (hne (h.2.1 _ hh rfl)).elim
  apply Shield.follow ht hb _ hm
  have he := h.2.2.2 b hb hu
  rcases hp with rfl | ⟨z, hz, rfl⟩
  · exact parent_iff.mpr (.inl he)
  · exact parent_iff.mpr (.inr ⟨z, hz, he⟩)

/-- A missing parent mark comes from a covered tag in one of the parent rows. -/
theorem Related.parent (h : Related d C B D) (hm : (a, t) ∈ parents B s rs)
    (hn : (a, t) ∉ parents D s rs) :
    ∃ j k, (j = Sum.inl s ∨ ∃ z ∈ rs, j = Sum.inr z) ∧ t = some k ∧ Covered d C B j a k := by
  rcases parent_iff.mp hm with hm | ⟨x, hx, hm⟩
  · obtain ⟨k, he, hc⟩ := h.lost hm fun m => hn (parent_iff.mpr (.inl m))
    exact ⟨_, k, .inl rfl, he, hc⟩
  · obtain ⟨k, he, hc⟩ := h.lost hm fun m => hn (parent_iff.mpr (.inr ⟨x, hx, m⟩))
    exact ⟨_, k, .inr ⟨x, hx, rfl⟩, he, hc⟩

/-- The smaller parent table has no extra marks. -/
theorem Related.parent_sub (h : Related d C B D) :
    parents D s rs ⊆ parents B s rs := by
  rintro ⟨a, t⟩ hm
  rcases parent_iff.mp hm with m | ⟨y, hy, m⟩
  · exact parent_iff.mpr (.inl (h.sub m))
  · exact parent_iff.mpr (.inr ⟨y, hy, h.sub m⟩)

private theorem Related.link_sub (h : Related d C B D) (ht : Follows B) :
    link C s rs D x ⊆ link C s rs B x := by
  rintro ⟨i, a, t⟩ hm
  rcases mem_spread.mp hm with hm | ⟨ha, k, hx, hk⟩
  · exact mem_spread.mpr (.inl (h.sub hm))
  obtain ⟨ha, hp, hn⟩ := Finset.mem_filter.mp ha
  by_cases he : (Sum.inr x, a, some x.1) ∈ B
  · obtain ⟨_, e, hc⟩ := h.lost he (fun m => hn (mem_lookup.mpr m))
    obtain rfl := Option.some.inj e
    have hx' : x.1 ≠ a.1 := by
      intro e
      have hout := (hc.2.2.1 e).1
      simp [Outside, e] at hout
    have hne : k ≠ a.1 := fun e => hx' (hc.2.1 _ (h.sub hx) (congrArg some e))
    obtain rfl := hk.resolve_right (fun m => hne m.2.1)
    exact key_link.mpr (.inl (ht he (h.sub hx)))
  exact mem_spread.mpr (.inr ⟨Finset.mem_filter.mpr
    ⟨ha, h.parent_sub hp, fun m => he (mem_lookup.mp m)⟩, k, h.sub hx, hk⟩)

private theorem Related.link (h : Related d C B D) (ht : Follows B)
    (hn : (x, none) ∉ parents B s rs) (hx : x ∈ C.image Prod.fst) :
    Related d C (Shield.link C s rs B x) (Shield.link C s rs D x) := by
  refine ⟨h.link_sub ht, ?_⟩
  intro i a t hm hl
  by_cases ho : (i, a, t) ∈ B
  · obtain ⟨k, he, hc⟩ := h.lost ho (fun m => hl (mem_spread.mpr (.inl m)))
    exact ⟨k, he, hc.link hn hx⟩
  obtain ⟨hi, k, hu, hk⟩ := (mem_spread.mp hm).resolve_left ho
  obtain ⟨ha, hp, he⟩ := Finset.mem_filter.mp hi
  by_cases hd : (a, some x.1) ∈ parents D s rs
  · have hd' : a ∈ incoming D (C.image Prod.fst) (parents D s rs) x :=
      Finset.mem_filter.mpr ⟨ha, hd, fun m => he (mem_lookup.mpr (h.sub (mem_lookup.mp m)))⟩
    obtain ⟨_, e, hc⟩ := h.lost hu fun m => hl (mem_spread.mpr (.inr ⟨hd', k, m, hk⟩))
    obtain rfl := Option.some.inj e
    have hax : a.1 = x.1 := hc.2.1.parent hp
    rcases hk with rfl | ⟨rfl, hkey, _⟩
    case inr =>
      have hg := hc.2.2.1 (hkey.trans hax)
      have hne : a ≠ x := fun eq => he (mem_lookup.mpr
        (by subst a; exact (hg.2.1 x hx rfl).resolve_right ho))
      exact (ho (hg.2.2 _ ha (supplies_parent hn hp hne))).elim
    by_cases eq : a = x
    · exact (ho (eq ▸ hu)).elim
    exact (ho (hc.2.2.2 _ ha (supplies_parent hn hp eq))).elim
  obtain ⟨j, _, hj, e, hc⟩ := h.parent hp hd
  obtain rfl := Option.some.inj e
  have hx' : x.1 ≠ a.1 := by
    intro e
    have hu := ((hc.2.2.1 e).2.1 _ hx e).resolve_left
      (fun m => he (mem_lookup.mpr (by rw [e]; exact m)))
    apply hn
    rcases hj with rfl | ⟨z, hz, rfl⟩
    · exact parent_iff.mpr (.inl hu)
    · exact parent_iff.mpr (.inr ⟨z, hz, hu⟩)
  have hne : k ≠ a.1 := fun e => hx' (hc.2.1 _ hu (congrArg some e))
  exact ⟨k, hk.resolve_right fun m => hne m.2.1, hc.follow ht hx' hj hu⟩

/-- For live reads, bounded sources and transitive key tags, both scans fail
together or give tables that still differ only by covered tags. -/
theorem Related.scan (h : Related d C B D) (ht : Follows B) (hb : Projection.Bounded C B)
    (s : ℕ) (rs xs : List Version) (hx : ∀ x ∈ xs, x ∈ C.image Prod.fst) :
    (Window.scan (C.image Prod.fst) s rs B xs = none ∧
      Window.scan (C.image Prod.fst) s rs D xs = none) ∨
    ∃ E F, Window.scan (C.image Prod.fst) s rs B xs = some E ∧
      Window.scan (C.image Prod.fst) s rs D xs = some F ∧ Related d C E F := by
  induction xs generalizing B D with
  | nil => exact .inr ⟨_, _, rfl, rfl, h⟩
  | cons x xs ih =>
    have he : (x, none) ∈ parents B s rs ↔ (x, none) ∈ parents D s rs := by
      simp only [parent_iff, h.mem (.inr rfl)]
    simp only [Window.scan, ← he]
    split
    · exact .inl ⟨rfl, rfl⟩
    next hn =>
      exact ih (h.link ht hn (hx _ List.mem_cons_self)) (link_follows ht hb) (link_bound hb)
        (fun y hy => hx _ (List.mem_cons_of_mem _ hy))

private theorem Closed.link {A : Finset Version} (h : Closed C B A)
    (hn : (x, none) ∉ parents B s rs) (hx : x ∈ C.image Prod.fst) :
    Closed C (Shield.link C s rs B x) A := by
  intro U hu hs
  have aux (y) (hy : y ∈ U) :
      (y ∈ A ∨ ∃ a ∈ U, Supplies B a y) ∨ Supplies B x y ∧ ∃ a ∈ U, Supplies B a x := by
    rcases hs y hy with h | ⟨a, ha, he⟩
    · exact .inl (.inl h)
    rcases supplies_link he with ho | ⟨hi, h'⟩
    · exact .inl (.inr ⟨a, ha, ho⟩)
    by_cases hm : a = x
    · subst a
      exact .inl (.inr ⟨_, ha, h'.resolve_left he.1⟩)
    have hp := supplies_parent hn (Finset.mem_filter.mp hi).2.1 hm
    rcases h' with rfl | h'
    · exact .inl (.inr ⟨_, ha, hp⟩)
    exact .inr ⟨h', a, ha, hp⟩
  by_cases had : ∃ a ∈ U, Supplies B a x
  · have hs' : insert x U ⊆ A := by
      apply h _ (Finset.insert_subset hx hu)
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · obtain ⟨a, ha, he⟩ := had
        exact .inr ⟨a, Finset.mem_insert_of_mem ha, he⟩
      rcases aux y hy with ho | ⟨ho, _⟩
      · exact ho.imp_right fun ⟨a, ha, he⟩ => ⟨a, Finset.mem_insert_of_mem ha, he⟩
      · exact .inr ⟨x, Finset.mem_insert_self _ _, ho⟩
    exact fun _ he => hs' (Finset.mem_insert_of_mem he)
  · exact h _ hu fun y hy => (aux y hy).resolve_right fun he => had he.2

/-- A successful scan of live reads preserves closure under suppliers and
the bound on the sources of path marks. -/
theorem Closed.scan {A : Finset Version} {xs : List Version}
    (h : Closed C B A) (hb : Projection.Bounded C B) (hx : ∀ x ∈ xs, x ∈ C.image Prod.fst)
    (hs : scan (C.image Prod.fst) s rs B xs = some D) :
    Closed C D A ∧ Projection.Bounded C D := by
  induction xs generalizing B with
  | nil =>
    obtain rfl := Option.some.inj hs
    exact ⟨h, hb⟩
  | cons x xs ih =>
    simp only [Window.scan] at hs
    split at hs
    · cases hs
    next hn =>
      exact ih (h.link hn (hx _ List.mem_cons_self)) (link_bound hb)
        (fun y hy => hx _ (List.mem_cons_of_mem _ hy)) hs

end IsolationMonitoring.Optimal.CC.Window.Shield
