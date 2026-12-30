module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowChecker
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyProbes

/-!
# Inferred edges in the CC window

`Tracks` relates the path table to the graph of `ManyKeys`. During inference the frontiers
stay fixed and the order grows. `Tracks.spread_of_marks` accepts the marks of any parent
frontier. `Tracks.spread` gives the new marks after a successful read.
Among the sources in the window, exactly those in `incoming` gain a path to the read writer.
For these sources, the cycle test excludes a return path. Thus the keys of the targets suffice
even for the test for a path to a different version. `scan_spec` gives the result for all reads.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys

/-- The frontier of a session or of a version in the full graph. -/
def frontier (g : Graph) : Index → Finset Version
  | .inl s => g.sess s
  | .inr x => g.past x

/-- A key tag records the key of the target. The other tag requires a different version of
the same key as the source. -/
def Tag (a : Version) (t : Option ℕ) (k : ℕ) (diff : Prop) : Prop :=
  t = some k ∨ t = none ∧ k = a.1 ∧ diff

/-- The source reaches a version in the frontier with the specified tag. -/
def Hits (r : Order) (F : Finset Version) (a : Version) (t : Option ℕ) : Prop :=
  ∃ y ∈ F, r a y = true ∧ Tag a t y.1 (y ≠ a)

/-- The table contains exactly the marks for the retained rows and sources. -/
def Tracks (g : Graph) (L : Finset Version) (r : Order) (B : Table) : Prop :=
  ∀ i a t, (i, a, t) ∈ B ↔ keep L i = true ∧ a ∈ L ∧ Hits r (frontier g i) a t

/-- During inference the order is transitive and includes the old order.
Both ends of each path have old writers. -/
structure Extends (g : Graph) (r : Order) : Prop where
  /-- Old paths persist. -/
  mono : ∀ {a b}, g.le a b = true → r a b = true
  /-- Two paths concatenate. -/
  trans : ∀ {a b c}, r a b = true → r b c = true → r a c = true
  /-- Each end of a path belongs to the old graph. -/
  mem : ∀ {a b}, r a b = true → a ∈ g.vers ∧ b ∈ g.vers

variable {g : Graph} {H : History ℕ ℕ} {r : Order} {B : Table} {i : Index}
  {L P F A : Finset Version} {s k : ℕ} {rs : List Version} {a b x y : Version}
  {t : Option ℕ} {M : Finset Mark}

theorem hits_key : Hits r F a (some k) ↔ ∃ y ∈ F, y.1 = k ∧ r a y = true := by
  simp [Hits, Tag, @eq_comm ℕ k, and_comm, and_left_comm]

theorem hits_conflict : Hits r F x none ↔ conflict r F x = true := by
  simp [Hits, Tag, conflict, and_comm, and_left_comm, and_assoc]

theorem mem_lookup : (a, t) ∈ lookup B i ↔ (i, a, t) ∈ B :=
  CC.Table.mem_row

theorem mem_keys : k ∈ keys M x ↔ (x, some k) ∈ M := by
  rw [keys, Finset.mem_eraseNone, CC.Table.mem_row]

theorem mem_marks {c : Bool} : (a, t) ∈ marks b k c ↔ a = b ∧ Tag b t k (c = true) := by
  unfold marks Tag
  split
  · rename_i h
    simp [h.1, h.2, and_or_left]
  · rename_i h
    simp [h]

theorem mem_spread : (i, a, t) ∈ spread B A x ↔
    (i, a, t) ∈ B ∨ a ∈ A ∧ ∃ k, (i, x, some k) ∈ B ∧ Tag a t k True := by
  simp only [spread, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_singleton, mem_marks, mem_keys, mem_lookup]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, _, rfl, _, ha, k, hx, rfl, ht⟩
    exact ⟨ha, k, hx, ht⟩
  · rintro ⟨ha, k, hx, ht⟩
    exact ⟨i, Finset.mem_image.mpr ⟨(i, x, some k), hx, rfl⟩, rfl, a, ha, k, hx, rfl, ht⟩

/-- The parent row gives the marks for the union of all parent frontiers. -/
theorem Tracks.parents (h : Tracks g L r B) (hrs : ∀ x ∈ rs, x ∈ L) :
    (a, t) ∈ parents B s rs ↔ a ∈ L ∧ Hits r (g.parents s rs) a t := by
  simp only [Window.parents, Graph.parents, Finset.mem_union, Finset.mem_biUnion,
    List.mem_toFinset, mem_lookup, h _ _ _, frontier, keep, decide_eq_true_eq, true_and, Hits]
  constructor
  · rintro (⟨ha, y, hy, e⟩ | ⟨x, hx, _, ha, y, hy, e⟩)
    · exact ⟨ha, y, Or.inl hy, e⟩
    · exact ⟨ha, y, Or.inr ⟨x, hx, hy⟩, e⟩
  · rintro ⟨ha, y, hy | ⟨x, hx, hy⟩, e⟩
    · exact Or.inl ⟨ha, y, hy, e⟩
    · exact Or.inr ⟨x, hx, hrs x hx, ha, y, hy, e⟩

theorem extends_old (hg : Inv H g) : Extends g g.le :=
  ⟨fun h => h, hg.rep.trans, hg.le_mem⟩

theorem extend_iff : extend r P x a b = true ↔
    r a b = true ∨ Hits r P a (some x.1) ∧ r x b = true := by
  simp only [extend_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hits_key]

theorem Extends.extend (hr : Extends g r) (P : Finset Version) (x : Version) :
    Extends g (ManyKeys.extend r P x) := by
  constructor
  · exact fun h => extend_iff.mpr (Or.inl (hr.mono h))
  · intro a b c hab hbc
    rw [extend_iff] at hab hbc ⊢
    rcases hab with hab | ⟨ha, hb⟩ <;> rcases hbc with hbc | ⟨hp, hc⟩
    · exact Or.inl (hr.trans hab hbc)
    · obtain ⟨y, hy, ht, hby⟩ := hits_key.mp hp
      exact Or.inr ⟨hits_key.mpr ⟨y, hy, ht, hr.trans hab hby⟩, hc⟩
    · exact Or.inr ⟨ha, hr.trans hb hbc⟩
    · exact Or.inr ⟨ha, hc⟩
  · intro a b e
    rcases extend_iff.mp e with h | ⟨⟨_, _, h, _⟩, h'⟩
    · exact hr.mem h
    · exact ⟨(hr.mem h).1, (hr.mem h').2⟩

/-- A source reaches the key of `x` in its frontier exactly when it reaches `x`. -/
theorem hits_past (hg : Inv H g) (hr : Extends g r) (hx : x ∈ g.vers) :
    Hits r (g.past x) a (some x.1) ↔ r a x = true := by
  rw [hits_key]
  constructor
  · rintro ⟨y, hy, _, hay⟩
    exact hr.trans hay (hr.mono (hg.past_le hy))
  · exact fun h => ⟨x, hg.past_self hx, rfl, h⟩

/-- Let the table track an extension of a graph with invariant `Inv`.
Let `M` give the marks of frontier `P` on a window of graph versions that contains `x`.
The incoming sources are the live sources that hit the key of `x` in `P` and do not reach `x`. -/
theorem Tracks.incoming_of_marks (h : Tracks g L r B) (hg : Inv H g) (hr : Extends g r)
    (hl : L ⊆ g.vers) (hx : x ∈ L) (hm : ∀ a t, (a, t) ∈ M ↔ a ∈ L ∧ Hits r P a t) :
    a ∈ incoming B L M x ↔ a ∈ L ∧ Hits r P a (some x.1) ∧ ¬ r a x = true := by
  simp only [Window.incoming, Finset.mem_filter, hm, mem_lookup, h _ _ _, keep,
    frontier, decide_eq_true hx, true_and, hits_past hg hr (hl hx)]
  by_cases ha : a ∈ L <;> simp [ha]

theorem Tracks.incoming (h : Tracks g L r B) (hg : Inv H g) (hr : Extends g r)
    (hl : L ⊆ g.vers) (hrs : ∀ x ∈ rs, x ∈ L) (hx : x ∈ L) :
    a ∈ incoming B L (Window.parents B s rs) x ↔
      a ∈ L ∧ Hits r (g.parents s rs) a (some x.1) ∧ ¬ r a x = true :=
  h.incoming_of_marks hg hr hl hx (fun _ _ => h.parents hrs)

/-- If the read passes the cycle test, a path through a new edge cannot return to its
source. This permits the use of just the target key for a new path. -/
theorem hits_extend (hr : Extends g r) (hc : ¬ conflict r P x = true) :
    Hits (extend r P x) F a t ↔ Hits r F a t ∨
      (Hits r P a (some x.1) ∧ ¬ r a x = true) ∧
      ∃ k, Hits r F x (some k) ∧ Tag a t k True := by
  constructor
  · rintro ⟨y, hy, e, ht⟩
    rcases extend_iff.mp e with e | ⟨hp, hxy⟩
    · exact Or.inl ⟨y, hy, e, ht⟩
    by_cases hax : r a x = true
    · exact Or.inl ⟨y, hy, hr.trans hax hxy, ht⟩
    refine Or.inr ⟨⟨hp, hax⟩, y.1, hits_key.mpr ⟨y, hy, rfl, hxy⟩, ?_⟩
    exact ht.imp_right fun h => ⟨h.1, h.2.1, trivial⟩
  · rintro (⟨y, hy, e, ht⟩ | ⟨⟨hp, hn⟩, k, hk, ht⟩)
    · exact ⟨y, hy, extend_iff.mpr (Or.inl e), ht⟩
    obtain ⟨y, hy, rfl, hxy⟩ := hits_key.mp hk
    refine ⟨y, hy, extend_iff.mpr (Or.inr ⟨hp, hxy⟩), ht.imp_right fun h => ⟨h.1, h.2.1, ?_⟩⟩
    rintro rfl
    obtain ⟨z, hz, he, hyz⟩ := hits_key.mp hp
    exact hc (hits_conflict.mp ⟨z, hz, hr.trans hxy hyz, Or.inr
      ⟨rfl, he, fun eq => hn (eq ▸ hyz)⟩⟩)

/-- Let the table track an extension of a graph with invariant `Inv`.
Let `M` give the marks of frontier `P` on a window of graph versions that contains `x`.
If `P` has no conflict for `x`, the updated table tracks the order extended by this read. -/
theorem Tracks.spread_of_marks (h : Tracks g L r B) (hg : Inv H g) (hr : Extends g r)
    (hl : L ⊆ g.vers) (hx : x ∈ L) (hm : ∀ a t, (a, t) ∈ M ↔ a ∈ L ∧ Hits r P a t)
    (hc : ¬ conflict r P x = true) :
    Tracks g L (extend r P x) (spread B (Window.incoming B L M x) x) := by
  intro i a t
  simp only [mem_spread, h _ _ _, h.incoming_of_marks hg hr hl hx hm, hits_extend hr hc]
  constructor
  · rintro (⟨hi, ha, e⟩ | ⟨⟨ha, hp⟩, k, ⟨hi, _, hk⟩, ht⟩)
    · exact ⟨hi, ha, Or.inl e⟩
    · exact ⟨hi, ha, Or.inr ⟨hp, k, hk, ht⟩⟩
  · rintro ⟨hi, ha, e | ⟨hp, k, hk, ht⟩⟩
    · exact Or.inl ⟨hi, ha, e⟩
    · exact Or.inr ⟨⟨ha, hp⟩, k, ⟨hi, hx, hk⟩, ht⟩

/-- The marks after one successful read describe the order with its inferred edges. -/
theorem Tracks.spread (h : Tracks g L r B) (hg : Inv H g) (hr : Extends g r)
    (hl : L ⊆ g.vers) (hrs : ∀ x ∈ rs, x ∈ L) (hx : x ∈ L)
    (hc : ¬ conflict r (g.parents s rs) x = true) :
    Tracks g L (extend r (g.parents s rs) x)
      (spread B (Window.incoming B L (Window.parents B s rs) x) x) :=
  h.spread_of_marks hg hr hl hx (fun _ _ => h.parents hrs) hc

/-- For reads inside the window, the two procedures fail together. On success the new
table describes the full order after inference, with the same rows and sources. -/
theorem scan_spec (hg : Inv H g) (hl : L ⊆ g.vers) (hrs : ∀ x ∈ rs, x ∈ L)
    (s : ℕ) (xs : List Version) (hs : ∀ x ∈ xs, x ∈ L) (hr : Extends g r)
    (h : Tracks g L r B) :
    (infer (g.parents s rs) r xs = none → scan L s rs B xs = none) ∧
      ∀ q, infer (g.parents s rs) r xs = some q →
        ∃ D, scan L s rs B xs = some D ∧ Tracks g L q D ∧ Extends g q := by
  induction xs generalizing r B with
  | nil =>
    simp only [infer, scan, Option.some.injEq]
    refine ⟨fun e => (Option.some_ne_none _ e).elim, ?_⟩
    rintro _ rfl
    exact ⟨B, rfl, h, hr⟩
  | cons x xs ih =>
    have hx := hs x List.mem_cons_self
    have hc : (x, none) ∈ parents B s rs ↔ conflict r (g.parents s rs) x = true := by
      rw [h.parents hrs, hits_conflict, and_iff_right hx]
    simp only [infer, scan, hc]
    split
    · exact ⟨fun _ => rfl, fun _ he => by cases he⟩
    next hn =>
      exact ih (fun y hy => hs y (List.mem_cons_of_mem x hy)) (hr.extend _ _)
        (h.spread hg hr hl hrs hx hn)

end IsolationMonitoring.Optimal.CC.Window
