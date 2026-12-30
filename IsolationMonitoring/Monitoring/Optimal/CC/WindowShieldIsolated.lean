module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowObserve

/-!
# Relative exactness with isolated full keys

At each successful prefix, assume that no live version of another key reaches
a writer of a key with a full window. A live supplier of the oldest live version
has the same key and has room for another write. A read of each of the two
versions lets a probe test a tag of the older source unless the supplier
already has the mark. On the source key the probe tests a conflict.

`hidden_mark` locates every remaining difference that no continuation observes.
`exactRel_shield_isolated` compares the restricted states on this class.
`exactRel_shield_one_key` applies to inputs in `Admissible.stale d`
with writes on at most one key.
Both results permit all continuations in `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys Staleness OnlineChecker
open Projection (Room trim mem_trim)

namespace Shield

variable {d k : ℕ} {C : Finset Cell} {B D : Table} {x y : Version} {i : Index}
  {g h : Graph} {l r : List (Arrival ℕ ℕ)}

private theorem last_of_recent (hc : Recent d l C) (hx : x ∈ C.image Prod.fst)
    (hn : ¬ Room d C x) : Last d C x := by
  refine ⟨hn, ?_⟩
  obtain ⟨⟨a, m⟩, hm, rfl⟩ := Finset.mem_image.mp hx
  have hm' := (hc a m).mp hm
  have hm'' : ¬ m + 1 < d := fun he => hn ⟨(a, m), hm, rfl, he⟩
  intro b hb he hk
  obtain ⟨⟨b, n⟩, hn, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hlt, hv⟩ := (hc b n).mp hn
  have hne : n ≠ m := by
    rintro rfl
    rw [hk] at hv
    exact he (Prod.ext hk (Option.some.inj (hv.symm.trans hm'.2)))
  exact ⟨(b, n), hn, rfl, show n + 1 < d by omega⟩

private theorem supplier_trim (ha : Last d C x) (hi : Isolated B x.1)
    (hy : y ∈ C.image Prod.fst) :
    Supplies (trim (origins d C B) B) y x ↔ Supplies B y x := by
  rw [supplies_iff, supplies_iff]
  refine and_congr_right fun hn => exists_congr fun j => ?_
  simp only [mem_trim, or_true, and_true]
  refine and_congr_left fun _ => and_iff_left_iff_imp.mpr fun hm => ?_
  exact .inl (room_mem (ha.2 _ hy hn (hi _ hm rfl)))

private theorem clean (hg : Tags.Good d l g) (hc : Recent d l C)
    (hp : Tracks g (C.image Prod.fst) g.le B) (hx : x ∈ C.image Prod.fst)
    (hy : y ∈ C.image Prod.fst) (hk : y.1 = x.1) :
    Supplies B y x ↔ g.le x y ≠ true := by
  have hv := hc.subset hg.run hy
  constructor
  · intro hs e
    obtain ⟨hne, j, hm, hn⟩ := supplies_iff.mp hs
    obtain ⟨hj, _, hit⟩ := (hp _ _ _).mp hm
    obtain ⟨z, hz, hzk, he⟩ := hits_key.mp hit
    refine hn ((hp _ _ _).mpr ⟨hj, hx, z, hz, hg.live.inv.rep.trans e he,
      .inr ⟨rfl, hzk, ?_⟩⟩)
    rintro rfl
    exact hne (hg.live.inv.rep.antisymm hg.live.acyclic hk he e)
  · intro hn
    have hne : y ≠ x := fun he => hn (he ▸ hg.live.inv.refl hv)
    refine supplies_iff.mpr ⟨hne, .inr y, (hp _ _ _).mpr ⟨by simp [keep, hy], hy,
      hits_key.mpr ⟨y, hg.live.inv.past_self hv, hk, hg.live.inv.refl hv⟩⟩, ?_⟩
    intro hm
    obtain ⟨_, _, z, hz, he, _⟩ := (hp _ _ _).mp hm
    exact hn (hg.live.inv.rep.trans he (hg.live.inv.past_le hz))

private theorem same_key (hi : Isolated B x.1) (hs : Supplies B y x) : y.1 = x.1 := by
  obtain ⟨_, _, hm, _⟩ := supplies_iff.mp hs
  exact hi _ hm rfl

/-- In a valid window, take the last live source on an isolated key.
A tag remains exactly when it was present and has a live supplier that
lacks the test mark. For the source key in one of its own version rows,
any live supplier suffices. -/
theorem last_mem (hg : Tags.Good d l g) (hc : Recent d l C)
    (hp : Tracks g (C.image Prod.fst) g.le B) (ha : Last d C x) (hi : Isolated B x.1)
    (hx : x ∈ C.image Prod.fst) :
    (i, x, some k) ∈ normal d C B ↔ (i, x, some k) ∈ B ∧
      ∃ y ∈ C.image Prod.fst, Supplies B y x ∧
        (k = x.1 ∧ Outside i x.1 ≠ true ∨ (i, y, Observe.testMark y k) ∉ B) := by
  let A := origins d C B
  have hi' : Isolated (trim A B) x.1 := fun p hp => hi p (Finset.filter_subset _ _ hp)
  simp only [normal, cut, Finset.mem_filter, mem_trim, Option.some_ne_none, or_false,
    Option.mem_def, Option.some.injEq, forall_eq']
  constructor
  · rintro ⟨⟨hm, he⟩, hn⟩
    refine ⟨hm, ?_⟩
    by_contra h
    have hit (y) (hy : y ∈ C.image Prod.fst) (hs : Supplies B y x) :
        (i, y, Observe.testMark y k) ∈ B :=
      by_contra fun e => h ⟨y, hy, hs, .inr e⟩
    have conf (e : k = x.1) (y) (hy : y ∈ C.image Prod.fst) (hs : Supplies B y x) :
        (i, y, none) ∈ B := by
      simpa [Observe.testMark, same_key hi hs, e] using hit y hy hs
    apply hn
    refine ⟨ha, hi', fun e => ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨y, hy, hs⟩ := (supported x he).resolve_left ha.1
      exact by_contra fun u => h ⟨y, live hy, hs, .inl ⟨e, u⟩⟩
    · intro y hy hk
      by_cases hs : Supplies B y x
      · exact .inr (mem_trim.mpr ⟨conf e y hy hs, .inr rfl⟩)
      have hxy := not_not.mp (mt (clean hg hc hp hx hy hk).mpr hs)
      have hw := (hits_past hg.live.inv (extends_old hg.live.inv)
        (hc.subset hg.run hy)).mpr hxy
      rw [hk] at hw
      exact .inl (mem_trim.mpr ⟨(hp _ _ _).mpr ⟨by simp [keep, hy], hx, hw⟩, .inl he⟩)
    · intro y hy hs
      exact mem_trim.mpr ⟨conf e y hy ((supplier_trim ha hi hy).mp hs), .inr rfl⟩
    · intro y hy hs
      have hu := (supplier_trim ha hi hy).mp hs
      refine mem_trim.mpr ⟨?_, .inl (room_mem (hi.room ha hy hu))⟩
      by_cases e : k = x.1
      · obtain ⟨hj, hv, z, hz, he, ht⟩ := (hp _ _ _).mp (conf e y hy hu)
        have hz' := (ht.resolve_left (by simp)).2.1.trans (same_key hi hu)
        exact (hp _ _ _).mpr ⟨hj, hv, hits_key.mpr ⟨z, hz, hz'.trans e.symm, he⟩⟩
      simpa [Observe.testMark, same_key hi hu, e] using hit y hy hu
  · rintro ⟨hm, y, hy, hs, hk⟩
    have hr := hi.room ha hy hs
    have he : x ∈ A := by
      apply closed (B := B) (d := d) (insert x A) (Finset.insert_subset hx live) _
        (Finset.mem_insert_self _ _)
      intro a h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact .inr ⟨y, Finset.mem_insert_of_mem (room_mem hr), hs⟩
      exact .inl h
    refine ⟨⟨hm, he⟩, fun h => ?_⟩
    have hs' := (supplier_trim ha hi hy).mpr hs
    rcases hk with ⟨e, hn⟩ | hn
    · exact hn (h.2.2.1 e).1
    apply hn
    by_cases e : k = x.1
    · simpa [Observe.testMark, same_key hi hs, e] using
        (mem_trim.mp ((h.2.2.1 e).2.2 y hy hs')).1
    simpa [Observe.testMark, same_key hi hs, e] using (mem_trim.mp (h.2.2.2 y hy hs')).1

/-- For each live source without room, only versions of its key reach that key. -/
def Separate (d : ℕ) (C : Finset Cell) (B : Table) : Prop :=
  ∀ x ∈ C.image Prod.fst, ¬ Room d C x → Isolated B x.1

private theorem supplier_iff (he : ∀ i a t, t = none ∨ Room d C a →
    ((i, a, t) ∈ B ↔ (i, a, t) ∈ D)) (hy : Room d C y) :
    Supplies B y x ↔ Supplies D y x := by
  simp only [supplies_iff, he _ _ _ (.inr hy), he _ _ _ (.inl rfl)]

private theorem old_tag (hg : Tags.Good (d + 1) l g) (hh : Tags.Good (d + 1) r h)
    (hn : ¬ Distinguishable .cc (Admissible.stale (d + 1)) l r)
    (hc : Recent (d + 1) l C) (hd : Recent (d + 1) r C)
    (hp : Tracks g (C.image Prod.fst) g.le B) (hq : Tracks h (C.image Prod.fst) h.le D)
    (he : ∀ i a t, t = none ∨ Room (d + 1) C a → ((i, a, t) ∈ B ↔ (i, a, t) ∈ D))
    (hx : x ∈ C.image Prod.fst) (ha : Last (d + 1) C x)
    (hl : Isolated B x.1) (hr : Isolated D x.1)
    (hm : (i, x, some k) ∈ normal (d + 1) C B) :
    (i, x, some k) ∈ normal (d + 1) C D := by
  obtain ⟨hm, y, hy, hs, hk⟩ := (last_mem hg hc hp ha hl hx).mp hm
  have hry := hl.room ha hy hs
  have hs' := (supplier_iff he hry).mp hs
  have hky := same_key hl hs
  have hi := ((hp _ _ _).mp hm).1
  refine (last_mem hh hd hq ha hr hx).mpr ⟨(hq _ _ _).mpr ⟨hi, hx, ?_⟩, y, hy, hs',
    hk.imp_right (mt (he i y _ (.inr hry)).mpr)⟩
  rcases hk with ⟨rfl, ho⟩ | hu
  · cases i with
    | inl => exact (ho rfl).elim
    | inr z =>
      have hz : z ∈ C.image Prod.fst := of_decide_eq_true hi
      have hz' : z.1 = x.1 := by simpa [Outside] using ho
      rw [← hz']
      apply (hits_past hh.live.inv (extends_old hh.live.inv) (hd.subset hh.run hz)).mpr
      by_cases hzx : z = x
      · exact hzx.symm ▸ hh.live.inv.refl (hd.subset hh.run hx)
      by_contra hno
      have hur := (clean hh hd hq hx hz hz').mpr hno
      have hul := (supplier_iff he (ha.2 _ hz hzx hz')).mpr hur
      exact (clean hg hc hp hx hz hz').mp hul
        ((hits_past hg.live.inv (extends_old hg.live.inv) (hc.subset hg.run hz)).mp
          (by rw [hz']; exact ((hp _ _ _).mp hm).2.2))
  · have eq := Observe.via_peer hg hh hn hc hd hi hx hry hky
      ((clean hg hc hp hx hy hky).mp hs) ((clean hh hd hq hx hy hky).mp hs') k
    exact (eq.mp (.inr ((hp _ _ _).mp hm).2.2)).resolve_left fun m =>
      hu ((he i y _ (.inr hry)).mpr ((hq _ _ _).mpr ⟨hi, hy, m⟩))

private theorem missing {t : Option ℕ}
    (hg : Tags.Good (d + 1) l g) (hh : Tags.Good (d + 1) r h)
    (hn : ¬ Distinguishable .cc (Admissible.stale (d + 1)) l r)
    (hc : Recent (d + 1) l C) (hd : Recent (d + 1) r C)
    (hp : Tracks g (C.image Prod.fst) g.le B) (hq : Tracks h (C.image Prod.fst) h.le D)
    (he : ∀ i a t, t = none ∨ Room (d + 1) C a → ((i, a, t) ∈ B ↔ (i, a, t) ∈ D))
    (hm : (i, x, t) ∈ normal (d + 1) C B) (hno : (i, x, t) ∉ normal (d + 1) C D) :
    t ≠ none ∧ x ∈ C.image Prod.fst ∧ ¬ Room (d + 1) C x ∧
      ¬ (Isolated B x.1 ∧ Isolated D x.1) := by
  have hm' := (mem_trim.mp (Finset.mem_filter.mp hm).1).1
  by_cases ht : t = none ∨ Room (d + 1) C x
  · apply False.elim
    apply hno
    refine Finset.mem_filter.mpr ⟨mem_trim.mpr ⟨(he i x t ht).mp hm', ?_⟩, ?_⟩
    · exact ht.elim Or.inr (fun h => .inl (room_mem h))
    · intro k hk ha
      exact ha.1.1 (ht.resolve_left (by rintro rfl; cases hk))
  obtain ⟨ht, hu⟩ := not_or.mp ht
  obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.mp ht
  have hx := ((hp _ _ _).mp hm').2.1
  exact ⟨ht, hx, hu, fun h =>
    hno (old_tag hg hh hn hc hd hp hq he hx (last_of_recent hc hx hu) h.1 h.2 hm)⟩

end Shield

/-- The input is in `Admissible.stale d`. Consider the full CC graph at each
successful prefix. If a key has at least `d` versions, no live version of
another key reaches a writer of this key. -/
def IsolatedFull (d : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  Admissible.stale d l ∧ ∀ p, p <+: l →
    ∀ g, checker.run p = some g → ∀ x y : Version, d ≤ (versions p x.1).length →
      y.2 ∈ (versions p y.1).take d → g.le y x = true → y.1 = x.1

variable {d : ℕ} {l r : List (Arrival ℕ ℕ)} {C : Finset Cell} {B : Table} {g : Graph}

/-- Assume successful runs on inputs in `Admissible.stale d` with the same admissible
continuations and no separating CC continuation. A mark in the first restricted state
that is absent from the second is a key tag from lag `d - 1`. In at least one original
table, a live source of another key reaches the key of this source. -/
theorem hidden_mark {σ τ : State} {i : Index} {x : Version} {t : Option ℕ}
    (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hf : SameFutures (Admissible.stale d) l r)
    (hn : ¬ Distinguishable .cc (Admissible.stale d) l r)
    (hs : (windowChecker d).run l = some σ) (ht : (windowChecker d).run r = some τ)
    (hm : (i, x, t) ∈ (shield d σ).paths) (hno : (i, x, t) ∉ (shield d τ).paths) :
    t ≠ none ∧ (x, d - 1) ∈ σ.cells ∧
      ∃ j y, y.1 ≠ x.1 ∧ (j, y, some x.1) ∈ σ.paths ∪ τ.paths := by
  by_cases hd : d ≤ 1
  · rw [run_small hd] at hs ht
    obtain rfl := Option.some.inj (hs.symm.trans ht)
    exact (hno hm).elim
  obtain _ | d := d
  · omega
  obtain ⟨_, hp, hc, hu⟩ := Observe.graph (by omega) hl hs
  obtain ⟨_, hq, he, hw⟩ := Observe.graph (by omega) hr ht
  obtain ⟨eq, hv⟩ := visible_marks hl hr hf hn hs ht
  simp only [shield] at hm hno
  rw [← eq] at he hw hno
  obtain ⟨hkey, hx, hroom, hcross⟩ := Shield.missing hp hq hn hc he hu hw hv hm hno
  refine ⟨hkey, ?_, by_contra fun h => hcross ⟨?_, ?_⟩⟩
  · obtain ⟨⟨a, m⟩, hcell, rfl⟩ := Finset.mem_image.mp hx
    have hlt := ((hc a m).mp hcell).1
    have hn : ¬ m + 1 < d + 1 := fun e => hroom ⟨(a, m), hcell, rfl, e⟩
    exact (show m = d + 1 - 1 by omega) ▸ hcell
  · rintro ⟨j, y, t⟩ m e
    change t = some x.1 at e
    subst t
    exact by_contra fun hn => h ⟨j, y, hn, Finset.mem_union_left _ m⟩
  · rintro ⟨j, y, t⟩ m e
    change t = some x.1 at e
    subst t
    exact by_contra fun hn => h ⟨j, y, hn, Finset.mem_union_right _ m⟩

/-- Every prefix of an input in `IsolatedFull d` belongs to the same class. -/
theorem IsolatedFull.of_prefix (hl : IsolatedFull d l) (hp : r <+: l) :
    IsolatedFull d r :=
  ⟨hl.1.of_prefix hp, fun p h => hl.2 p (h.trans hp)⟩

private theorem IsolatedFull.separate (hl : IsolatedFull d l) (hg : Tags.Good d l g)
    (hc : Recent d l C) (ht : Tracks g (C.image Prod.fst) g.le B) :
    Shield.Separate d C B := by
  have hs := hl.2 l (List.prefix_refl _)
  intro x hx hn
  obtain ⟨⟨x, m⟩, hm, rfl⟩ := Finset.mem_image.mp hx
  have he : d ≤ (versions l x.1).length := by
    have hlt := (List.getElem?_eq_some_iff.mp ((hc x m).mp hm).2).1
    have hno : ¬ m + 1 < d := fun e => hn ⟨(x, m), hm, rfl, e⟩
    omega
  rintro ⟨i, a, t⟩ ha ht'
  change t = some x.1 at ht'
  subst t
  obtain ⟨_, hv, hit⟩ := (ht _ _ _).mp ha
  obtain ⟨y, _, hk, hay⟩ := hits_key.mp hit
  exact (hs _ hg.run y a (by rw [hk]; exact he) (hc.mem.mp hv) hay).trans hk

/-- In the full CC graph at each successful prefix, assume no live version
of another key reaches a writer of a key with a full window. Versions can expire.
For inputs in `IsolatedFull d` with the same admissible continuations, different
restricted states imply different CC verdicts on some common continuation.
The continuation can use all of `Admissible.stale d`. -/
theorem exactRel_shield_isolated (d : ℕ) :
    (shieldChecker d).ExactRel .cc (Admissible.stale d) (IsolatedFull d) := by
  by_cases hd : d ≤ 1
  · exact (exactRel_shield_small hd).mono fun _ h => h.1
  obtain _ | d := d
  · omega
  intro l r hl hr hf hne
  by_contra hn
  apply hne
  have hv : (windowChecker (d + 1)).verdictAfter l = true ↔
      (windowChecker (d + 1)).verdictAfter r = true := by
    rw [monitors _ _ hl.1, monitors _ _ hr.1]
    exact not_not.mp fun h => hn ⟨[], by simpa using hl.1, by simpa using hr.1, by simpa using h⟩
  rw [run_shield hl.1, run_shield hr.1]
  rw [verdictAfter, verdictAfter] at hv
  cases hs : (windowChecker (d + 1)).run l <;>
    cases ht : (windowChecker (d + 1)).run r <;> rw [hs, ht] at hv
  · simp [windowChecker] at hv
  · simp [windowChecker] at hv
  obtain ⟨_, hp, hc, hu⟩ := Observe.graph (by omega) hl.1 hs
  obtain ⟨_, hq, he, hw⟩ := Observe.graph (by omega) hr.1 ht
  obtain ⟨eq, hm⟩ := visible_marks hl.1 hr.1 hf hn hs ht
  have ha := hl.separate hp hc hu
  have hb := hr.separate hq he hw
  rw [← eq] at he hw hb
  simp only [Option.map_some, shield, ← eq]
  apply congrArg (fun T => some (State.mk _ T))
  apply Finset.Subset.antisymm
  · rintro ⟨i, x, t⟩ m
    by_contra e
    obtain ⟨_, hx, hu, hi⟩ := Shield.missing hp hq hn hc he hu hw hm m e
    exact hi ⟨ha _ hx hu, hb _ hx hu⟩
  · rintro ⟨i, x, t⟩ m
    by_contra e
    obtain ⟨_, hx, hu, hi⟩ := Shield.missing hq hp (fun h => hn (distinguishable_symm h))
      he hc hw hu (fun i a t h => (hm i a t h).symm) m e
    exact hi ⟨hb _ hx hu, ha _ hx hu⟩

/-- At any depth, the checker is relatively exact on inputs in `Admissible.stale d`
with writes on at most one key. The number of sessions and versions is unrestricted.
Common continuations in `Admissible.stale d` can use other keys. -/
theorem exactRel_shield_one_key (d : ℕ) :
    (shieldChecker d).ExactRel .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ ∃ k, ∀ a ∈ l, ∀ j, a.txn.Writes j → j = k) := by
  apply (exactRel_shield_isolated d).mono
  rintro l ⟨hl, k, hk⟩
  refine ⟨hl, fun p hp g hg x y _ _ he => ?_⟩
  have key (z : Version) (hz : z ∈ g.vers) : z.1 = k := by
    obtain ⟨a, ha, hw⟩ := (vers_run hg z).mp hz
    exact hk a (hp.subset ha) _ (Txn.writes_of_lastWrite hw)
  obtain ⟨hy, hx⟩ := (inv_run (hl.of_prefix hp).1.noLateWriter hg).le_mem he
  exact (key y hy).trans (key x hx).symm

end IsolationMonitoring.Optimal.CC.Window
