module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowProjected

/-!
# A covered key tag at window size two

Only the two writers of key 0 can reach a version of that key. Until the next
write of key 0, a row can differ in a key tag of the older writer if the newer
writer already has that tag in the row. The tag must refer to a different key.
The next write removes the older source. `not_exactRel_project_two` uses two
prefixes that differ in one such tag after projection.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys Staleness OnlineChecker

namespace Cover

/-- The oldest version of key 0. -/
private def old : Version := (0, 0)

/-- The newer version of key 0. -/
private def next : Version := (0, 1)

/-- Only the two writers of key 0 can reach a version of key 0. -/
private def Only (B : Table) : Prop :=
  ∀ p ∈ B, p.2.2 = some 0 → p.2.1 = old ∨ p.2.1 = next

/-- A missing mark of the older source has a witness at the newer source. -/
private def Covered (B D : Table) : Prop :=
  ∀ i a t, (i, a, t) ∈ B → (i, a, t) ∈ D ∨
    a = old ∧ ∃ k, k ≠ 0 ∧ t = some k ∧ (i, next, some k) ∈ D

/-- Each table covers the other table, and both have only two sources for key 0. -/
private structure Agree (B D : Table) : Prop where
  left : Only B
  right : Only D
  lr : Covered B D
  rl : Covered D B

variable {B D : Table} {L W : Finset Version} {s : ℕ} {rs : List Version}
  {a b x : Version} {i : Index} {t : Option ℕ} {k : ℕ}
  {g : Graph} {r : Order} {H : History ℕ ℕ}

private theorem Agree.mem (h : Agree B D) (ha : a ≠ old ∨ t = none ∨ t = some 0) :
    (i, a, t) ∈ B ↔ (i, a, t) ∈ D := by
  have e : ¬ (a = old ∧ ∃ k, k ≠ 0 ∧ t = some k) := by
    rintro ⟨rfl, j, hj, rfl⟩
    simp [hj] at ha
  constructor
  · exact fun m => (h.lr _ _ _ m).resolve_right fun ⟨u, j, v, w, _⟩ => e ⟨u, j, v, w⟩
  · exact fun m => (h.rl _ _ _ m).resolve_right fun ⟨u, j, v, w, _⟩ => e ⟨u, j, v, w⟩

private theorem Agree.parent (h : Agree B D) (ha : a ≠ old ∨ t = none ∨ t = some 0) :
    (a, t) ∈ parents B s rs ↔ (a, t) ∈ parents D s rs := by
  simp only [Projection.parent_iff, h.mem ha]

private theorem Covered.parent (h : Covered B D) (hm : (a, t) ∈ parents B s rs) :
    (a, t) ∈ parents D s rs ∨
      a = old ∧ ∃ k, k ≠ 0 ∧ t = some k ∧ (next, some k) ∈ parents D s rs := by
  simp only [Projection.parent_iff] at hm ⊢
  rcases hm with hm | ⟨x, hx, hm⟩
  · rcases h _ _ _ hm with he | ⟨rfl, j, hj, rfl, he⟩
    · exact .inl (.inl he)
    · exact .inr ⟨rfl, j, hj, rfl, .inl he⟩
  · rcases h _ _ _ hm with he | ⟨rfl, j, hj, rfl, he⟩
    · exact .inl (.inr ⟨x, hx, he⟩)
    · exact .inr ⟨rfl, j, hj, rfl, .inr ⟨x, hx, he⟩⟩

private theorem Only.parent (h : Only B) (hm : (a, some 0) ∈ parents B s rs) :
    a = old ∨ a = next := by
  rcases Projection.parent_iff.mp hm with hm | ⟨_, _, hm⟩ <;> exact h _ hm rfl

/-- Add the paths of one read, before updating the session. -/
private def link (B : Table) (L : Finset Version) (s : ℕ) (rs : List Version)
    (x : Version) := spread B (incoming B L (parents B s rs) x) x

private theorem Only.link (h : Only B) : Only (link B L s rs x) := by
  rintro ⟨i, a, t⟩ hm ht
  change t = some 0 at ht
  subst t
  rcases mem_spread.mp hm with hm | ⟨ha, k, hx, he⟩
  · exact h _ hm rfl
  obtain rfl : 0 = k := by simpa [Tag] using he
  have hk : x.1 = 0 := (h _ hx rfl).elim (congrArg Prod.fst) (congrArg Prod.fst)
  apply h.parent (s := s) (rs := rs)
  rw [← hk]
  exact (Finset.mem_filter.mp ha).2.1

private theorem follow (hg : Inv H g) (hr : Extends g r) (ht : Tracks g L r D)
    (hl : L ⊆ g.vers) (hx : x ∈ L) (ha : a ∈ L)
    (hp : (a, some x.1) ∈ parents D s rs) (hm : (i, x, some k) ∈ D) :
    (i, a, some k) ∈ link D L s rs x := by
  apply mem_spread.mpr
  by_cases he : (a, some x.1) ∈ lookup D (.inr x)
  · have hax := (hits_past hg hr (hl hx)).mp ((ht _ _ _).mp (mem_lookup.mp he)).2.2
    obtain ⟨hi, _, hh⟩ := (ht _ _ _).mp hm
    obtain ⟨z, hz, hk, he⟩ := hits_key.mp hh
    exact .inl ((ht _ _ _).mpr ⟨hi, ha, hits_key.mpr ⟨z, hz, hk, hr.trans hax he⟩⟩)
  · exact .inr ⟨Finset.mem_filter.mpr ⟨ha, hp, he⟩, k, hm, .inl rfl⟩

private theorem Agree.link_lr (h : Agree B D)
    (hg : Inv H g) (hr : Extends g r) (ht : Tracks g L r D)
    (hl : L ⊆ g.vers) (hx : x ∈ L) (hb : next ∈ L) :
    Covered (link B L s rs x) (link D L s rs x) := by
  intro i a t hm
  rcases mem_spread.mp hm with hm | ⟨ha, k, hk, ht'⟩
  · rcases h.lr _ _ _ hm with he | ⟨rfl, j, hj, rfl, he⟩
    · exact .inl (mem_spread.mpr (.inl he))
    · exact .inr ⟨rfl, j, hj, rfl, mem_spread.mpr (.inl he)⟩
  obtain ⟨ha, hp, hn⟩ := Finset.mem_filter.mp ha
  by_cases hv : a ≠ old ∨ x.1 = 0
  · have hu : a ≠ old ∨ some x.1 = none ∨ some x.1 = some 0 :=
      hv.imp_right fun e => .inr (congrArg some e)
    have ha' : a ∈ incoming D L (parents D s rs) x :=
      Finset.mem_filter.mpr ⟨ha, (h.parent hu).mp hp,
        fun e => hn (mem_lookup.mpr ((h.mem hu).mpr (mem_lookup.mp e)))⟩
    rcases h.lr _ _ _ hk with he | ⟨rfl, j, hj, he, hnext⟩
    · exact .inl (mem_spread.mpr (.inr ⟨ha', k, he, ht'⟩))
    obtain rfl := Option.some.inj he
    have hz : a = old ∨ a = next := h.left.parent hp
    have he' : t = some k := ht'.resolve_right fun h' => hj
      (h'.2.1.trans (hz.elim (fun e => e ▸ rfl) (fun e => e ▸ rfl)))
    subst t
    rcases hz with rfl | rfl
    · exact .inr ⟨rfl, k, hj, rfl, mem_spread.mpr (.inl hnext)⟩
    · exact .inl (mem_spread.mpr (.inl hnext))
  push Not at hv
  obtain ⟨rfl, hx'⟩ := hv
  have hz : k ≠ 0 := by
    rintro rfl
    exact hx' ((h.left _ hk rfl).elim (congrArg Prod.fst) (congrArg Prod.fst))
  obtain rfl : t = some k := ht'.resolve_right fun e => hz e.2.1
  have hk' := (h.mem (.inl (show x ≠ old from fun e => hx' (e ▸ rfl)))).mp hk
  rcases h.lr.parent hp with hp | ⟨_, j, _, hj, hp⟩
  · exact .inl (follow hg hr ht hl hx ha hp hk')
  · exact .inr ⟨rfl, k, hz, rfl, follow hg hr ht hl hx hb (hj.symm ▸ hp) hk'⟩

private theorem Agree.symm (h : Agree B D) : Agree D B :=
  ⟨h.right, h.left, h.rl, h.lr⟩

/-- Both scans fail or both scans give tables with the same coverage property. -/
private inductive Scanned : Option Table → Option Table → Prop
  | fail : Scanned none none
  | ok {B D : Table} (h : Agree B D) : Scanned (some B) (some D)

private theorem Agree.scan {g' : Graph} {H' : History ℕ ℕ} {r' : Order}
    (h : Agree B D) (hg : Inv H g) (hg' : Inv H' g')
    (hl : L ⊆ g.vers) (hl' : L ⊆ g'.vers) (hb : next ∈ L)
    (hrs : ∀ x ∈ rs, x ∈ L) (s : ℕ) (xs : List Version) (hs : ∀ x ∈ xs, x ∈ L)
    (hr : Extends g r) (hr' : Extends g' r') (ht : Tracks g L r B)
    (ht' : Tracks g' L r' D) :
    Scanned (Window.scan L s rs B xs) (Window.scan L s rs D xs) := by
  induction xs generalizing B D r r' with
  | nil => exact .ok h
  | cons x xs ih =>
    have hx := hs x List.mem_cons_self
    have he := h.parent (a := x) (s := s) (rs := rs) (.inr (.inl rfl))
    simp only [Window.scan, he]
    split
    · exact .fail
    next hn =>
      have hc : ¬ conflict r (g.parents s rs) x = true :=
        fun e => hn (he.mp ((ht.parents hrs).mpr ⟨hx, hits_conflict.mpr e⟩))
      have hc' : ¬ conflict r' (g'.parents s rs) x = true :=
        fun e => hn ((ht'.parents hrs).mpr ⟨hx, hits_conflict.mpr e⟩)
      exact ih ⟨h.left.link, h.right.link, h.link_lr hg' hr' ht' hl' hx hb,
        h.symm.link_lr hg hr ht hl hx hb⟩ (fun y hy => hs _ (List.mem_cons_of_mem _ hy))
        (hr.extend _ _) (hr'.extend _ _) (ht.spread hg hr hl hrs hx hc)
        (ht'.spread hg' hr' hl' hrs hx hc')

private theorem Only.store_only (h : Only B) (hw : ∀ z ∈ W, z.1 ≠ 0) :
    Only (store B s rs W L) := by
  rintro ⟨i, a, t⟩ hm ht
  change t = some 0 at ht
  subst t
  obtain ⟨_, _, he⟩ := mem_replaceRows.mp hm
  split at he
  · rcases mem_written.mp he with he | ⟨_, z, hz, hh⟩
    · exact h.parent he
    · exact (hw z hz (by simpa [Tag, eq_comm] using hh)).elim
  · exact h _ he rfl

private theorem Agree.store_mem (h : Agree B D) (ha : a ≠ old) :
    (i, a, t) ∈ store B s rs W L ↔ (i, a, t) ∈ store D s rs W L := by
  have he : a ∈ (parents B s rs).image Prod.fst ↔ a ∈ (parents D s rs).image Prod.fst := by
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, t⟩, hm, rfl⟩
      exact ⟨_, (h.parent (.inl ha)).mp hm, rfl⟩
    · rintro ⟨⟨_, t⟩, hm, rfl⟩
      exact ⟨_, (h.parent (.inl ha)).mpr hm, rfl⟩
  simp only [store, mem_replaceRows, mem_written, h.mem (.inl ha), h.parent (.inl ha), he]

private theorem Agree.store_lr (h : Agree B D) (hw : ∀ z ∈ W, z.1 ≠ 0) (hb : next ∈ L) :
    Covered (store B s rs W L) (store D s rs W L) := by
  intro i a t hm
  by_cases ha : a ≠ old
  · exact .inl ((h.store_mem ha).mp hm)
  obtain rfl := not_not.mp ha
  obtain ⟨hi, ha, he⟩ := mem_replaceRows.mp hm
  by_cases hu : i ∈ indices s W
  · rw [ite_eq_left hu] at he
    have put {x t} (hx : x ∈ L) (hp : (x, t) ∈ written (parents D s rs) W) :
        (i, x, t) ∈ store D s rs W L :=
      mem_replaceRows.mpr ⟨hi, hx, by rwa [ite_eq_left hu]⟩
    rcases mem_written.mp he with hp | ⟨hs, z, hz, ht⟩
    · rcases h.lr.parent hp with e | ⟨_, k, hk, rfl, e⟩
      · exact .inl (put ha (mem_written.mpr (.inl e)))
      · exact .inr ⟨rfl, k, hk, rfl, put hb (mem_written.mpr (.inl e))⟩
    · have hk := hw z hz
      have hn : old ∉ W := fun e => hw _ e rfl
      obtain rfl : t = some z.1 := ht.resolve_right fun e => hk e.2.1
      obtain ⟨⟨x, u⟩, he, rfl'⟩ := Finset.mem_image.mp (hs.resolve_left hn)
      change x = old at rfl'
      subst x
      rcases h.lr.parent he with e | ⟨_, j, _, _, e⟩
      · exact .inl (put ha (mem_written.mpr (.inr
          ⟨.inr (Finset.mem_image.mpr ⟨_, e, rfl⟩), z, hz, .inl rfl⟩)))
      · exact .inr ⟨rfl, z.1, hk, rfl, put hb (mem_written.mpr (.inr
          ⟨.inr (Finset.mem_image.mpr ⟨_, e, rfl⟩), z, hz, .inl rfl⟩))⟩
  · rw [ite_eq_right hu] at he
    rcases h.lr _ _ _ he with e | ⟨_, k, hk, rfl, e⟩
    · exact .inl (mem_replaceRows.mpr ⟨hi, ha, by rwa [ite_eq_right hu]⟩)
    · exact .inr ⟨rfl, k, hk, rfl, mem_replaceRows.mpr ⟨hi, hb, by rwa [ite_eq_right hu]⟩⟩

/-- Either the runs coincide or the two live versions of key 0 cover all differences. -/
private inductive Related : Option State → Option State → Prop
  | same (o) : Related o o
  | live {C : Finset Cell} {B D : Table} (last : (old, 1) ∈ C) (prev : (old, 0) ∉ C)
      (newer : (next, 0) ∈ C) (agree : Agree B D) : Related (some ⟨C, B⟩) (some ⟨C, D⟩)

variable {C : Finset Cell} {e : Arrival ℕ ℕ} {l r' : List (Arrival ℕ ℕ)}

private theorem Agree.push (h : Agree B D) (hc : (old, 1) ∈ C) (hp : (old, 0) ∉ C)
    (hn : (next, 0) ∈ C) (ha : old ∉ e.txn.writes) :
    Related (some ((State.mk C B).push 2 e B)) (some ((State.mk C D).push 2 e D)) := by
  let C' := slide 2 C e.txn
  let L := C'.image Prod.fst
  let update := fun T => store T e.sid e.txn.extReads e.txn.writes L
  change Related (some ⟨C', update B⟩) (some ⟨C', update D⟩)
  by_cases hw : e.txn.Writes 0
  · have hout : old ∉ L := by
      intro hm
      obtain ⟨⟨x, j⟩, hj, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hlt, ⟨k, hk, he⟩ | ⟨he, _⟩⟩ := mem_slide.mp hj
      · rw [ite_eq_left (show e.txn.Writes old.1 from hw)] at he
        exact hp ((show k = 0 by omega) ▸ hk)
      · exact ha he
    have eq : update B = update D := by
      ext ⟨i, b, t⟩
      by_cases hb : b = old
      · simp [update, store, mem_replaceRows, hb, hout]
      · exact h.store_mem hb
    rw [eq]
    exact .same _
  have hw' : ¬ e.txn.Writes old.1 := hw
  have hwz : ∀ z ∈ e.txn.writes, z.1 ≠ 0 := by
    intro z hz he
    exact hw (he ▸ Txn.writes_of_lastWrite (Txn.mem_writes.mp hz))
  have hc' : (old, 1) ∈ C' :=
    mem_slide.mpr ⟨by decide, Or.inl ⟨1, hc, ite_eq_right hw'⟩⟩
  have hn' : (next, 0) ∈ C' :=
    mem_slide.mpr ⟨by decide, Or.inl ⟨0, hn, ite_eq_right hw'⟩⟩
  have hl : next ∈ L := Finset.mem_image.mpr ⟨_, hn', rfl⟩
  refine Related.live hc' ?_ hn' ⟨h.left.store_only hwz, h.right.store_only hwz,
    h.store_lr hwz hl, h.symm.store_lr hwz hl⟩
  simpa [C', mem_slide, hw', ha] using hp

private theorem Related.step {o p : Option State} (h : Related o p)
    (hl : Admissible.stale 2 (l ++ [e])) (hr : Admissible.stale 2 (r' ++ [e]))
    (he : (windowChecker 2).run l = o) (he' : (windowChecker 2).run r' = p) :
    Related ((windowChecker 2).step o e) ((windowChecker 2).step p e) := by
  cases h with
  | same => exact .same _
  | @live C B D hc hp hn h =>
    obtain ⟨g, hg, hl, ht, hrs, hf⟩ := Projection.tracked le_rfl hl he
    obtain ⟨g', hg', hr, ht', _⟩ := Projection.tracked le_rfl hr he'
    have ha := hf old (Finset.mem_image.mpr ⟨_, hc, rfl⟩)
    have hb : next ∈ C.image Prod.fst := Finset.mem_image.mpr ⟨_, hn, rfl⟩
    have hs := h.scan hg hg' hl hr hb hrs e.sid e.txn.extReads hrs
      (extends_old hg) (extends_old hg') ht ht'
    let finish := fun T => (State.mk C T).push 2 e T
    suffices ∀ u v, Scanned u v → Related (u.map finish) (v.map finish) from this _ _ hs
    intro u v hu
    cases hu with
    | fail => exact .same _
    | ok h => exact h.push hc hp hn ha

/-! ### Two inputs with the same admissible continuations -/

/-- The first two sessions write both keys. Session 2 reads one value of each key. -/
def start : List (Arrival ℕ ℕ) :=
  [writeAt 0 (0, 0), writeAt 1 (0, 1), writeAt 0 (1, 0), writeAt 1 (1, 1),
    Probes.read 1 (1, 0), Probes.read 2 (0, 0), Probes.read 2 (1, 1)]

/-- Session 3 replaces both versions of key 1. -/
def replaceKeyOne (l : List (Arrival ℕ ℕ)) :=
  l ++ [writeAt 3 (1, 2)] ++ [writeAt 3 (1, 3)]

/-- Session 2 reads just the newer value of key 1 before both versions leave. -/
def first := replaceKeyOne start

/-- Session 2 also reads the older value of key 1 before both versions leave. -/
def second := replaceKeyOne (start ++ [Probes.read 2 (1, 0)])

private theorem stale_first : Admissible.stale 2 first := by
  refine ⟨by decide +kernel, ?_⟩
  unfold Fresh
  rw [List.forall_prefix_concat_iff]
  decide +kernel

private theorem stale_second : Admissible.stale 2 second := by
  refine ⟨by decide +kernel, ?_⟩
  unfold Fresh
  rw [List.forall_prefix_concat_iff]
  decide +kernel

private theorem futures : SameFutures (Admissible.stale 2) first second := by
  apply sameFutures_of_versions stale_first stale_second
  intro k
  simp only [first, second, replaceKeyOne, versions_concat]
  rfl

/-- Check all marks in a finite table. -/
private instance (B : Table) : Decidable (Only B) := by
  unfold Only
  infer_instance

/-- The state at window size two, before projection. -/
private def result (l : List (Arrival ℕ ℕ)) : Option State := (windowChecker 2).run l

private theorem initial : Related ((windowChecker 2).run first) ((windowChecker 2).run second) := by
  let p := result first
  let q := result second
  let hp : p.isSome := by decide +kernel
  let hq : q.isSome := by decide +kernel
  let σ := p.get hp
  let τ := q.get hq
  let extra : Index × Mark := (.inl 2, old, some 1)
  have he : τ = ⟨σ.cells, insert extra σ.paths⟩ := by
    change State.mk τ.cells τ.paths = _
    rw [State.mk.injEq]
    exact ⟨by decide +kernel, Finset.Subset.antisymm (by decide +kernel) (by decide +kernel)⟩
  change Related p q
  rw [show p = some σ from (Option.some_get hp).symm,
    show q = some τ from (Option.some_get hq).symm, he]
  refine Related.live (C := σ.cells) (B := σ.paths) (D := insert extra σ.paths)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · exact fun _ _ _ h => .inl (Finset.mem_insert_of_mem h)
  · intro i a t hm
    rcases Finset.mem_insert.mp hm with he | he
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
      exact .inr ⟨rfl, 1, by decide, rfl, by decide +kernel⟩
    · exact .inl he

private theorem run {w : List (Arrival ℕ ℕ)} (hw : Admissible.stale 2 (first ++ w)) :
    Related ((windowChecker 2).run (first ++ w)) ((windowChecker 2).run (second ++ w)) := by
  induction w using List.reverseRecOn with
  | nil => exact initial
  | append_singleton w e ih =>
    have hw' := (futures _).mp hw
    rw [← List.append_assoc] at hw hw'
    rw [← List.append_assoc, ← List.append_assoc, run_concat, run_concat]
    exact (ih (hw.of_prefix (List.prefix_append _ _))).step hw hw' rfl rfl

/-- Both inputs have staleness two and admit the same continuations. They give
different projected states, although no admissible continuation separates them at CC. -/
theorem pair :
    Admissible.stale 2 first ∧ Admissible.stale 2 second ∧
    SameFutures (Admissible.stale 2) first second ∧
    (projectChecker 2).run first ≠ (projectChecker 2).run second ∧
    ¬ Distinguishable .cc (Admissible.stale 2) first second := by
  refine ⟨stale_first, stale_second, futures, ?_, ?_⟩
  · rw [run_project stale_first, run_project stale_second]
    change (result first).map (project 2) ≠ (result second).map (project 2)
    decide +kernel
  · rintro ⟨w, hw, hw', hn⟩
    apply hn
    rw [← monitors 2 _ hw, ← monitors 2 _ hw', verdictAfter, verdictAfter]
    have he : ∀ o p, Related o p →
        (windowChecker 2).verdict o = (windowChecker 2).verdict p := by
      intro o p hr
      cases hr <;> rfl
    rw [he _ _ (run hw)]

end Cover

/-- At window size two the projected CC checker keeps a tag that no admissible
continuation can observe. It fails relative exactness on `Admissible.stale 2`. -/
theorem not_exactRel_project_two :
    ¬ (projectChecker 2).ExactRel .cc (Admissible.stale 2) (Admissible.stale 2) := by
  intro h
  obtain ⟨hl, hr, hf, he, hn⟩ := Cover.pair
  exact hn (h _ _ hl hr hf he)

end IsolationMonitoring.Optimal.CC.Window
