module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowCorrect
public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.EmptyInput

/-!
# A mark that no admissible continuation can observe

After two writes by session 0, a read of the older version by session 1 adds a mark.
Every row with another source that reaches key 0 already records a conflict for the
older version. With this property, the proof ignores the key tags of the older
version until the next write of key 0. The write removes the older version from the window.

`sameFutures_of_versions` gives equal admissible continuations for two inputs
with identical version lists. `not_exactRel_two` excludes relative exactness of
the CC window checker at size two.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys OnlineChecker Staleness
open Txn (writes mem_writes)

/-- Inputs in `Admissible.stale d` with the same version list for each key
admit the same continuations. -/
theorem sameFutures_of_versions {d : ℕ} {l r : List (Arrival ℕ ℕ)}
    (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (he : ∀ k, versions l k = versions r k) :
    SameFutures (Admissible.stale d) l r := by
  have hw : SameFutures Admissible.writerFirst l r := by
    apply sameFutures_writerFirst_of_lastWrite hl.1 hr.1
    intro k v
    rw [← mem_versions, ← mem_versions, he]
  have hv (w : List (Arrival ℕ ℕ)) (k : ℕ) :
      versions (l ++ w) k = versions (r ++ w) k := by
    induction w using List.reverseRecOn with
    | nil => simpa using he k
    | append_singleton w a ih =>
      rw [← List.append_assoc, ← List.append_assoc, versions_concat, versions_concat, ih]
  intro w
  refine and_congr (hw w) ?_
  induction w using List.reverseRecOn with
  | nil => simpa using iff_of_true hl.2 hr.2
  | append_singleton w a ih =>
    rw [← List.append_assoc, ← List.append_assoc, fresh_concat, fresh_concat, ih]
    simp only [hv]

/-- The table after insertion of the writes and removal of expired versions. -/
def store (B : Table) (s : ℕ) (rs : List Version) (W L : Finset Version) :=
  replaceRows B (indices s W) (written (parents B s rs) W) L

namespace Hidden

/-- The older version of key 0. -/
private def old : Version := (0, 0)

/-- The version reaches itself. In any row where a different source reaches key 0,
the row records a conflict for the old version. -/
private def Safe (B : Table) : Prop :=
  (.inr old, old, some 0) ∈ B ∧
    ∀ p ∈ B, p.2.1 ≠ old → p.2.2 = some 0 → (p.1, old, none) ∈ B

/-- Check the condition on the finite set of marks. -/
private instance (B : Table) : Decidable (Safe B) := by
  unfold Safe
  apply @instDecidableAnd

/-- The tables agree except for key tags of the old source. -/
private structure Agree (B D : Table) : Prop where
  left : Safe B
  right : Safe D
  mem : ∀ i b t, b ≠ old ∨ t = none → ((i, b, t) ∈ B ↔ (i, b, t) ∈ D)

variable {B D : Table} {L W : Finset Version} {s : ℕ} {rs : List Version}
  {x b : Version} {i : Index} {t : Option ℕ}

private theorem Safe.parent_mark (h : Safe B) (hb : b ≠ old)
    (hm : (b, some 0) ∈ parents B s rs) : (old, none) ∈ parents B s rs := by
  simp only [Window.parents, Finset.mem_union, Finset.mem_biUnion, mem_lookup] at hm ⊢
  rcases hm with hm | ⟨y, hy, hm⟩
  · exact Or.inl (h.2 _ hm hb rfl)
  · exact Or.inr ⟨y, hy, h.2 _ hm hb rfl⟩

private theorem Agree.parent_iff (h : Agree B D) (ht : b ≠ old ∨ t = none) :
    (b, t) ∈ parents B s rs ↔ (b, t) ∈ parents D s rs := by
  simp only [Window.parents, Finset.mem_union, Finset.mem_biUnion, mem_lookup, h.mem _ b t ht]

private theorem Safe.read_old (h : Safe B) (hc : (old, none) ∉ parents B s rs) :
    spread B (incoming B L (parents B s rs) old) old = B := by
  ext ⟨i, b, t⟩
  rw [mem_spread, or_iff_left]
  rintro ⟨hb, _⟩
  obtain ⟨_, hm, hn⟩ := Finset.mem_filter.mp hb
  by_cases he : b = old
  · subst b
    exact hn (mem_lookup.mpr h.1)
  · exact hc (h.parent_mark he hm)

private theorem Safe.after_spread (h : Safe B) (hx : x ≠ old) (L : Finset Version) :
    Safe (spread B L x) := by
  refine ⟨mem_spread.mpr (Or.inl h.1), ?_⟩
  rintro ⟨i, b, t⟩ hm hb ht
  change t = some 0 at ht
  subst t
  apply mem_spread.mpr
  left
  rcases mem_spread.mp hm with hm | ⟨_, k, hk, ht⟩
  · exact h.2 _ hm hb rfl
  · obtain rfl : 0 = k := by simpa [Tag] using ht
    exact h.2 (i, x, some 0) hk hx rfl

private theorem Safe.conflict (h : Safe B) (hx : x ≠ old) (L : Finset Version) :
    (i, old, none) ∈ spread B L x ↔ (i, old, none) ∈ B := by
  rw [mem_spread]
  refine ⟨?_, Or.inl⟩
  rintro (hm | ⟨_, k, hk, ht⟩)
  · exact hm
  · obtain rfl : k = 0 := by simpa [Tag, old] using ht
    exact h.2 (i, x, some 0) hk hx rfl

private theorem Agree.read (h : Agree B D) (L : Finset Version)
    (hc : (x, none) ∉ parents B s rs) :
    Agree (spread B (incoming B L (parents B s rs) x) x)
      (spread D (incoming D L (parents D s rs) x) x) := by
  by_cases hx : x = old
  · subst x
    have hd := mt (h.parent_iff (.inr rfl)).mpr hc
    rwa [h.left.read_old hc, h.right.read_old hd]
  refine ⟨h.left.after_spread hx _, h.right.after_spread hx _, fun i b t ht => ?_⟩
  by_cases hb : b = old
  · subst b
    obtain rfl := ht.resolve_left (by simp)
    rw [h.left.conflict hx, h.right.conflict hx, h.mem _ _ _ ht]
  · simp only [mem_spread, incoming, Finset.mem_filter, mem_lookup, h.mem _ b _ (.inl hb),
      h.mem _ x _ (.inl hx), h.parent_iff (s := s) (rs := rs) (b := b) (.inl hb)]

/-! ### Writes and removal of the oldest version -/

private theorem Safe.store_safe (h : Safe B) (hl : old ∈ L)
    (hw : ∀ z ∈ W, z.1 ≠ 0) : Safe (store B s rs W L) := by
  have hn : old ∉ W := fun he => hw _ he rfl
  constructor
  · simpa [store, mem_replaceRows, keep, hl, indices, hn] using h.1
  rintro ⟨i, b, t⟩ hm hb ht
  change t = some 0 at ht
  subst t
  obtain ⟨hk, _, hm⟩ := mem_replaceRows.mp hm
  refine mem_replaceRows.mpr ⟨hk, hl, ?_⟩
  by_cases hi : i ∈ indices s W
  · rw [ite_eq_left hi] at hm ⊢
    apply mem_written.mpr
    rcases mem_written.mp hm with hm | ⟨_, z, hz, he⟩
    · exact Or.inl (h.parent_mark hb hm)
    · exact (hw z hz (by simpa [Tag, eq_comm] using he)).elim
  · rw [ite_eq_right hi] at hm ⊢
    exact h.2 (i, b, some 0) hm hb rfl

private theorem Agree.store_iff (h : Agree B D)
    (ht : b ≠ old ∨ t = none ∧ ∀ z ∈ W, z.1 ≠ 0) :
    (i, b, t) ∈ store B s rs W L ↔ (i, b, t) ∈ store D s rs W L := by
  have ha : b ≠ old ∨ t = none := ht.imp_right And.left
  simp only [store, mem_replaceRows, mem_written, h.mem _ _ _ ha, h.parent_iff ha]
  by_cases hb : b = old
  · obtain ⟨rfl, hw⟩ := ht.resolve_left (not_not.mpr hb)
    subst b
    have hn : ¬ ∃ z ∈ W, Tag old none z.1 (z ≠ old) := by
      rintro ⟨z, hz, he⟩
      exact hw z hz (he.resolve_left (by simp)).2.1
    simp [hn]
  have he : b ∈ (parents B s rs).image Prod.fst ↔ b ∈ (parents D s rs).image Prod.fst := by
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, t⟩, hm, rfl⟩
      exact ⟨(_, t), (h.parent_iff (.inl hb)).mp hm, rfl⟩
    · rintro ⟨⟨_, t⟩, hm, rfl⟩
      exact ⟨(_, t), (h.parent_iff (.inl hb)).mpr hm, rfl⟩
  simp only [he]

/-- The two states coincide, or the same oldest cell can hide the differing key tags. -/
private inductive Related : Option State → Option State → Prop
  | same (o) : Related o o
  | live {C : Finset Cell} {B D : Table} (last : (old, 1) ∈ C) (prev : (old, 0) ∉ C)
      (agree : Agree B D) : Related (some ⟨C, B⟩) (some ⟨C, D⟩)

variable {C : Finset Cell} {a : Arrival ℕ ℕ}

private theorem Agree.push (h : Agree B D) (hc : (old, 1) ∈ C) (hp : (old, 0) ∉ C)
    (ha : old ∉ writes a.txn) :
    Related (some ((State.mk C B).push 2 a B)) (some ((State.mk C D).push 2 a D)) := by
  let C' := slide 2 C a.txn
  let L := C'.image Prod.fst
  let update := fun T => store T a.sid a.txn.extReads (writes a.txn) L
  change Related (some ⟨C', update B⟩) (some ⟨C', update D⟩)
  by_cases hw : a.txn.Writes 0
  · have hn : old ∉ L := by
      intro hm
      obtain ⟨⟨x, j⟩, hj, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hlt, ⟨k, hk, he⟩ | ⟨he, _⟩⟩ := mem_slide.mp hj
      · rw [ite_eq_left (show a.txn.Writes old.1 from hw)] at he
        exact hp ((show k = 0 by omega) ▸ hk)
      · exact ha he
    have eq : update B = update D := by
      ext ⟨i, b, t⟩
      by_cases hb : b = old
      · simp [update, store, mem_replaceRows, hb, hn]
      · exact h.store_iff (.inl hb)
    rw [eq]
    exact .same _
  have hw' : ¬ a.txn.Writes old.1 := hw
  have hwz : ∀ z ∈ writes a.txn, z.1 ≠ 0 := by
    intro z hz he
    exact hw (he ▸ Txn.writes_of_lastWrite (mem_writes.mp hz))
  have hc' : (old, 1) ∈ C' :=
    mem_slide.mpr ⟨by decide, Or.inl ⟨1, hc, ite_eq_right hw'⟩⟩
  have hl : old ∈ L := Finset.mem_image.mpr ⟨_, hc', rfl⟩
  apply Related.live hc'
  · simpa [C', mem_slide, hw', ha] using hp
  · exact ⟨h.left.store_safe hl hwz, h.right.store_safe hl hwz,
      fun _ _ _ ht => h.store_iff (ht.imp_right fun e => ⟨e, hwz⟩)⟩

private theorem Related.step {o p : Option State} (h : Related o p)
    (ha : old ∉ writes a.txn) :
    Related ((windowChecker 2).step o a) ((windowChecker 2).step p a) := by
  cases h with
  | same => exact .same _
  | @live C B D hc hp h =>
    let finish := fun T => (State.mk C T).push 2 a T
    let run := scan (C.image Prod.fst) a.sid a.txn.extReads
    suffices ∀ xs, Related ((run B xs).map finish) ((run D xs).map finish) from this _
    intro xs
    induction xs generalizing B D with
    | nil => exact h.push hc hp ha
    | cons x xs ih =>
      simp only [run, scan, h.parent_iff (b := x) (.inr rfl)]
      split
      · exact .same _
      next hn => exact ih (h.read _ (mt (h.parent_iff (.inr rfl)).mp hn))

/-! ### The two prefixes -/

/-- Two writes by session 0. -/
private def first := Forget.twoWrites 0 1

/-- The additional read by session 1. -/
private def second := first ++ [Probes.read 1 old]

/-- The state of the checker at window size two. -/
private def result (l : List (Arrival ℕ ℕ)) : Option State := (windowChecker 2).run l

private theorem initial : Related ((windowChecker 2).run first) ((windowChecker 2).run second) := by
  let p := result first
  let q := result second
  let hp : p.isSome := by decide +kernel
  let hq : q.isSome := by decide +kernel
  let σ := p.get hp
  let τ := q.get hq
  let extra : Index × Mark := (.inl 1, old, some 0)
  have he : τ = ⟨σ.cells, insert extra σ.paths⟩ := by
    change State.mk τ.cells τ.paths = _
    rw [State.mk.injEq]
    exact ⟨by decide +kernel, Finset.Subset.antisymm (by decide +kernel) (by decide +kernel)⟩
  change Related p q
  rw [show p = some σ from (Option.some_get hp).symm,
    show q = some τ from (Option.some_get hq).symm, he]
  refine Related.live (C := σ.cells) (B := σ.paths) (D := insert extra σ.paths)
    (by decide +kernel) (by decide +kernel) ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i b t ht
    rw [Finset.mem_insert, or_iff_right]
    intro he
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    simp at ht

private theorem futures : SameFutures (Admissible.stale 2) first second := by
  have hf : Admissible.stale 2 first := stale_twoWrites_zero_one 2
  have hs : Admissible.stale 2 second := stale_append_read_iff.mpr ⟨hf, by decide⟩
  apply sameFutures_of_versions hf hs
  intro k
  rw [second, versions_concat]
  rfl

private theorem run {w : List (Arrival ℕ ℕ)} (hw : Admissible.stale 2 (first ++ w)) :
    Related ((windowChecker 2).run (first ++ w)) ((windowChecker 2).run (second ++ w)) := by
  induction w using List.reverseRecOn with
  | nil => exact initial
  | append_singleton w a ih =>
    rw [← List.append_assoc] at hw
    rw [← List.append_assoc, ← List.append_assoc, run_concat, run_concat]
    refine (ih (hw.of_prefix (List.prefix_append _ _))).step ?_
    intro hm
    exact (History.differentiated_ofTrace_concat_iff.mp hw.1.1).2 (writeAt 0 old)
      (List.mem_append_left _ (by decide)) 0 0 rfl (mem_writes.mp hm)

end Hidden

/-- At window size two, the two writes of key 0 by session 0 and the same writes
with a read of the old value by session 1 admit the same continuations. They give
different states, but each admissible continuation gives the same CC verdict. -/
theorem not_exactRel_two :
    ¬ (windowChecker 2).ExactRel .cc (Admissible.stale 2) (Admissible.stale 2) := by
  intro h
  have hf : Admissible.stale 2 Hidden.first := stale_twoWrites_zero_one 2
  have hs := Hidden.futures.admissible_iff.mp hf
  obtain ⟨w, hw, hw', hn⟩ := h _ _ hf hs Hidden.futures (by decide +kernel)
  apply hn
  rw [← monitors 2 _ hw, ← monitors 2 _ hw', verdictAfter, verdictAfter]
  have he : ∀ o p, Hidden.Related o p →
      (windowChecker 2).verdict o = (windowChecker 2).verdict p := by
    intro o p hr
    cases hr <;> rfl
  rw [he _ _ (Hidden.run hw)]

end IsolationMonitoring.Optimal.CC.Window
