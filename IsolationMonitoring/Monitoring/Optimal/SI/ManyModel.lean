module

public import IsolationMonitoring.Monitoring.Optimal.SI.GraphForm
public import IsolationMonitoring.Monitoring.Optimal.SI.Many
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyPaths

/-!
# Versions and paths of the SI checker

For histories with resolved reads, `noFork_iff` and `graph_iff` describe forks
and SI graph edges in terms of versions. On `resolvedUpdate`, the absence of
forks and cycles in the SI graph characterizes SI. `Model` specifies each
entry of the state.
`Model.rows`, `Model.columns` and `Model.cycle` express the finite searches as path tests.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History Relation

/-- The transaction reads the version and writes its key. -/
def Child (H : History ℕ ℕ) (x : Version) (u : TxnId) : Prop :=
  x ∈ (H.txn u).extReads ∧ (H.txn u).Writes x.1

/-- The transaction has a direct edge of session or write-read order to a reader. -/
def BeforeRead (H : History ℕ ℕ) (x : Version) (u : TxnId) : Prop :=
  ∃ v, H.toAbs.rel u v ∧ x ∈ (H.txn v).extReads

/-- The endpoints in a column. Groups for versions with a child are empty. -/
def Source (H : History ℕ ℕ) : Port → TxnId → Prop
  | .session s, u => u ∈ H ∧ u.sid = s
  | .writer x, u => H.writer? x.1 x.2 = some u
  | .group x, u => (¬ ∃ v, Child H x v) ∧ (H.writer? x.1 x.2 = some u ∨ BeforeRead H x u)

/-- The union of the columns of the given ports. -/
def Sources (H : History ℕ ℕ) (qs : Finset Port) (u : TxnId) : Prop :=
  ∃ q ∈ qs, Source H q u

/-- The children of versions in the given set. -/
def Children (H : History ℕ ℕ) (xs : Finset Version) (v : TxnId) : Prop :=
  ∃ x ∈ xs, Child H x v

/-- The state gives the versions and the paths of the history. -/
structure Model (H : History ℕ ℕ) (c : Core) : Prop where
  known : ∀ x, x ∈ c.known ↔ (H.writer? x.1 x.2).isSome
  paths : ∀ x q, (x, q) ∈ c.paths ↔ Link H.toAbs.siGraph (Child H x) (Source H q)

variable {H : History ℕ ℕ} {x : Version} {u v : TxnId} {q : Port} {c : Core}

theorem mem_lastWrites {t : Txn ℕ ℕ} :
    x ∈ lastWrites t ↔ t.lastWrite x.1 = some x.2 := by
  constructor
  · intro hx
    obtain ⟨k, -, h⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hw
  · intro hw
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨x.1, List.mem_dedup.mpr (Txn.writes_of_lastWrite hw), by simp [hw]⟩)

theorem Child.mem (h : Child H x u) : u ∈ H := mem_of_toAbs_writes h.2

theorem Source.mem (h : Source H q u) : u ∈ H := by
  cases q with
  | session => exact h.1
  | writer => exact mem_of_writer? h
  | group =>
    rcases h.2 with hw | ⟨v, hv, -⟩
    · exact mem_of_writer? hw
    · exact (mem_of_rel hv).1

theorem Child.abs (h : Child H x v) (hw : H.writer? x.1 x.2 = some u) :
    H.toAbs.Child x.1 u v := ⟨mem_toAbs_reads.mpr ⟨x.2, h.1, hw⟩, h.2⟩

theorem child_of_abs {k : ℕ} (hc : H.toAbs.Child k u v) :
    ∃ w, H.writer? k w = some u ∧ Child H (k, w) v := by
  obtain ⟨w, hr, hw⟩ := mem_toAbs_reads.mp hc.1
  exact ⟨w, hw, hr, hc.2⟩

/-- With resolved reads, a fork is a pair of different children of one version. -/
theorem noFork_iff (h : H.ReadsResolved) :
    H.toAbs.NoFork ↔ ∀ x u v, Child H x u → Child H x v → u = v := by
  constructor
  · intro hf x u v hu hv
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h u (mem_ids.mpr hu.mem) x hu.1)
    exact hf x.1 w u v (hu.abs hw) (hv.abs hw)
  · intro hf k w u v hu hv
    obtain ⟨a, ha, h₁⟩ := child_of_abs hu
    obtain ⟨b, hb, h₂⟩ := child_of_abs hv
    obtain rfl : a = b :=
      Option.some.inj ((lastWrite_of_writer? ha).symm.trans (lastWrite_of_writer? hb))
    exact hf (k, a) u v h₁ h₂

/-- A direct predecessor of a reader precedes each child. If the reader is the child,
the direct edge already gives this fact. -/
theorem graph_iff (h : H.ReadsResolved) :
    H.toAbs.siGraph u v ↔ H.toAbs.rel u v ∨ ∃ x, BeforeRead H x u ∧ Child H x v := by
  constructor
  · rintro (he | ⟨r, he, k, w, hr, hc, -⟩)
    · exact .inl he
    obtain ⟨a, ha, h₁⟩ := mem_toAbs_reads.mp hr
    obtain ⟨b, hb, h₂⟩ := child_of_abs hc
    obtain rfl : a = b :=
      Option.some.inj ((lastWrite_of_writer? h₁).symm.trans (lastWrite_of_writer? hb))
    exact .inr ⟨(k, a), ⟨r, he, ha⟩, h₂⟩
  · rintro (he | ⟨x, ⟨r, he, hr⟩, hc⟩)
    · exact .inl he
    by_cases hv : v = r
    · exact .inl (hv.symm ▸ he)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h v (mem_ids.mpr hc.mem) x hc.1)
    exact .inr ⟨r, he, x.1, w, mem_toAbs_reads.mpr ⟨x.2, hr, hw⟩, hc.abs hw, hv⟩

namespace Model

variable (m : Model H c)
include m

/-- A row is nonempty exactly when its version has a child. -/
theorem closed : x ∈ c.closed ↔ ∃ u, Child H x u := by
  constructor
  · intro hx
    obtain ⟨⟨t, q⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, _, hu, _⟩ := (m.paths t q).mp hp
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact Finset.mem_image.mpr ⟨(x, .session u.sid),
      (m.paths x _).mpr ⟨u, u, hu, ⟨hu.mem, rfl⟩, .refl⟩, rfl⟩

/-- A row belongs to `rows qs` exactly when a child of its version reaches
a transaction in one of the ports in `qs`. -/
theorem rows (qs : Finset Port) :
    x ∈ c.rows qs ↔ Link H.toAbs.siGraph (Child H x) (Sources H qs) := by
  constructor
  · intro hx
    obtain ⟨⟨t, q⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h, hq⟩ := Finset.mem_filter.mp hp
    obtain ⟨u, v, hu, hv, e⟩ := (m.paths t q).mp h
    exact ⟨u, v, hu, ⟨q, hq, hv⟩, e⟩
  · rintro ⟨u, v, hu, ⟨q, hq, hv⟩, e⟩
    exact Finset.mem_image.mpr ⟨(x, q),
      Finset.mem_filter.mpr ⟨(m.paths x q).mpr ⟨u, v, hu, hv, e⟩, hq⟩, rfl⟩

/-- A port belongs to `columns xs` exactly when a child of a version in
`xs` reaches a transaction in that port. -/
theorem columns (xs : Finset Version) :
    q ∈ c.columns xs ↔ Link H.toAbs.siGraph (Children H xs) (Source H q) := by
  constructor
  · intro hq
    obtain ⟨⟨x, p⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨h, hx⟩ := Finset.mem_filter.mp hp
    obtain ⟨u, v, hu, hv, e⟩ := (m.paths x p).mp h
    exact ⟨u, v, ⟨x, hx, hu⟩, hv, e⟩
  · rintro ⟨u, v, ⟨x, hx, hu⟩, hv, e⟩
    exact Finset.mem_image.mpr ⟨(x, q),
      Finset.mem_filter.mpr ⟨(m.paths x q).mpr ⟨u, v, hu, hv, e⟩, hx⟩, rfl⟩

/-- The cycle test succeeds exactly when a child of a version in `e.reads`
reaches a transaction in a parent port. -/
theorem cycle (e : Event) :
    c.cycle e = true ↔ Link H.toAbs.siGraph (Children H e.reads) (Sources H e.parents) := by
  rw [Core.cycle, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨u, v, hu, hv, f⟩ := (m.rows _).mp hr
    exact ⟨u, v, ⟨x, hx, hu⟩, hv, f⟩
  · rintro ⟨u, v, ⟨x, hx, hu⟩, hv, f⟩
    exact ⟨x, hx, (m.rows _).mpr ⟨u, v, hu, hv, f⟩⟩

end Model

end IsolationMonitoring.Optimal.SI.Many
