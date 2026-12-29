module

public import IsolationMonitoring.Monitoring.Optimal.CC.ManyChecker
public import IsolationMonitoring.Foundations.Rel
public import IsolationMonitoring.Model.Abstraction

/-!
# The inferred edges of CC

`Rep` relates the order of versions to paths between their writers, including paths of length
zero. `Front` describes the downward closure of a set of versions for each key. Let the current
relation be acyclic and each read have a writer. Let the current writer order extend the one
used for the frontier. Then `infer_spec` shows that `infer` detects a cycle or gives the new
writer order after all inferred edges.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

open History Relation

/-- The lookup `H.writer?` selects transaction `u` for version `x`. -/
abbrev Writer (H : History ℕ ℕ) (x : Version) (u : TxnId) : Prop :=
  H.writer? x.1 x.2 = some u

/-- The versions for which `H.writer?` selects a transaction in `B`. -/
def From (H : History ℕ ℕ) (B : TxnId → Prop) (x : Version) : Prop :=
  ∃ u, Writer H x u ∧ B u

/-- The order represents the paths between writers in `R`, including paths of length zero. -/
def Rep (H : History ℕ ℕ) (R : TxnId → TxnId → Prop) (r : Order) : Prop :=
  ∀ x y, r x y = true ↔ ∃ u v, Writer H x u ∧ Writer H y v ∧ ReflTransGen R u v

/-- The frontier of `A` in the order `r`, in the form of a downward closure for each key. -/
def Front (r : Order) (A : Version → Prop) (P : Finset Version) : Prop :=
  ∀ x, x ∈ P ↔ ∃ y, A y ∧ y.1 = x.1 ∧ r x y = true

/-- The inferred edges for a read of `x` with the versions `A` in the causal past. -/
def Link (H : History ℕ ℕ) (A : Version → Prop) (x : Version) (u v : TxnId) : Prop :=
  Writer H x v ∧ ∃ y, A y ∧ y.1 = x.1 ∧ y ≠ x ∧ Writer H y u

/-- The inferred edges for all reads in `rs`. -/
def Links (H : History ℕ ℕ) (A : Version → Prop) (rs : List Version) (u v : TxnId) : Prop :=
  ∃ x ∈ rs, Link H A x u v

variable {H : History ℕ ℕ} {R E : TxnId → TxnId → Prop} {r r₀ : Order}
  {A : Version → Prop} {P : Finset Version} {x y z : Version} {u v w : TxnId}

theorem writer_unique (h : Writer H x u) (h' : Writer H x v) : u = v :=
  Option.some.inj (h.symm.trans h')

theorem version_unique (h : Writer H x u) (h' : Writer H y u) (hk : x.1 = y.1) : x = y := by
  have hx := lastWrite_of_writer? h
  rw [hk] at hx
  exact Prod.ext hk (Option.some.inj (hx.symm.trans (lastWrite_of_writer? h')))

theorem Rep.path (hr : Rep H R r) (hx : Writer H x u) (hy : Writer H y v) :
    r x y = true ↔ ReflTransGen R u v := by
  refine ⟨fun h => ?_, fun h => (hr x y).mpr ⟨u, v, hx, hy, h⟩⟩
  obtain ⟨a, b, ha, hb, hab⟩ := (hr x y).mp h
  rwa [writer_unique hx ha, writer_unique hy hb]

theorem Rep.refl (hr : Rep H R r) (hx : Writer H x u) : r x x = true :=
  (hr.path hx hx).mpr .refl

theorem Rep.trans (hr : Rep H R r) (h : r x y = true) (h' : r y z = true) : r x z = true := by
  obtain ⟨a, b, ha, hb, hab⟩ := (hr x y).mp h
  obtain ⟨c, d, hc, hd, hcd⟩ := (hr y z).mp h'
  obtain rfl := writer_unique hb hc
  exact (hr.path ha hd).mpr (hab.trans hcd)

theorem Rep.antisymm (hr : Rep H R r) (ha : Acyclic R) (hk : x.1 = y.1)
    (h : r x y = true) (h' : r y x = true) : x = y := by
  obtain ⟨a, b, hx, hy, hab⟩ := (hr x y).mp h
  obtain rfl := Acyclic.antisymm ha hab ((hr.path hy hx).mp h')
  exact version_unique hx hy hk

theorem Front.mem (hp : Front r A P) (hr : Rep H R r) (hx : Writer H x u) (h : A x) :
    x ∈ P :=
  (hp x).mpr ⟨x, h, rfl, hr.refl hx⟩

/-- Let all edges of `E` end at `w`. A nonempty path in `R ⊔ E` gives a nonempty path in `R`
or two paths in `R` joined by one edge of `E`. Either of those two paths can have length zero. -/
theorem path_into (he : ∀ a b, E a b → b = w) (h : TransGen (R ⊔ E) u v) :
    TransGen R u v ∨ ∃ t, ReflTransGen R u t ∧ E t w ∧ ReflTransGen R w v := by
  induction h with
  | single h =>
    rcases h with h | h
    · exact Or.inl (.single h)
    · obtain rfl := he _ _ h
      exact Or.inr ⟨_, .refl, h, .refl⟩
  | tail _ h ih =>
    rcases h with h | h
    · rcases ih with h' | ⟨t, hut, ht, h'⟩
      · exact Or.inl (h'.tail h)
      · exact Or.inr ⟨t, hut, ht, h'.tail h⟩
    · obtain rfl := he _ _ h
      rcases ih with h' | ⟨t, hut, ht, _⟩
      · exact Or.inr ⟨_, h'.to_reflTransGen, h, .refl⟩
      · exact Or.inr ⟨t, hut, ht, .refl⟩

theorem link_target (hx : Writer H x w) (u v : TxnId) (h : Link H A x u v) : v = w :=
  writer_unique h.1 hx

variable {R₀ : TxnId → TxnId → Prop}

/-- Let `r₀` and `r` represent writer paths in `R₀` and acyclic `R`. Assume that `r` extends
`r₀` and `P` is the frontier of `A` in `r₀`. For a read with a known writer, `conflict` detects
exactly the cycles that adding the inferred edges creates. -/
theorem conflict_iff (hr₀ : Rep H R₀ r₀) (hr : Rep H R r) (ha : Acyclic R)
    (hm : ∀ i j, r₀ i j = true → r i j = true) (hp : Front r₀ A P)
    (hx : Writer H x w) :
    conflict r P x = true ↔ ¬ Acyclic (R ⊔ Link H A x) := by
  rw [conflict, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hk, hn, hxy⟩ hac
    obtain ⟨z, hz, hk', hyz⟩ := (hp y).mp hy
    have hyz' := hm _ _ hyz
    have hne : z ≠ x := by
      rintro rfl
      exact hn (hr.antisymm ha hk hyz' hxy)
    obtain ⟨u, v, _, hv, _⟩ := (hr y z).mp hyz'
    have hwv := (hr.path hx hv).mp (hr.trans hxy hyz')
    exact hac.irrefl w (.tail' (ReflTransGen.mono le_sup_left _ _ hwv)
      (Or.inr ⟨hx, z, hz, hk'.trans hk, hne, hv⟩))
  · intro h
    by_contra hn
    apply h
    refine acyclic_iff.mpr fun a hcycle => ?_
    rcases path_into (link_target hx) hcycle with h' | ⟨t, hat, ⟨_, y, hy, hk, hne, ht⟩, hwa⟩
    · exact ha.irrefl _ h'
    · exact hn ⟨y, hp.mem hr₀ ht hy, hk, hne, (hr.path hx ht).mpr (hwa.trans hat)⟩

/-- Let `r₀` and `r` represent writer paths in `R₀` and `R`. Assume that `r` extends `r₀` and
`P` is the frontier of `A` in `r₀`. For a read with a known writer, `extend` represents writer
paths after the addition of the inferred edges. -/
theorem extend_rep (hr₀ : Rep H R₀ r₀) (hr : Rep H R r)
    (hm : ∀ i j, r₀ i j = true → r i j = true) (hp : Front r₀ A P)
    (hx : Writer H x w) : Rep H (R ⊔ Link H A x) (extend r P x) := by
  intro a b
  simp only [extend_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨⟨y, hy, hk, hay⟩, hxb⟩)
    · obtain ⟨u, v, hu, hv, huv⟩ := (hr a b).mp h
      exact ⟨u, v, hu, hv, ReflTransGen.mono le_sup_left _ _ huv⟩
    · obtain ⟨z, hz, hk', hyz⟩ := (hp y).mp hy
      obtain ⟨u, t, hu, ht, hut⟩ := (hr a z).mp (hr.trans hay (hm _ _ hyz))
      obtain ⟨_, v, _, hv, _⟩ := (hr x b).mp hxb
      refine ⟨u, v, hu, hv, (ReflTransGen.mono le_sup_left _ _ hut).trans
        (ReflTransGen.trans (b := w) ?_ (ReflTransGen.mono le_sup_left _ _
          ((hr.path hx hv).mp hxb)))⟩
      by_cases e : z = x
      · subst z
        rw [writer_unique ht hx]
      · exact .single (Or.inr ⟨hx, z, hz, hk'.trans hk, e, ht⟩)
  · rintro ⟨u, v, hu, hv, huv⟩
    rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | h
    · exact Or.inl ((hr.path hu hv).mpr .refl)
    rcases path_into (link_target hx) h with h' | ⟨t, hat, ⟨_, y, hy, hk, _, ht⟩, hwb⟩
    · exact Or.inl ((hr.path hu hv).mpr h'.to_reflTransGen)
    · exact Or.inr ⟨⟨y, hp.mem hr₀ ht hy, hk, (hr.path hu ht).mpr hat⟩, (hr.path hx hv).mpr hwb⟩

/-- Let `r₀` and `r` represent writer paths in `R₀` and acyclic `R`. Assume that `r` extends
`r₀` and `P` is the frontier of `A` in `r₀`. Let each read have a writer. Failure means a cycle
in the relation with all inferred edges. Success gives its writer order and proves acyclicity. -/
theorem infer_spec (hr₀ : Rep H R₀ r₀) (hp : Front r₀ A P) (rs : List Version)
    (hread : ∀ x ∈ rs, ∃ w, Writer H x w) (hr : Rep H R r) (ha : Acyclic R)
    (hm : ∀ i j, r₀ i j = true → r i j = true) :
    (infer P r rs = none → ¬ Acyclic (R ⊔ Links H A rs)) ∧
      ∀ q, infer P r rs = some q → Acyclic (R ⊔ Links H A rs) ∧ Rep H (R ⊔ Links H A rs) q := by
  induction rs generalizing R r with
  | nil =>
    have e : R ⊔ Links H A [] = R := by
      funext i j
      simp [Links]
    rw [e, infer]
    refine ⟨fun h => (Option.some_ne_none _ h).elim, fun q h => ?_⟩
    obtain rfl := Option.some.inj h
    exact ⟨ha, hr⟩
  | cons x xs ih =>
    have e : R ⊔ Links H A (x :: xs) = (R ⊔ Link H A x) ⊔ Links H A xs := by
      funext i j
      simp only [rel_sup_apply, Links, List.mem_cons, or_and_right, exists_or, exists_eq_left,
        or_assoc]
    obtain ⟨w, hx⟩ := hread x List.mem_cons_self
    rw [e, infer]
    split
    next h =>
      exact ⟨fun _ hc => (conflict_iff hr₀ hr ha hm hp hx).mp h
        (Acyclic.mono le_sup_left hc), fun _ he => by cases he⟩
    next h =>
      have hac := not_not.mp (mt (conflict_iff hr₀ hr ha hm hp hx).mpr h)
      exact ih (fun y hy => hread y (List.mem_cons_of_mem x hy))
        (extend_rep hr₀ hr hm hp hx) hac
        (fun i j hij => by simp [extend_apply, hm i j hij])

end IsolationMonitoring.Optimal.CC.ManyKeys
