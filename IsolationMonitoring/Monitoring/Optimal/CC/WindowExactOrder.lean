module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowObserve

/-!
# Read constraints on fixed rows of a CC window

A request consists of a row and a live version. It adds the edges of a read
with that row as its parent. The row index stays fixed. `applyRows` performs
these requests without replacing rows. A successful list of requests gives
the least extension of the writer order that satisfies all its constraints.
The result depends only on the set of requests.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys

/-- A parent row and the version to read. -/
abbrev Request := Index × Version

/-- Test a read and add its inferred paths. Leave the row indices unchanged. -/
def link (L : Finset Version) (B : Table) (M : Finset Mark) (x : Version) : Option Table :=
  if (x, none) ∈ M then none else some (spread B (incoming B L M x) x)

/-- Apply requests in order. Each request uses the marks after the preceding requests. -/
def applyRows (L : Finset Version) (B : Table) : List Request → Option Table
  | [] => some B
  | (i,x) :: es => (link L B (lookup B i) x).bind fun D => applyRows L D es

/-- Every request reads a live version. A version row must also be live. -/
def Legal (L : Finset Version) (es : List Request) : Prop :=
  ∀ e ∈ es, keep L e.1 = true ∧ e.2 ∈ L

/-- The order identifies no two distinct versions of the same key. -/
def Strict (r : Order) : Prop :=
  ∀ {a b : Version}, a.1 = b.1 → r a b = true → r b a = true → a = b

/-- Inclusion of writer orders. -/
def Below (r q : Order) : Prop := ∀ ⦃a b⦄, r a b = true → q a b = true

/-- The order places each version of the read key in the parent frontier
before or at the version that the request reads. -/
def Meets (q : Order) (P : Finset Version) (x : Version) : Prop :=
  ∀ y ∈ P, y.1 = x.1 → q y x = true

/-- An extension of the original order that respects distinct versions of a key. -/
structure Safe (g : Graph) (r : Order) : Prop extends Extends g r where
  /-- Mutual reachability on one key implies equality of the versions. -/
  strict : Strict r

/-- The graph satisfies the invariant and contains the live versions.
The table gives exactly the marks for a safe extension of the writer order. -/
structure Valid (g : Graph) (L : Finset Version) (r : Order) (B : Table) : Prop where
  /-- The original graph satisfies the CC invariant for a history. -/
  inv : ∃ H, Inv H g
  /-- The graph contains all live versions. -/
  live : L ⊆ g.vers
  /-- The order is a safe extension. -/
  safe : Safe g r
  /-- The table records all and only the required marks. -/
  tracks : Tracks g L r B

variable {g : Graph} {L P : Finset Version} {B D : Table} {r q u : Order}
  {x a b : Version} {i : Index} {es fs : List Request} {M : Finset Mark}

/-- A live graph and its marks for a subset of its versions give a valid table. -/
theorem initial {l : List (Arrival ℕ ℕ)} (hg : Live l g) (hl : L ⊆ g.vers)
    (ht : Tracks g L g.le B) : Valid g L g.le B :=
  ⟨⟨_, hg.inv⟩, hl, ⟨extends_old hg.inv, hg.inv.rep.antisymm hg.acyclic⟩, ht⟩

/-- Two tables that track one graph, order and window are equal. -/
theorem unique (h : Tracks g L r B) (h' : Tracks g L r D) : B = D := by
  ext ⟨i,a,t⟩
  rw [h,h']

private theorem no_back (hr : Safe g r) (hc : ¬ conflict r P x = true)
    (ha : Hits r P a (some x.1)) (hx : r x a = true) : r a x = true := by
  obtain ⟨z, hz, hk, he⟩ := hits_key.mp ha
  have eq : z = x := by_contra fun hn =>
    hc (hits_conflict.mp ⟨z, hz, hr.trans hx he, .inr ⟨rfl, hk, hn⟩⟩)
  exact eq ▸ he

private theorem safe_extend (hr : Safe g r) (hc : ¬ conflict r P x = true) :
    Safe g (extend r P x) := by
  refine ⟨hr.toExtends.extend _ _, ?_⟩
  intro a b hk ha hb
  rw [extend_iff] at ha hb
  apply hr.strict hk
  · rcases ha with he | ⟨h, e⟩
    · exact he
    have hx := hb.elim (hr.trans e) And.right
    exact hr.trans (no_back hr hc h hx) e
  · rcases hb with he | ⟨h, e⟩
    · exact he
    have hx := ha.elim (hr.trans e) And.right
    exact hr.trans (no_back hr hc h hx) e

/-- A solution safely extends the initial order and satisfies each request. -/
def Solves (g : Graph) (r : Order) (es : List Request) (q : Order) : Prop :=
  Safe g q ∧ Below r q ∧ ∀ e ∈ es, Meets q (frontier g e.1) e.2

/-- The table tracks the least safe extension that satisfies the requests. -/
def Least (g : Graph) (L : Finset Version) (r : Order) (es : List Request) (D : Table) :=
  ∃ q, Valid g L q D ∧ Solves g r es q ∧ ∀ u, Solves g r es u → Below q u

private theorem extension (hu : Safe g u) (h : Below r u)
    (hm : Meets u P x) : Below (extend r P x) u := by
  intro a b he
  rcases extend_iff.mp he with he | ⟨hp, hx⟩
  · exact h he
  obtain ⟨z, hz, hk, he⟩ := hits_key.mp hp
  exact hu.trans (hu.trans (h he) (hm z hz hk)) (h hx)

private theorem ok (hu : Safe g u) (h : Below r u) (hm : Meets u P x) :
    ¬ conflict r P x = true := by
  rintro hc
  obtain ⟨z, hz, hzx, ht⟩ := hits_conflict.mpr hc
  obtain ⟨_, hk, hn⟩ := ht.resolve_left (by simp)
  exact hn (hu.strict hk (hm z hz hk) (h hzx))

private theorem meets {H : History ℕ ℕ} (hg : Inv H g) (hr : Safe g r)
    (hx : x ∈ g.vers) (hp : P ⊆ g.vers) : Meets (extend r P x) P x := by
  intro y hy hk
  exact extend_iff.mpr (.inr ⟨hits_key.mpr ⟨y, hy, hk, hr.mono (hg.refl (hp hy))⟩,
    hr.mono (hg.refl hx)⟩)

private theorem tracks_link (h : Valid g L r B) (hx : x ∈ L)
    (hm : ∀ a t, (a,t) ∈ M ↔ a ∈ L ∧ Hits r P a t)
    (hc : ¬ conflict r P x = true) :
    Valid g L (extend r P x) (spread B (incoming B L M x) x) := by
  obtain ⟨H,hg⟩ := h.inv
  refine ⟨h.inv, h.live, safe_extend h.safe hc, ?_⟩
  intro i a t
  have hi : a ∈ incoming B L M x ↔ a ∈ L ∧ Hits r P a (some x.1) ∧ ¬ r a x = true := by
    simp only [incoming, Finset.mem_filter, hm, mem_lookup, h.tracks _ _ _, frontier, keep,
      decide_eq_true hx, true_and, hits_past hg h.safe.toExtends (h.live hx)]
    by_cases ha : a ∈ L <;> simp [ha]
  rw [mem_spread, hi, h.tracks, hits_extend h.safe.toExtends hc]
  constructor
  · rintro (⟨hj,ha,he⟩ | ⟨⟨ha,hp,hn⟩, k,hk,ht⟩)
    · exact ⟨hj,ha,.inl he⟩
    obtain ⟨hj,_,hh⟩ := (h.tracks _ _ _).mp hk
    exact ⟨hj,ha,.inr ⟨⟨hp,hn⟩,k,hh,ht⟩⟩
  · rintro ⟨hj,ha,he | ⟨⟨hp,hn⟩,k,hh,ht⟩⟩
    · exact .inl ⟨hj,ha,he⟩
    exact .inr ⟨⟨ha,hp,hn⟩,k,(h.tracks _ _ _).mpr ⟨hj,hx,hh⟩,ht⟩

/-- Assume a valid table, a live target and exact marks of a parent frontier
in the graph. If the frontier gives the constraints of the request list,
a successful link gives the least solution. Any solution implies success. -/
theorem link_spec (h : Valid g L r B) (hx : x ∈ L) (hp : P ⊆ g.vers)
    (hm : ∀ a t, (a,t) ∈ M ↔ a ∈ L ∧ Hits r P a t)
    (he : ∀ q, Meets q P x ↔ ∀ e ∈ es, Meets q (frontier g e.1) e.2) :
    (∀ D, link L B M x = some D → Least g L r es D) ∧
      (∀ u, Solves g r es u → link L B M x ≠ none) := by
  have eq : (x,none) ∈ M ↔ conflict r P x = true := by
    rw [hm,hits_conflict,and_iff_right hx]
  simp only [link,eq]
  constructor
  · intro D hd
    split at hd
    · cases hd
    next hc =>
      obtain rfl := Option.some.inj hd
      obtain ⟨H,hg⟩ := h.inv
      have hv := tracks_link h hx hm hc
      exact ⟨_,hv,⟨hv.safe,fun _ _ e => extend_iff.mpr (.inl e),
        (he _).mp (meets hg h.safe (h.live hx) hp)⟩,
        fun _ hu => extension hu.1 hu.2.1 ((he _).mpr hu.2.2)⟩
  · intro u hu
    rw [ite_eq_right (ok hu.1 hu.2.1 ((he _).mpr hu.2.2))]
    simp

private theorem single (h : Valid g L r B) (hi : keep L i = true) (hx : x ∈ L) :
    (∀ D, link L B (lookup B i) x = some D → Least g L r [(i,x)] D) ∧
    (∀ u, Solves g r [(i,x)] u → link L B (lookup B i) x ≠ none) := by
  obtain ⟨H,hg⟩ := h.inv
  exact link_spec (P := frontier g i) h hx (fun _ hz => frontier_mem hg hz)
    (fun a t => by rw [mem_lookup,h.tracks,and_iff_right hi]) (by simp)

/-- On a valid table, a legal request list gives the least solution on success.
Any solution implies success. -/
theorem spec (h : Valid g L r B) (hl : Legal L es) :
    (∀ D, applyRows L B es = some D → Least g L r es D) ∧
    (∀ u, Solves g r es u → applyRows L B es ≠ none) := by
  induction es generalizing r B with
  | nil =>
    refine ⟨fun D he => ?_, fun _ _ => by simp [applyRows]⟩
    obtain rfl := Option.some.inj he
    exact ⟨_,h,⟨h.safe, fun _ _ e => e, by simp⟩, fun _ hu => hu.2.1⟩
  | cons e es ih =>
    obtain ⟨i,x⟩ := e
    obtain ⟨hi,hx⟩ := hl _ List.mem_cons_self
    have one := single h hi hx
    have tail : Legal L es := fun _ he => hl _ (List.mem_cons_of_mem _ he)
    simp only [applyRows]
    cases he : link L B (lookup B i) x with
    | none =>
      refine ⟨fun _ h => (by cases h), ?_⟩
      intro u hu
      exact (one.2 u ⟨hu.1,hu.2.1,by simpa using hu.2.2 _ List.mem_cons_self⟩ he).elim
    | some T =>
      obtain ⟨q,hq,hsol,hm⟩ := one.1 _ he
      have rest := ih hq tail
      have split {u} (hu : Solves g r ((i,x)::es) u) : Solves g q es u :=
        ⟨hu.1,hm _ ⟨hu.1,hu.2.1,by simpa using hu.2.2 _ List.mem_cons_self⟩,
          fun _ e => hu.2.2 _ (List.mem_cons_of_mem _ e)⟩
      refine ⟨fun D hd => ?_,fun u hu => rest.2 u (split hu)⟩
      obtain ⟨v,hv,hs,ht⟩ := rest.1 _ hd
      refine ⟨_,hv,⟨hs.1,fun _ _ h => hs.2.1 (hsol.2.1 h), ?_⟩,
        fun _ hu => ht _ (split hu)⟩
      intro e m y hy hk
      rcases List.mem_cons.mp m with rfl | m
      · exact hs.2.1 (hsol.2.2 _ List.mem_cons_self y hy hk)
      exact hs.2.2 _ m y hy hk

/-- On a valid table and a legal list, any result with the two solution
properties equals the result of `applyRows`. -/
theorem eq_of_spec (h : Valid g L r B) (hl : Legal L es) {o : Option Table}
    (hs : ∀ D, o = some D → Least g L r es D)
    (hf : ∀ u, Solves g r es u → o ≠ none) : o = applyRows L B es := by
  obtain ⟨a,b⟩ := spec h hl
  cases ho : o <;> cases ht : applyRows L B es
  · rfl
  · obtain ⟨_,_,hu,_⟩ := a _ ht
    exact (hf _ hu ho).elim
  · obtain ⟨_,_,hu,_⟩ := hs _ ho
    exact (b _ hu ht).elim
  · obtain ⟨p,hp,hu,hm⟩ := hs _ ho
    obtain ⟨q,hq,hv,hn⟩ := a _ ht
    have he : p = q := Order.ext fun _ _ => Bool.eq_iff_iff.mpr
      ⟨fun e => hm _ hv e, fun e => hn _ hu e⟩
    subst p
    exact congrArg some (unique hp.tracks hq.tracks)

/-- On a valid table, order and repetition of legal requests do not affect the result. -/
theorem congr (h : Valid g L r B) (hl : Legal L es) (hk : Legal L fs)
    (he : ∀ e, e ∈ es ↔ e ∈ fs) : applyRows L B es = applyRows L B fs := by
  obtain ⟨hs,hf⟩ := spec h hl
  have eq (q) : Solves g r es q ↔ Solves g r fs q := by simp only [Solves, he]
  apply eq_of_spec h hk
  · intro D hd
    obtain ⟨u,hu,hm,hn⟩ := hs D hd
    exact ⟨_,hu,(eq _).mp hm,fun v hv => hn _ ((eq v).mpr hv)⟩
  exact fun u hu => hf u ((eq u).mpr hu)

end IsolationMonitoring.Optimal.CC.Window.Query
