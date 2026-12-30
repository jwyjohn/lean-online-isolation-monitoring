module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSpans
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllWeights

/-!
# Record the order by ranks and edge lengths

Give each version on key zero a distinct rank below the value limit.
An edge records the first rank and the quotient and remainder of its
length. If `S ≤ k*k` and `k` is positive, the sum of the quotients is
at most `V*k`. Paths in the recorded edges give the full order.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open History ManyKeys Relation

variable {g : Graph} {d V S k : ℕ} {l : List (Arrival ℕ ℕ)}

private theorem numbering {H : History ℕ ℕ} (hg : Inv H g) (ha : Acyclic (satRel H))
    (V : ℕ) : ∃ n : Fin V → Fin V, Function.Injective n ∧
      ∀ i j, g.le (0,i.val) (0,j.val) = true → (n i).val ≤ (n j).val := by
  classical
  let r (i j : Fin V) := g.le (0,i.val) (0,j.val) = true ∧ i ≠ j
  have : IsStrictOrder (Fin V) r := by
    refine { irrefl := fun _ h => h.2 rfl
             trans := fun i j t h e => ⟨hg.rep.trans h.1 e.1,?_⟩ }
    rintro rfl
    have eq : (0,i.val) = (0,j.val) := hg.rep.antisymm ha rfl h.1 e.1
    exact h.2 (Fin.ext (Prod.mk.inj eq).2)
  obtain ⟨s,hs,sub⟩ := Acyclic.exists_strictTotalOrder
    (acyclic_of_le_strictOrder (r := r) (s := r) le_rfl)
  let prev (i : Fin V) := Finset.univ.filter fun j => s j i
  have lt (i) : (prev i).card < V := by
    have h : prev i ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,fun h => Std.Irrefl.irrefl (r := s) i ?_⟩
      exact (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
    simpa using Finset.card_lt_card h
  let n (i) : Fin V := ⟨_,lt i⟩
  have strict (i j) (h : s i j) : (n i).val < (n j).val := by
    change (prev i).card < (prev j).card
    apply Finset.card_lt_card
    refine ⟨fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      IsTrans.trans _ _ _ (Finset.mem_filter.mp ht).2 h⟩,?_⟩
    intro he
    exact Std.Irrefl.irrefl (r := s) i (Finset.mem_filter.mp
      (he (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))).2
  refine ⟨n,?_,fun i j h => ?_⟩
  · intro i j e
    exact Std.Trichotomous.trichotomous (r := s) i j
      (fun h => (strict i j h).ne (congrArg Fin.val e))
      (fun h => (strict j i h).ne (congrArg Fin.val e.symm))
  · by_cases e : i = j
    · exact (congrArg (fun i => (n i).val) e).le
    exact (strict _ _ (sub _ _ ⟨h,e⟩)).le

/-- An optional rank for each value and a set of edge positions with
sum of quotients at most `V*k`. -/
abbrev LengthTable (V k : ℕ) :=
  (Fin V → Option (Fin V)) × ↥(positionsOfLength V k)

/-- The entry for the value of version `x` on key zero gives rank `a`. -/
def Assigned (c : Fin V → Option (Fin V)) (x : Version) (a : ℕ) :=
  ∃ i j : Fin V, x = (0,i.val) ∧ c i = some j ∧ j.val = a

/-- The table contains the first rank and length of an edge from `x` to `y`. -/
def Edge (c : LengthTable V k) (x y : Version) :=
  ∃ p ∈ c.2.val, Assigned c.1 x p.1.1.val ∧
    Assigned c.1 y (p.1.1.val + (p.1.2.val + k*p.2.val))

/-- A path in the table starts at a version with an assigned rank and
uses zero or more edges given by their initial ranks and lengths. -/
def LengthPath (c : LengthTable V k) (x y : Version) :=
  (∃ a, Assigned c.1 x a) ∧ ReflTransGen (Edge c) x y

private theorem compress (hk : 0 < k) (hs : S ≤ k*k)
    {f : Version → ℕ} {E : Finset (Version × Version)}
    (h : ∀ e ∈ E, f e.1 ≤ f e.2 ∧ f e.2 < V)
    (cost : ∑ e ∈ E, (f e.2 - f e.1) ≤ S*V) :
    ∃ T ∈ positionsOfLength V k, ∀ a b : ℕ,
      (∃ p ∈ T, p.1.1.val = a ∧ p.1.1.val + (p.1.2.val + k*p.2.val) = b) ↔
      ∃ e ∈ E, f e.1 = a ∧ f e.2 = b := by
  let len (e : Version × Version) := f e.2 - f e.1
  let pos (e : E) : (Fin V × Fin k) × Fin V :=
    ((⟨_,(h _ e.property).1.trans_lt (h _ e.property).2⟩,
      ⟨len e.val % k,Nat.mod_lt _ hk⟩),
      ⟨len e.val / k,(Nat.div_le_self _ _).trans_lt
        ((Nat.sub_le _ _).trans_lt (h _ e.property).2)⟩)
  let T := E.attach.image pos
  have lim : ∑ p ∈ T, p.2.val ≤ V*k := by
    apply le_trans (Finset.sum_image_le_of_nonneg
      (s := E.attach) (g := pos) (f := fun p => p.2.val) (fun _ _ => Nat.zero_le _))
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ e ∈ E.attach, len e.val :=
        Finset.sum_le_sum fun e _ => Nat.mul_div_le _ _
      _ = ∑ e ∈ E, len e := Finset.sum_attach E len
      _ ≤ S*V := cost
      _ ≤ k*(V*k) := by
        rw [Nat.mul_comm V,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hs
  refine ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),lim⟩,?_⟩
  have last (e : E) :
      (pos e).1.1.val + ((pos e).1.2.val + k*(pos e).2.val) = f e.val.2 := by
    change f e.val.1 + (len e.val % k + k*(len e.val / k)) = _
    rw [Nat.mod_add_div,Nat.add_sub_of_le (h _ e.property).1]
  intro a b
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨e.val,e.property,rfl,(last e).symm⟩
  · rintro ⟨e,he,rfl,rfl⟩
    let t : E := ⟨e,he⟩
    exact ⟨pos t,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),rfl,last t⟩

/-- Suppose the full checker succeeds on an input in `Admissible.stale d`
with `NamesBelow S 1 V`. For `0 < k` and `S ≤ k*k`, one length table describes
the order on all version pairs. -/
theorem length_table (hw : Admissible.stale d l) (hn : NamesBelow S 1 V l)
    (he : checker.run l = some g) (hk : 0 < k) (hs : S ≤ k*k) :
    ∃ c : LengthTable V k, ∀ x y, g.le x y = true ↔ LengthPath c x y := by
  have hg := inv_run hw.1.noLateWriter he
  have ha := (sat_iff_acyclic (le_refl _)).mp ((run_spec hw.1).2 _ he).1
  obtain ⟨n,inj,le⟩ := numbering hg ha V
  let code (i : Fin V) := if (0,i.val) ∈ g.vers then some (n i) else none
  let f (x : Version) := if h : x.2 < V then (n ⟨x.2,h⟩).val else 0
  have val (i : Fin V) : f (0,i.val) = (n i).val := by simp [f]
  have name (x) (hx : x ∈ g.vers) : ∃ i : Fin V, x = (0,i.val) := by
    obtain ⟨a,hm,ht⟩ := (vers_run he _).mp hx
    have h := hn.of_lastWrite hm ht
    exact ⟨⟨x.2,h.2⟩,Prod.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h.1)) rfl⟩
  have bound (x) (hx : x ∈ g.vers) : f x < V := by
    obtain ⟨i,rfl⟩ := name x hx
    rw [val]; exact (n i).isLt
  have mono (x y) (h : g.le x y = true) : f x ≤ f y := by
    obtain ⟨i,rfl⟩ := name x (hg.le_mem h).1
    obtain ⟨j,rfl⟩ := name y (hg.le_mem h).2
    rw [val,val]; exact le _ _ h
  have assigned (x) (hx : x ∈ g.vers) : Assigned code x (f x) := by
    obtain ⟨i,rfl⟩ := name x hx
    exact ⟨i,n i,rfl,by simp [code,hx],(val i).symm⟩
  have unique (x y) (hy : y ∈ g.vers) (h : Assigned code x (f y)) : x = y := by
    obtain ⟨i,rfl⟩ := name y hy
    obtain ⟨j,t,rfl,ht,hv⟩ := h
    unfold code at ht
    split at ht
    · obtain rfl := Option.some.inj ht
      rw [inj (Fin.ext (hv.trans (val i)))]
    contradiction
  obtain ⟨E,sub,paths,cost⟩ := spans hw hn he mono (fun x h => (bound x h).le)
  obtain ⟨T,ht,spec⟩ := compress hk hs (f := f) (E := E)
    (fun e h => ⟨mono _ _ (sub _ h),bound _ (hg.le_mem (sub _ h)).2⟩) cost
  let c : LengthTable V k := (code,⟨T,ht⟩)
  have toEdge (x y) (h : (x,y) ∈ E) : Edge c x y := by
    obtain ⟨p,hp,ha,hb⟩ := (spec (f x) (f y)).mpr ⟨(x,y),h,rfl,rfl⟩
    have hm := hg.le_mem (sub _ h)
    exact ⟨p,hp,ha.symm ▸ assigned x hm.1,hb.symm ▸ assigned y hm.2⟩
  have fromEdge (x y) (h : Edge c x y) : g.le x y = true := by
    obtain ⟨p,hp,hx,hy⟩ := h
    obtain ⟨e,h,ea,eb⟩ := (spec _ _).mp ⟨p,hp,rfl,rfl⟩
    have hm := hg.le_mem (sub e h)
    rw [unique x _ hm.1 (ea.symm ▸ hx),unique y _ hm.2 (eb.symm ▸ hy)]
    exact sub e h
  refine ⟨c,fun x y => ⟨fun h => ⟨⟨_,assigned _ (hg.le_mem h).1⟩,
    ReflTransGen.mono toEdge _ _ (paths x y h)⟩,?_⟩⟩
  rintro ⟨⟨a,i,j,rfl,hc,_⟩,path⟩
  have hv : (0,i.val) ∈ g.vers := by
    change code i = some j at hc
    by_contra hn
    simp [code,hn] at hc
  induction path with
  | refl => exact hg.refl hv
  | tail _ h ih => exact hg.rep.trans ih (fromEdge _ _ h)

end IsolationMonitoring.Optimal.CC.Window.All
