module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowBits
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.WellFounded

/-!
# Paths between writers in a bounded number of sessions

In the construction of `place`, order transactions by session and index.
For transaction `t`, let `r` count the pairs that `W` assigns to earlier transactions.
Put all pairs for `t` at position `r % L` of chain `t.sid + r / L`.
Some positions can stay empty.

`exists_ordered` gives one layout for all relations that persist when the source
moves back or the target moves forward in session order. In `exists_layout` these
relations are paths for graphs that include session order.
For each pair of chains, the sources that reach a target form a prefix.
The prefix length increases weakly along the target chain. Add the target position
to the length and store the range of the resulting strictly increasing function.
`Path` reads the path relation from these sets and the layout.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History ManyKeys Relation

variable {K V S L : ℕ} {l : List (Arrival ℕ ℕ)}

/-- Each key and value below the limits can have a chain number and a position. -/
abbrev Layout (K V S L : ℕ) := (Fin K × Fin V) → Option (Fin (2*S) × Fin L)

/-- One set of positions below `2*L` for each ordered pair of chains. -/
abbrev Strips (S L : ℕ) := Fin (2*S) × Fin (2*S) → Set (Fin (2*L))

/-- The bounded indices of a version give position `i` on chain `p`. -/
def Located (a : Layout K V S L) (x : Version) (p : Fin (2*S)) (i : Fin L) : Prop :=
  ∃ z, (z.1.val, z.2.val) = x ∧ a z = some (p,i)

/-- The layout gives positions for both versions. The range for their chains gives
a cut at the target position that includes the source position. -/
def Path (a : Layout K V S L) (b : Strips S L) (x y : Version) : Prop :=
  ∃ p i q j, Located a x p i ∧ Located a y q j ∧
    ∃ f : Fin L → Fin (2*L), StrictMono f ∧ Set.range f = b (p,q) ∧
      j.val + i.val < (f j).val

/-- An entry of `W` names transaction `t` at position `i` of chain `p` in the layout. -/
def At (W : Version → TxnId → Prop) (a : Layout K V S L)
    (p : Fin (2*S)) (i : Fin L) (t : TxnId) : Prop :=
  ∃ x, Located a x p i ∧ W x t

private def Before (t u : TxnId) : Prop :=
  t.sid < u.sid ∨ (t.sid = u.sid ∧ t.idx < u.idx)

/-- The layout places exactly the entries of `W` in session order within each chain. -/
structure Placed (l : List (Arrival ℕ ℕ)) (W : Version → TxnId → Prop)
    (a : Layout K V S L) : Prop where
  /-- A position exists exactly for a pair in the domain of `W`. -/
  used : ∀ x, (∃ p i, Located a x p i) ↔ ∃ t, W x t
  /-- Transactions in order on the same chain are equal or in session order. -/
  ordered : ∀ {p i j t u}, At W a p i t → At W a p j u → i ≤ j →
    t = u ∨ (ofTrace l).so t u

variable {W : Version → TxnId → Prop}

/-- Suppose `W` assigns at most one transaction of the history to each pair.
Let the sessions and pairs meet the limits `S,K,V`. If `L > 0` and `K*V ≤ S*L`,
a layout places these transactions on `2*S` chains of length `L`. -/
theorem place (hW : ∀ {x t}, W x t →
    t ∈ ofTrace l ∧ t.sid < S ∧ x.1 < K ∧ x.2 < V)
    (hu : ∀ {x t u}, W x t → W x u → t = u) (hL : 0 < L) (hN : K*V ≤ S*L) :
    ∃ a : Layout K V S L, Placed l W a := by
  classical
  let name (z : Fin K × Fin V) : Version := (z.1.val,z.2.val)
  have bounds {x t} (h : W x t) : t.sid < S ∧ ∃ z, name z = x := by
    obtain ⟨_,hs,hk,hv⟩ := hW h
    exact ⟨hs,(⟨x.1,hk⟩,⟨x.2,hv⟩),rfl⟩
  let earlier (t : TxnId) := Finset.univ.filter fun z =>
    ∃ w, W (name z) w ∧ Before w t
  let rank (t : TxnId) := (earlier t).card
  have strict {x t u} (hw : W x t) (h : Before t u) :
      rank t < rank u := by
    apply Finset.card_lt_card
    constructor
    · intro z hz
      obtain ⟨hu,w,he,hb⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hu,w,he,by unfold Before at *; omega⟩
    · intro hs
      obtain ⟨z,rfl⟩ := (bounds hw).2
      obtain ⟨_,w,he,hb⟩ := Finset.mem_filter.mp
        (hs (x := z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hw,h⟩))
      obtain rfl := hu he hw
      unfold Before at hb
      omega
  have bound {x t} (hw : W x t) : t.sid + rank t / L < 2*S := by
    have := (bounds hw).1
    have hr : rank t ≤ K*V := by simpa using (earlier t).card_le_univ
    have := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hr.trans hN :
      rank t ≤ L*S)
    omega
  let a : Layout K V S L := fun z =>
    if h : ∃ t, W (name z) t then
      some (⟨h.choose.sid + rank h.choose / L, bound h.choose_spec⟩,
        ⟨rank h.choose % L, Nat.mod_lt _ hL⟩)
    else none
  have pos {p i t} (h : At W a p i t) :
      p.val = t.sid + rank t / L ∧ i.val = rank t % L := by
    obtain ⟨_,⟨z,rfl,he⟩,hw⟩ := h
    have hx : ∃ u, W (name z) u := ⟨_,hw⟩
    rw [hu hw hx.choose_spec]
    simp only [a, dite_eq_left hx, Option.some.injEq, Prod.mk.injEq] at he
    exact ⟨congrArg Fin.val he.1.symm,congrArg Fin.val he.2.symm⟩
  refine ⟨a,fun x => ⟨?_,?_⟩,?_⟩
  · rintro ⟨p,i,z,rfl,he⟩
    unfold a at he
    split at he
    next h => exact h
    next => contradiction
  · rintro ⟨t,ht⟩
    obtain ⟨z,rfl⟩ := (bounds ht).2
    have hx : ∃ u, W (name z) u := ⟨t,ht⟩
    exact ⟨_,_,z,rfl,dite_eq_left hx⟩
  · intro p i j t u ht hu hij
    obtain ⟨hp,hi⟩ := pos ht
    obtain ⟨hq,hj⟩ := pos hu
    obtain ⟨_,_,hx⟩ := ht
    obtain ⟨_,_,hy⟩ := hu
    have hs : t.sid = u.sid := by
      rcases lt_trichotomy t.sid u.sid with h | h | h
      · have : rank t / L ≤ rank u / L := Nat.div_le_div_right (strict hx (Or.inl h)).le
        omega
      · exact h
      · have : rank u / L ≤ rank t / L := Nat.div_le_div_right (strict hy (Or.inl h)).le
        omega
    rcases lt_trichotomy t.idx u.idx with h | h | h
    · exact Or.inr ⟨hs,h,(hW hy).1⟩
    · exact Or.inl (congrArg₂ TxnId.mk hs h)
    · have hr := strict hy (Or.inr ⟨hs.symm,h⟩)
      have he : rank t / L = rank u / L := by omega
      have h₁ := Nat.div_add_mod (rank t) L
      rw [he] at h₁
      have h₂ := Nat.div_add_mod (rank u) L
      omega

variable {a : Layout K V S L} {R : TxnId → TxnId → Prop}

/-- An edge persists when the source moves back and the target moves forward
in their respective sessions. Either endpoint can stay in place. -/
def Ordered (l : List (Arrival ℕ ℕ)) (R : TxnId → TxnId → Prop) : Prop :=
  ∀ ⦃t v w u⦄, (t = v ∨ (ofTrace l).so t v) → R v w → (w = u ∨ (ofTrace l).so w u) → R t u

/-- For two layouts in session order and a relation that satisfies `Ordered l`,
each target position selects a prefix of the source chain. Its length increases
weakly as the target moves forward. The two chains can have different lengths. -/
theorem cuts {B K' V' : ℕ} {W' : Version → TxnId → Prop} {a' : Layout K' V' S B}
    (ha : Placed l W a) (ha' : Placed l W' a') (hr : Ordered l R) (p q : Fin (2*S)) :
    ∃ f : Fin B → ℕ, Monotone f ∧ (∀ j, f j ≤ L) ∧
      ∀ i j t u, At W a p i t → At W' a' q j u → (i.val < f j ↔ R t u) := by
  classical
  let s (j : Fin B) := Finset.univ.filter fun i : Fin L =>
    ∃ k t u, k ≤ j ∧ At W a p i t ∧ At W' a' q k u ∧ R t u
  let c (j : Fin B) := (s j).sup fun i => i.val + 1
  refine ⟨c,?_,fun _ => Finset.sup_le fun i _ => i.isLt,?_⟩
  · intro i j h
    apply Finset.sup_le
    intro b hb
    obtain ⟨hv,k,t,u,hk,ht,hu,he⟩ := Finset.mem_filter.mp hb
    exact Finset.le_sup (f := fun z : Fin L => z.val + 1) (s := s j)
      (Finset.mem_filter.mpr ⟨hv,k,t,u,hk.trans h,ht,hu,he⟩)
  · intro i j t u ht hu
    simp only [c,Finset.lt_sup_iff,s,Finset.mem_filter,
      Finset.mem_univ,true_and,Nat.lt_succ_iff,← Fin.le_def]
    constructor
    · rintro ⟨b,⟨k,v,w,hk,hv,hw,he⟩,hb⟩
      exact hr (ha.ordered ht hv hb) he (ha'.ordered hw hu hk)
    · exact fun he => ⟨i,⟨j,t,u,le_rfl,ht,hu,he⟩,le_rfl⟩

private theorem strip (ha : Placed l W a) (hr : Ordered l R) (p q : Fin (2*S)) :
    ∃ f : Fin L → Fin (2*L), StrictMono f ∧
      ∀ i j t u, At W a p i t → At W a q j u →
        (j.val + i.val < (f j).val ↔ R t u) := by
  obtain ⟨c,hm,hc,ht⟩ := cuts ha ha hr p q
  refine ⟨fun j => ⟨j.val + c j, by have := hc j; omega⟩,?_,?_⟩
  · intro i j hij
    exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_of_lt_of_le hij (hm hij.le))
  · intro i j t u h h'
    exact Nat.add_lt_add_iff_left.trans (ht i j t u h h')

/-- Suppose each pair below `K,V` names at most one transaction of the history
and all entries of `W` meet these limits and the session limit `S`.
For `L > 0` and `K*V ≤ S*L`, one layout with a table of sets per relation
represents every relation that satisfies `Ordered l` on the named transactions. -/
theorem exists_ordered (hW : ∀ {x t}, W x t →
    t ∈ ofTrace l ∧ t.sid < S ∧ x.1 < K ∧ x.2 < V)
    (hu : ∀ {x t u}, W x t → W x u → t = u) (hL : 0 < L) (hN : K*V ≤ S*L) :
    ∃ a : Layout K V S L, ∀ R, Ordered l R → ∃ b : Strips S L,
      ∀ x y, Path a b x y ↔ ∃ t u, W x t ∧ W y u ∧ R t u := by
  obtain ⟨a,ha⟩ := place hW hu hL hN
  refine ⟨a,fun R hr => ⟨fun z => Set.range (strip ha hr z.1 z.2).choose, ?_⟩⟩
  intro x y
  constructor
  · rintro ⟨p,i,q,j,hx,hy,f,hf,he,h⟩
    obtain ⟨t,ht⟩ := (ha.used x).mp ⟨p,i,hx⟩
    obtain ⟨u,hu⟩ := (ha.used y).mp ⟨q,j,hy⟩
    obtain ⟨hg,hg'⟩ := (strip ha hr p q).choose_spec
    obtain rfl := (hf.range_inj_of_wellFoundedLT hg).mp he
    exact ⟨t,u,ht,hu,(hg' i j t u ⟨x,hx,ht⟩ ⟨y,hy,hu⟩).mp h⟩
  · rintro ⟨t,u,ht,hu,h⟩
    obtain ⟨p,i,hx⟩ := (ha.used x).mpr ⟨t,ht⟩
    obtain ⟨q,j,hy⟩ := (ha.used y).mpr ⟨u,hu⟩
    obtain ⟨hg,hg'⟩ := (strip ha hr p q).choose_spec
    exact ⟨p,i,q,j,hx,hy,_,hg,rfl,(hg' i j t u ⟨x,hx,ht⟩ ⟨y,hy,hu⟩).mpr h⟩

/-- For `NamesBelow S K V l`, let `L > 0` and `K * V ≤ S * L`.
One layout suffices for every relation `R` that includes session order.
For each such relation, a table of sets gives exactly the paths of length zero
or more between the writers that the history selects. -/
theorem exists_layout (hn : NamesBelow S K V l) (hL : 0 < L) (hN : K*V ≤ S*L) :
    ∃ a : Layout K V S L, ∀ R, (ofTrace l).so ≤ R → ∃ b : Strips S L,
      ∀ x y, Path a b x y ↔ ∃ t u, Writer (ofTrace l) x t ∧ Writer (ofTrace l) y u ∧
        ReflTransGen R t u := by
  have bounds {x t} (h : Writer (ofTrace l) x t) :
      t ∈ ofTrace l ∧ t.sid < S ∧ x.1 < K ∧ x.2 < V := by
    obtain ⟨c,hc,he,ht⟩ := exists_arrival_of_mem_ofTrace (mem_of_writer? h)
    have hw := lastWrite_of_writer? h
    rw [ht] at hw
    exact ⟨mem_of_writer? h,he ▸ (hn c hc).1,hn.of_lastWrite hc hw⟩
  obtain ⟨a,ha⟩ := exists_ordered bounds writer_unique hL hN
  refine ⟨a,fun R hr => ha (ReflTransGen R) ?_⟩
  intro t v w u ht hp hu
  have step {t v} (h : t = v ∨ (ofTrace l).so t v) : ReflTransGen R t v := by
    rcases h with rfl | h
    · exact .refl
    · exact .single (hr _ _ h)
  exact (step ht).trans (hp.trans (step hu))

end IsolationMonitoring.Optimal.CC.Window.Few
