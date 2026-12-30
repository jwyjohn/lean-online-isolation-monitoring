module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeOrder

/-!
# A code for the SI front checker with few sessions

Record the windows and the layout of their cells. For sessions and reader groups,
record a cut per source chain. For each pair of chains, record the range of the
function that adds each position to its cut. This function increases strictly.
These data determine every stored minimum.

`usesBits_chains` bounds the size of an injective code of the states reached on
`SI.Within d K V S` when `0 < L` and `K * d ≤ S * L`. The value limit occurs only
in the cost of the windows.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Relation

variable {d K V S L : ℕ} {l r : List (Arrival ℕ ℕ)} {σ τ : Core ℕ ℕ}

/-- Window entries, chain positions, cuts for sessions and reader groups, and
sets of positions for pairs of chains. -/
abbrev ChainCode (d K V S L : ℕ) :=
  (Cell d K → Option (Fin V)) × Layout d K S L ×
  (Fin (2*S) × (Fin S ⊕ Fin K) → Fin (L+1)) ×
  (Fin (2*S) × Fin (2*S) → Set (Fin (2*L)))

/-- The role of a session or reader group. -/
private def otherRole : Fin S ⊕ Fin K → Role ℕ
  | .inl s => .last s
  | .inr k => .readers k

/-- A path from the given chain position to a role, as specified by the code. -/
private def query (c : ChainCode d K V S L) (p : Fin (2*S)) (i : Fin L) :
    Index d K S → Prop
  | .inl s => i.val < (c.2.2.1 (p, .inl s)).val
  | .inr (.inr k) => i.val < (c.2.2.1 (p, .inr k)).val
  | .inr (.inl x) => ∃ q j, c.2.1 x = some (q, j) ∧
    ∃ f : Fin L → Fin (2*L), StrictMono f ∧ Set.range f = c.2.2.2 (p,q) ∧
      j.val + i.val < (f j).val

/-- The layout, cuts and ranges give the correct answers on occupied cells. -/
private def Matches (σ : Core ℕ ℕ) (c : ChainCode d K V S L) : Prop :=
  c.1 = (fun x => entry V ((σ.window x.1)[x.2.val]?)) ∧
  ∀ (x : Cell d K) (u : Index d K S), x.2.val + 1 < (σ.window x.1).length →
    (σ.covers (role u) x.1 x.2 = true ↔ ∃ p i, c.2.1 x = some (p,i) ∧ query c p i u)

private theorem exists_matches (hl : SI.Within d K V S l) (hs : (checker ℕ ℕ d).run l = some σ)
    (hL : 0 < L) (hN : K * d ≤ S * L) : ∃ c : ChainCode d K V S L, Matches σ c := by
  obtain ⟨a, h⟩ := exists_placed hl.2 hL hN
  have hi := run_spec hl.1.1 hl.1.2
  rw [hs] at hi
  change Inv d l σ at hi
  let f p q := (h.exists_strip p q).choose
  let c : ChainCode d K V S L := (fun x => entry V ((σ.window x.1)[x.2.val]?), a,
    fun z => (h.exists_cut z.1 (Group l (otherRole z.2))).choose,
    fun z => Set.range (f z.1 z.2))
  refine ⟨c, rfl, fun x u hp => ?_⟩
  rw [hi.window] at hp
  have hx : x.2.val < (versions l x.1.val).length := by rw [List.length_take] at hp; omega
  obtain ⟨t, ht⟩ := writer_of_get (List.getElem?_eq_getElem hx)
  obtain ⟨⟨p,i⟩, ha⟩ := (h.used x).mpr ⟨t, ht⟩
  have ha' : AtPos l a p i t := ⟨x, ha, ht⟩
  have hv : (role u).valid d = true := by
    rcases u with s | ⟨k,j⟩ | k
    · rfl
    · exact decide_eq_true j.isLt
    · rfl
  rw [hi.covers ht hp hv]
  suffices Reach (graph l) t (Group l (role u)) ↔ query c p i u by
    rw [this]
    refine ⟨fun he => ⟨p,i,ha,he⟩, ?_⟩
    rintro ⟨q,j,hq,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hq))
    exact he
  rcases u with s | ⟨k,b⟩ | k
  · exact (h.cut_iff ha' (Group l (.last s))).symm
  · constructor
    · rintro ⟨w, hw, hb⟩
      obtain ⟨⟨q,j⟩, hj⟩ := (h.used (k,b)).mpr ⟨w, hb⟩
      obtain ⟨hf, he⟩ := (h.exists_strip p q).choose_spec
      refine ⟨q,j,hj,f p q,hf,rfl,?_⟩
      unfold f
      rw [he, Nat.add_lt_add_iff_left, h.cut_iff ha']
      exact ⟨w, hw, j, le_rfl, (k,b), hj, hb⟩
    · rintro ⟨q,j,hj,g,hg,hr,he⟩
      obtain ⟨w,hw⟩ := (h.used (k,b)).mp ⟨_,hj⟩
      obtain ⟨hf, eq⟩ := (h.exists_strip p q).choose_spec
      obtain rfl := (hg.range_inj_of_wellFoundedLT hf).mp hr
      rw [eq, Nat.add_lt_add_iff_left, h.cut_iff ha'] at he
      obtain ⟨v,hv,z,hz,hu⟩ := he
      exact ⟨w, hv.trans (h.path hu ⟨(k,b),hj,hw⟩ hz), hw⟩
  · exact (h.cut_iff ha' (Group l (.readers k))).symm

variable {c : ChainCode d K V S L}

/-- The name limits hold and each stored lag has a parent. -/
private def BoundedFront (d K V S : ℕ) (σ : Core ℕ ℕ) : Prop :=
  Fits d K V S σ ∧ ∀ r k i, σ.front r k = some i → i+1 < (σ.window k).length

private theorem Matches.le (h : Matches σ c) (h' : Matches τ c)
    (hs : BoundedFront d K V S σ)
    (k : Fin K) (u : Index d K S) {i : ℕ} (he : σ.front (role u) k = some i) :
    ∃ j, τ.front (role u) k = some j ∧ j ≤ i := by
  have hp := hs.2 _ _ _ he
  have hw := List.getElem?_eq_getElem hp
  obtain ⟨_, hb, hv⟩ := hs.1.window hw
  have hm := entry_eq (congrFun (h.1.symm.trans h'.1) (k,⟨i+1,hb⟩)) hw hv
  let x : Cell d K := (k,⟨i,by omega⟩)
  have ht : τ.covers (role u) k i = true :=
    (h'.2 x u (List.getElem?_eq_some_iff.mp hm).1).mpr
      ((h.2 x u hp).mp (by simp [Core.covers,x,he]))
  cases e : τ.front (role u) k with
  | none => simp [Core.covers,e] at ht
  | some j => exact ⟨j,rfl,by simpa [Core.covers,e] using ht⟩

private theorem Matches.eq (h : Matches σ c) (h' : Matches τ c)
    (hs : BoundedFront d K V S σ) (ht : BoundedFront d K V S τ) :
    σ = τ := by
  apply encode_inj hs.1 ht.1
  apply congrArg some
  refine Prod.ext (h.1.symm.trans h'.1) ?_
  funext ⟨u,k⟩
  apply congrArg (entry _)
  have imp {a b : Core ℕ ℕ} (ha : Matches a c) (hb : Matches b c)
      (hu : BoundedFront d K V S a) (hv : BoundedFront d K V S b)
      {i : ℕ} (he : a.front (role u) k = some i) : b.front (role u) k = some i := by
    obtain ⟨j, hj, hji⟩ := ha.le hb hu k u he
    obtain ⟨t, he', htj⟩ := hb.le ha hv k u hj
    rw [he] at he'
    obtain rfl := Option.some.inj he'
    rw [hj, Nat.le_antisymm htj hji]
  exact Option.ext fun _ => ⟨imp h h' hs ht, imp h' h ht hs⟩

/-- Count bits for the windows, the layout, the cuts, the ranges and a violation flag. -/
def chainBits (d K V S L : ℕ) : ℕ :=
  K*d * Nat.clog 2 (V+1) + K*d * Nat.clog 2 (2*S*L+1) +
    2*S*(S+K) * Nat.clog 2 (L+1) + 2*S*(2*S)*(2*L) + 1

private theorem chain_card (d K V S L : ℕ) :
    Fintype.card (Option (ChainCode d K V S L)) ≤ 2 ^ chainBits d K V S L := by
  have pow (n m : ℕ) : n ^ m ≤ 2 ^ (m * Nat.clog 2 n) := by
    rw [Nat.mul_comm m, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  unfold chainBits
  rw [Fintype.card_option, Nat.pow_succ, Nat.mul_two]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  simp only [ChainCode, Cell, Layout, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_set]
  rw [← Nat.pow_mul, Nat.mul_comm (2*L), Nat.pow_add, Nat.pow_add, Nat.pow_add,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (pow _ _) (pow _ _)) (pow _ _))

/-- Let `0 < L` and `K * d ≤ S * L`. On each successful run on `SI.Within d K V S`,
let `g` give a state that satisfies `Fits d K U S` with the same lags and window lengths.
The images of the reached states under `Option.map g` have an injective code. -/
theorem chain_image (d K V S L U : ℕ) (hL : 0 < L) (hN : K * d ≤ S * L)
    (g : Core ℕ ℕ → Core ℕ ℕ)
    (hg : ∀ l σ, SI.Within d K V S l → (checker ℕ ℕ d).run l = some σ →
      Fits d K U S (g σ) ∧ (g σ).front = σ.front ∧
        ∀ k, ((g σ).window k).length = (σ.window k).length) :
    ∃ e : Option (Core ℕ ℕ) → Fin (2 ^ chainBits d K U S L), ∀ l r,
      SI.Within d K V S l → SI.Within d K V S r →
      e (((checker ℕ ℕ d).run l).map g) = e (((checker ℕ ℕ d).run r).map g) →
      ((checker ℕ ℕ d).run l).map g = ((checker ℕ ℕ d).run r).map g := by
  classical
  have hc := chain_card d K U S L
  rw [← Fintype.card_fin (2 ^ _)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f (σ : Core ℕ ℕ) : Option (ChainCode d K U S L) :=
    if h : ∃ c : ChainCode d K U S L, Matches σ c then some h.choose else none
  have spec {l σ} (hl : SI.Within d K V S l) (hs : (checker ℕ ℕ d).run l = some σ) :
      ∃ c, f (g σ) = some c ∧ Matches (g σ) c ∧ BoundedFront d K U S (g σ) := by
    obtain ⟨hu,hf,hw⟩ := hg l σ hl hs
    obtain ⟨c,_,hm⟩ := exists_matches hl hs hL hN
    have h : ∃ z : ChainCode d K U S L, Matches (g σ) z := by
      refine ⟨(fun x => entry U (((g σ).window x.1)[x.2.val]?),c.2),rfl,fun x u hp => ?_⟩
      rw [hw] at hp
      unfold Core.covers
      rw [hf]
      exact hm x u hp
    refine ⟨_,dite_eq_left h,h.choose_spec,hu,fun r k i he => ?_⟩
    rw [hf] at he
    rw [hw]
    exact (stored hs he).2.2
  refine ⟨fun o => e (o.bind f), fun l r hl hr he => ?_⟩
  have eq := e.injective he
  cases hs : (checker ℕ ℕ d).run l <;> cases ht : (checker ℕ ℕ d).run r <;>
    rw [hs, ht] at eq
  · obtain ⟨_,h,_⟩ := spec hr ht
    cases eq.trans h
  · obtain ⟨_,h,_⟩ := spec hl hs
    cases eq.symm.trans h
  · obtain ⟨c,h,hc,hu⟩ := spec hl hs
    obtain ⟨c',h',hc',hv⟩ := spec hr ht
    obtain rfl := Option.some.inj (h.symm.trans (eq.trans h'))
    exact congrArg some (hc.eq hc' hu hv)

/-- For `L > 0` and `K * d ≤ S * L`, the SI front checker has a code of at most
`chainBits d K V S L` bits on all inputs of `SI.Within d K V S`. -/
theorem usesBits_chains (d K V S L : ℕ) (hL : 0 < L) (hN : K * d ≤ S * L) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S) (chainBits d K V S L) := by
  obtain ⟨e,he⟩ := chain_image d K V S L V hL hN id fun _ _ h hs =>
    ⟨fits_run h.1.1 h.1.2 h.2 hs,rfl,fun _ => rfl⟩
  simp only [Option.map_id] at he
  exact ⟨e,he⟩

end IsolationMonitoring.SI.Front
