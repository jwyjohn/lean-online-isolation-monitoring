module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewChains

/-!
# A code for CC windows with few sessions

The code uses one layout for all writers, including the writers outside the window.
Two tables of sets give the causal paths and the paths in CC saturation.
The causal paths give the versions in the past of a writer. Closure on each key
under the second relation gives its frontier. The code stores session frontiers
directly. These data and the window values determine all marks.

`usesBits_chains` counts bits for the original window states on `Admissible.stale d`
with `NamesBelow S K V`. It requires a positive length limit `L` with `K * V ≤ S * L`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History ManyKeys

variable {d K V S L : ℕ} {l : List (Arrival ℕ ℕ)} {σ τ : State}

/-- Window values, a layout of writers, session frontiers and two tables of paths. -/
abbrev ChainCode (d K V S L : ℕ) :=
  (Slot d K → Option (Fin V)) × Layout K V S L × (Fin S × Fin K × Fin V → Bool) ×
    Strips S L × Strips S L

/-- Bits for the values, layout, session frontiers, two path relations and rejection. -/
def chainBits (d K V S L : ℕ) : ℕ :=
  K*d * Nat.clog 2 (V+1) + K*V * Nat.clog 2 (2*S*L+1) + S*(K*V) +
    2*(2*S*(2*S)*(2*L)) + 1

private def Decodes (c : ChainCode d K V S L) (σ : State) : Prop :=
  Fits d K V S σ ∧ c.1 = value V σ ∧ ∃ g : Graph,
    Tracks g (σ.cells.image Prod.fst) g.le σ.paths ∧
    (∀ x y, g.le x y = true ↔ Path c.2.1 c.2.2.2.2 x y) ∧
    (∀ x y, y ∈ g.past x ↔ ∃ z, Path c.2.1 c.2.2.2.1 z x ∧ z.1 = y.1 ∧
      g.le y z = true) ∧
    (∀ s x, x ∈ g.sess s ↔ ∃ u : Fin S, ∃ k : Fin K, ∃ v : Fin V,
      u.val = s ∧ (k.val,v.val) = x ∧ c.2.2.1 (u,k,v) = true)

private theorem exists_code (hd : 2 ≤ d) (hw : Admissible.stale d l)
    (hn : NamesBelow S K V l) (hs : (windowChecker d).run l = some σ)
    (hL : 0 < L) (hN : K*V ≤ S*L) : ∃ c : ChainCode d K V S L, Decodes c σ := by
  have h := sim_run hd hw
  rw [hs] at h
  obtain ⟨g,he⟩ : ∃ g, checker.run l = some g := by
    cases he : checker.run l with
    | none => rw [he] at h; exact False.elim h
    | some g => exact ⟨_,rfl⟩
  rw [he, Sim] at h
  have hg := inv_run hw.1.noLateWriter he
  obtain ⟨a,ha⟩ := exists_layout hn hL hN
  obtain ⟨b,hb⟩ := ha (ofTrace l).toAbs.rel (fun _ _ e => Or.inl e)
  obtain ⟨r,hr⟩ := ha (satRel (ofTrace l)) (fun _ _ e => Or.inl (Or.inl e))
  let f (z : Fin S × Fin K × Fin V) :=
    decide ((z.2.1.val,z.2.2.val) ∈ g.sess z.1.val)
  refine ⟨(value V σ,a,f,b,r),fits_run hw hn hs,rfl,g,h.2,
    fun x y => (hg.rep x y).trans (hr x y).symm,?_,?_⟩
  · intro x y
    rw [hg.past]
    apply exists_congr
    intro z
    refine and_congr ?_ Iff.rfl
    rw [hb]
    exact ⟨fun ⟨u,hu,t,ht,hp⟩ => ⟨t,u,ht,hu,hp⟩,
      fun ⟨t,u,ht,hu,hp⟩ => ⟨u,hu,t,ht,hp⟩⟩
  · intro s x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := hg.sess_used hx
      obtain ⟨w,hw,hv⟩ := (vers_run he x).mp (hg.sess_mem hx)
      obtain ⟨hk,hv'⟩ := hn.of_lastWrite hw hv
      exact ⟨⟨_,(hn u hu).1⟩,⟨_,hk⟩,⟨_,hv'⟩,rfl,rfl,decide_eq_true hx⟩
    · rintro ⟨u,k,v,rfl,rfl,ht⟩
      exact of_decide_eq_true ht

private theorem cells_subset (h : Fits d K V S σ)
    (he : @value d K V σ = @value d K V τ) : σ.cells ⊆ τ.cells := by
  rintro ⟨⟨k,v⟩,i⟩ hm
  obtain ⟨p,w,rfl,rfl,rfl,hp⟩ := h.slot hm
  rw [he] at hp
  exact mem_value hp

private theorem unique {c : ChainCode d K V S L} (h : Decodes c σ) (h' : Decodes c τ) :
    σ = τ := by
  obtain ⟨hs,es,g,ht,ho,hp,hf⟩ := h
  obtain ⟨hs',es',g',ht',ho',hp',hf'⟩ := h'
  have ev := es.symm.trans es'
  have hc := Finset.Subset.antisymm (cells_subset hs ev) (cells_subset hs' ev.symm)
  have he : g.le = g'.le := by
    apply Order.ext
    intro x y
    exact Bool.eq_iff_iff.mpr ((ho x y).trans (ho' x y).symm)
  have hrow : frontier g = frontier g' := by
    funext i
    ext y
    cases i with
    | inl s => exact (hf s y).trans (hf' s y).symm
    | inr x => simp only [frontier,hp,hp',he]
  have htble : σ.paths = τ.paths := by
    ext ⟨i,x,t⟩
    rw [ht,ht',hc,Hits,Hits,hrow,he]
  exact congrArg₂ State.mk hc htble

private theorem card_le (d K V S L : ℕ) :
    Fintype.card (Option (ChainCode d K V S L)) ≤ 2 ^ chainBits d K V S L := by
  have pow (n m : ℕ) : n ^ m ≤ 2 ^ (m * Nat.clog 2 n) := by
    rw [Nat.mul_comm m, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  unfold chainBits
  rw [Fintype.card_option,Nat.pow_succ,Nat.mul_two]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  simp only [ChainCode,Slot,Layout,Strips,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin,Fintype.card_set,Fintype.card_bool,← Nat.pow_mul]
  rw [Nat.mul_comm (2*L),Nat.two_mul (2*S*(2*S)*(2*L))]
  simp only [Nat.pow_add]
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (pow _ _) (pow _ _)))

/-- Let `D` relate finite codes to window states. Suppose that a code determines
at most one state and that every successful run for `d ≥ 2` on `Admissible.stale d`
with `NamesBelow S K V` has such a code. If the codes and one rejection symbol
fit in `b` bits, the window checker uses at most `b` bits on that class. -/
theorem usesBits_of_decodes {α : Type} [Fintype α] {b : ℕ} (D : α → State → Prop)
    (hc : Fintype.card (Option α) ≤ 2 ^ b)
    (exists_code : ∀ {l σ}, 2 ≤ d → Admissible.stale d l → NamesBelow S K V l →
      (windowChecker d).run l = some σ → ∃ c, D c σ)
    (unique : ∀ {c σ τ}, D c σ → D c τ → σ = τ) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      b := by
  classical
  by_cases hd : d ≤ 1
  · exact ((usesBits_zero hd).mono (fun _ h => h.1)).mono_bits (Nat.zero_le _)
  rw [← Fintype.card_fin (2 ^ _)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f (σ : State) : Option α :=
    if h : ∃ c, D c σ then some h.choose else none
  have spec {l σ} (hl : Admissible.stale d l ∧ NamesBelow S K V l)
      (hs : (windowChecker d).run l = some σ) : ∃ c, f σ = some c ∧ D c σ := by
    have h := exists_code (by omega) hl.1 hl.2 hs
    exact ⟨_,dite_eq_left h,h.choose_spec⟩
  refine ⟨fun o => e (o.bind f),fun l r hl hr he => ?_⟩
  have eq := e.injective he
  cases hs : (windowChecker d).run l <;> cases ht : (windowChecker d).run r <;>
    rw [hs,ht] at eq
  · obtain ⟨_,h,_⟩ := spec hr ht
    cases eq.trans h
  · obtain ⟨_,h,_⟩ := spec hl hs
    cases eq.symm.trans h
  · obtain ⟨c,h,hc⟩ := spec hl hs
    obtain ⟨c',h',hc'⟩ := spec hr ht
    obtain rfl := Option.some.inj (h.symm.trans (eq.trans h'))
    exact congrArg some (unique hc hc')

/-- For `L > 0` and `K * V ≤ S * L`, the original window checker uses at most
`chainBits d K V S L` bits on `Admissible.stale d` with `NamesBelow S K V`. -/
theorem usesBits_chains (d K V S L : ℕ) (hL : 0 < L) (hN : K*V ≤ S*L) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (chainBits d K V S L) :=
  usesBits_of_decodes Decodes (card_le d K V S L)
    (fun hd hw hn hs => exists_code hd hw hn hs hL hN) unique

end IsolationMonitoring.Optimal.CC.Window.Few
