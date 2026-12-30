module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountColumns
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Short chains of writers for the SI front checker

Order the occupied window cells by session and then by position in the session.
Cells of one transaction can have the same rank. Split at multiples of `L` and at
changes of session. Assume `NamesBelow S K V l`, `0 < L` and `K * d ≤ S * L`.
Then `2 * S` chains suffice. Each position in a chain is below `L`.
In one chain, an earlier writer reaches each later writer.

`exists_cut` records the writers that reach a group by one prefix length per chain.
`exists_strip` records a monotone list of prefix lengths by a set of positions.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Optimal Relation

variable {d K V S L : ℕ} {l : List (Arrival ℕ ℕ)}

/-- A key and a position in its window. -/
abbrev Cell (d K : ℕ) := Fin K × Fin d

/-- The chain number and position of an occupied cell. -/
abbrev Layout (d K S L : ℕ) := Cell d K → Option (Fin (2 * S) × Fin L)

/-- A writer at a position of a chain. -/
def AtPos (l : List (Arrival ℕ ℕ)) (a : Layout d K S L) (p : Fin (2 * S)) (i : Fin L)
    (t : TxnId) : Prop :=
  ∃ x : Cell d K, a x = some (p, i) ∧ Writer l x.1 x.2 t

/-- A layout assigns positions exactly to occupied cells. The order in each chain
implies reachability in the SI graph. -/
structure Placed (l : List (Arrival ℕ ℕ)) (a : Layout d K S L) : Prop where
  /-- A cell has a position exactly when it has a writer. -/
  used : ∀ x, (∃ z, a x = some z) ↔ ∃ w, Writer l x.1 x.2 w
  /-- Writers in one chain follow the order of its positions. -/
  path : ∀ {p i j t u}, AtPos l a p i t → AtPos l a p j u → i ≤ j →
    ReflTransGen (graph l) t u

/-- The order of the writers before the split into chains. -/
private def Before (t u : TxnId) : Prop :=
  t.sid < u.sid ∨ (t.sid = u.sid ∧ t.idx < u.idx)

/-- With names below `S`, `K` and `V`, at most `2 * S` chains of length at most
`L` suffice if `L` is positive and `S * L` covers the window cells. -/
theorem exists_placed (hn : NamesBelow S K V l) (hL : 0 < L) (hN : K * d ≤ S * L) :
    ∃ a : Layout d K S L, Placed l a := by
  classical
  let earlier (t : TxnId) := Finset.univ.filter fun x : Cell d K =>
    ∃ w, Writer l x.1 x.2 w ∧ Before w t
  let rank (t : TxnId) := (earlier t).card
  have strict {x : Cell d K} {t u : TxnId} (hw : Writer l x.1 x.2 t) (h : Before t u) :
      rank t < rank u := by
    apply Finset.card_lt_card
    constructor
    · intro y hy
      obtain ⟨_, w, he, hb⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, he, by unfold Before at *; omega⟩
    · intro hs
      obtain ⟨_, w, he, hb⟩ := Finset.mem_filter.mp
        (hs (x := x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, hw, h⟩))
      obtain rfl := he.unique hw
      unfold Before at hb
      omega
  have bound (x : Cell d K) {t} (hw : Writer l x.1 x.2 t) : t.sid + rank t / L < 2*S := by
    obtain ⟨c, hc, he, _⟩ := exists_arrival_of_mem_ofTrace hw.mem
    have hs := (hn c hc).1
    have hr : rank t ≤ K * d := by simpa [Cell] using (earlier t).card_le_univ
    have := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hr.trans hN :
      rank t ≤ L * S)
    omega
  let a : Layout d K S L := fun x =>
    if h : ∃ t, Writer l x.1 x.2 t then
      some (⟨h.choose.sid + rank h.choose / L, bound x h.choose_spec⟩,
        ⟨rank h.choose % L, Nat.mod_lt _ hL⟩)
    else none
  have pos {p i t} (h : AtPos l a p i t) :
      p.val = t.sid + rank t / L ∧ i.val = rank t % L := by
    obtain ⟨x, he, hw⟩ := h
    have hx : ∃ t, Writer l x.1 x.2 t := ⟨_, hw⟩
    rw [show t = hx.choose from hw.unique hx.choose_spec]
    simp only [a, dite_eq_left hx, Option.some.injEq, Prod.mk.injEq] at he
    exact ⟨congrArg Fin.val he.1.symm, congrArg Fin.val he.2.symm⟩
  refine ⟨a, fun x => ?_, ?_⟩
  · unfold a
    split
    · rename_i hx
      exact ⟨fun _ => hx, fun _ => ⟨_, rfl⟩⟩
    · rename_i hx
      simp [hx]
  · intro p i j t u ht hu hij
    obtain ⟨hp, hi⟩ := pos ht
    obtain ⟨hq, hj⟩ := pos hu
    obtain ⟨x, _, hx⟩ := ht
    obtain ⟨y, _, hy⟩ := hu
    have hs : t.sid = u.sid := by
      rcases lt_trichotomy t.sid u.sid with h | h | h
      · have : rank t / L ≤ rank u / L := Nat.div_le_div_right (strict (x := x) hx (Or.inl h)).le
        omega
      · exact h
      · have : rank u / L ≤ rank t / L := Nat.div_le_div_right (strict (x := y) hy (Or.inl h)).le
        omega
    rcases lt_trichotomy t.idx u.idx with h | h | h
    · exact .single (Or.inl (Or.inl ⟨hs, h, hy.mem⟩))
    · rw [show t = u from congrArg₂ TxnId.mk hs h]
    · have hr := strict (x := y) hy (Or.inr ⟨hs.symm, h⟩)
      have he : rank t / L = rank u / L := by omega
      have h₁ := Nat.div_add_mod (rank t) L
      rw [he] at h₁
      have h₂ := Nat.div_add_mod (rank u) L
      omega

variable {a : Layout d K S L}

/-- A position is below the cut exactly when a writer at that position or
a later position on the chain reaches the group. -/
theorem Placed.exists_cut (_h : Placed l a) (p : Fin (2*S)) (g : TxnId → Prop) :
    ∃ c : Fin (L+1), ∀ i : Fin L, i.val < c.val ↔
      ∃ j t, i ≤ j ∧ AtPos l a p j t ∧
        _root_.IsolationMonitoring.Reach (graph l) t g := by
  classical
  let s := Finset.univ.filter fun j : Fin L =>
    ∃ t, AtPos l a p j t ∧ _root_.IsolationMonitoring.Reach (graph l) t g
  refine ⟨⟨s.sup fun j => j.val + 1,
    Nat.lt_succ_of_le (Finset.sup_le fun j _ => j.isLt)⟩, fun i => ?_⟩
  simp only [Finset.lt_sup_iff, s, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.lt_succ_iff, ← Fin.le_def]
  exact ⟨fun ⟨j, ⟨t, ht, hr⟩, he⟩ => ⟨j, t, he, ht, hr⟩,
    fun ⟨j, t, he, ht, hr⟩ => ⟨j, ⟨t, ht, hr⟩, he⟩⟩

/-- A cut on the chain gives the path test at each occupied position. -/
theorem Placed.cut_iff (h : Placed l a) {p i t} (ht : AtPos l a p i t) (g : TxnId → Prop) :
    i.val < (h.exists_cut p g).choose.val ↔
      _root_.IsolationMonitoring.Reach (graph l) t g := by
  rw [(h.exists_cut p g).choose_spec]
  exact ⟨fun ⟨_, _, he, hu, v, hv, hg⟩ => ⟨v, (h.path ht hu he).trans hv, hg⟩,
    fun he => ⟨i, t, le_rfl, ht, he⟩⟩

/-- The writers of a chain up to and including position `j`. -/
def UpTo (l : List (Arrival ℕ ℕ)) (a : Layout d K S L) (q : Fin (2*S)) (j : Fin L)
    (t : TxnId) : Prop :=
  ∃ i, i ≤ j ∧ AtPos l a q i t

/-- The cuts for the prefixes of the target chain increase weakly. Add the position
to each cut to obtain a strictly increasing function. -/
theorem Placed.exists_strip (h : Placed l a) (p q : Fin (2*S)) :
    ∃ f : Fin L → Fin (2*L), StrictMono f ∧ ∀ j,
      (f j).val = j.val + (h.exists_cut p (UpTo l a q j)).choose.val := by
  let c (j : Fin L) := (h.exists_cut p (UpTo l a q j)).choose
  refine ⟨fun j => ⟨j.val + (c j).val, by have := (c j).isLt; omega⟩, ?_, fun j => rfl⟩
  intro i j hij
  have hle : (c i).val ≤ (c j).val := by
    by_contra! hn
    let u : Fin L := ⟨(c j).val, by have := (c i).isLt; omega⟩
    obtain ⟨b,t,he,hb,v,hv,z,hz,hg⟩ :=
      ((h.exists_cut p (UpTo l a q i)).choose_spec u).mp hn
    exact (Nat.lt_irrefl (c j).val) (((h.exists_cut p (UpTo l a q j)).choose_spec u).mpr
      ⟨b,t,he,hb,v,hv,z,hz.trans hij.le,hg⟩)
  exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_of_lt_of_le hij hle)

end IsolationMonitoring.SI.Front
