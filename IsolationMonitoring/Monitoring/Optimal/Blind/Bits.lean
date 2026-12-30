module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Correct
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountColumns
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Two codes for the tables

For `NamesBelow S K V`, each version belongs to a set of size `K*V`.
The session table has at most `S*(K*V)` positions. Each of the other four
tables has at most `(K*V)^2` positions. This code applies to every input within
the limits.

On `stale d`, a second code uses the inclusion order of the source sets in each
session. Three counts per session and version determine `prior` and `observed`.
For each writer and key it suffices to list one write and up to `min d V` reads.
The bounds count states after an arrival. They give no bound on the time or
the extra space for the search.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open History Finset

variable {S K V : ℕ} {l : List (Arrival ℕ ℕ)} {σ : State}

/-- One bit per position of the session table and the four tables of version pairs. -/
def bits (K V S : ℕ) := S*(K*V) + 4*(K*V)^2

private abbrev keys (K V : ℕ) := range K ×ˢ range V

private theorem fits (h : Tracks (ofTrace l) σ) (hn : NamesBelow S K V l) :
    (σ.seen ⊆ range S ×ˢ keys K V ∧
    σ.same ⊆ keys K V ×ˢ keys K V ∧ σ.prior ⊆ keys K V ×ˢ keys K V ∧
    σ.observed ⊆ keys K V ×ˢ keys K V ∧ σ.update ⊆ keys K V ×ˢ keys K V) ∧
    ∀ t ∈ ofTrace l, (sources (ofTrace l) t).card ≤ K*V := by
  have bound {t : TxnId} {x : Version} (ht : t ∈ ofTrace l)
      (hx : x ∈ touched ((ofTrace l).txn t)) : x ∈ keys K V := by
    obtain ⟨a,ha,_,he⟩ := exists_arrival_of_mem_ofTrace ht
    rw [he] at hx
    simp only [keys,mem_product,mem_range]
    rcases mem_union.mp hx with hr | hw
    · exact hn.of_mem_extReads ha (List.mem_toFinset.mp hr)
    · exact hn.of_lastWrite ha (Txn.mem_writes.mp hw)
  have read {t : TxnId} {x : Version} (ht : t ∈ ofTrace l)
      (hx : x ∈ ((ofTrace l).txn t).extReads) :=
    bound ht (x := x) (mem_union_left _ (List.mem_toFinset.mpr hx))
  have write {t : TxnId} {x : Version} (ht : t ∈ ofTrace l)
      (hx : x ∈ ((ofTrace l).txn t).writes) :=
    bound ht (x := x) (mem_union_right _ hx)
  have src {t : TxnId} {x : Version} (ht : t ∈ ofTrace l)
      (hx : x ∈ sources (ofTrace l) t) : x ∈ keys K V := by
    rcases mem_sources.mp hx with ⟨u,hu,he⟩ | he
    · exact bound hu.mem_left he
    · exact read ht he
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rintro ⟨s,x⟩ hx
    obtain ⟨t,ht,rfl,he⟩ := (h.seen s x).mp hx
    obtain ⟨a,ha,hs,_⟩ := exists_arrival_of_mem_ofTrace ht
    exact mk_mem_product (mem_range.mpr (hs ▸ (hn a ha).1)) (bound ht he)
  · rintro ⟨x,y⟩ hp
    obtain ⟨t,ht,hx,hy⟩ := (h.same x y).mp hp
    exact mk_mem_product (write ht hx) (write ht hy)
  · rintro ⟨x,y⟩ hp
    obtain ⟨t,ht,hx,hy⟩ := (h.prior x y).mp hp
    exact mk_mem_product (src ht hx) (write ht hy)
  · rintro ⟨x,y⟩ hp
    obtain ⟨t,ht,hx,hy⟩ := (h.observed x y).mp hp
    exact mk_mem_product (src ht hx) (read ht hy)
  · rintro ⟨x,y⟩ hp
    obtain ⟨t,ht,hx,hy⟩ := (h.update x y).mp hp
    exact mk_mem_product (read ht hx) (write ht hy)
  · intro t ht
    have sub : sources (ofTrace l) t ⊆ keys K V := fun _ hx => src ht hx
    simpa only [keys, card_product, card_range] using card_le_card sub

/-- For all name limits, the states of the checker on all inputs with
`NamesBelow S K V` have a code of `S*(K*V) + 4*(K*V)^2` bits. -/
theorem usesBits_names (I : Level) (K V S : ℕ) :
    (checker I).UsesBits (NamesBelow S K V) (bits K V S) := by
  let A := (range S ×ˢ keys K V).powerset
  let B := (keys K V ×ˢ keys K V).powerset
  let D := A ×ˢ B ×ˢ B ×ˢ B ×ˢ B
  let U := D.image fun p => State.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have mem (l) (hl : NamesBelow S K V l) : (checker I).run l ∈ U := by
    let s : State := (checker I).run l
    refine mem_image.mpr ⟨(s.seen,s.same,s.prior,s.observed,s.update),?_,rfl⟩
    simp only [D,A,B,mem_product,mem_powerset]
    exact (fits (tracks_run I l) hl).1
  have size : Fintype.card U ≤ Fintype.card (Fin (2 ^ bits K V S)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    refine card_image_le.trans (le_of_eq ?_)
    simp only [D,A,B,keys,card_product,card_powerset,card_range,← Nat.pow_add,bits,Nat.pow_two]
    congr 1
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let enc (s : State) : Fin (2 ^ bits K V S) :=
    if h : s ∈ U then e ⟨s,h⟩ else ⟨0,Nat.two_pow_pos _⟩
  have eq (s : State) (h : s ∈ U) : enc s = e ⟨s,h⟩ := dite_eq_left h
  refine ⟨enc, fun l r hl hr he => ?_⟩
  rw [eq _ (mem l hl),eq _ (mem r hr)] at he
  exact congrArg Subtype.val (e.injective he)

/-- At each depth the checker states on `stale d` with `NamesBelow S K V` have
a code of `bits K V S` bits. The number of read-only arrivals has no limit. -/
theorem usesBits (I : Level) (d K V S : ℕ) :
    (checker I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (bits K V S) :=
  (usesBits_names I K V S).mono fun _ h => h.2

private theorem source_lt {H : History ℕ ℕ} {u t : TxnId} {x : Version}
    (hu : u ∈ H) (ht : t ∈ H) (hs : u.sid = t.sid)
    (hx : x ∉ sources H u) (hy : x ∈ sources H t) :
    (sources H u).card < (sources H t).card := by
  have sub {a b : TxnId} (h : H.so a b) : sources H a ⊆ sources H b := by
    intro z hz
    apply mem_sources.mpr
    left
    rcases mem_sources.mp hz with ⟨v,hv,he⟩ | he
    · exact ⟨v,so_trans hv h,he⟩
    · exact ⟨a,h,mem_union_left _ (List.mem_toFinset.mpr he)⟩
  rcases lt_trichotomy u.idx t.idx with h | h | h
  · exact card_lt_card ⟨sub ⟨hs,h,ht⟩,fun he => hx (he hy)⟩
  · have : u = t := by cases u; cases t; simp_all
    exact (hx (this.symm ▸ hy)).elim
  · exact (hx (sub ⟨hs.symm,h,hu⟩ hy)).elim

private abbrev Count (S K V : ℕ) := Fin S × ↥(keys K V) → Fin (K*V+2)

private theorem counts (h : Tracks (ofTrace l) σ) (hn : NamesBelow S K V l) :
    ∃ a b c : Count S K V, ∀ x y : ↥(keys K V),
      ((x.val,y.val) ∈ σ.prior ↔ ∃ s, a (s,x) < b (s,y)) ∧
      ((x.val,y.val) ∈ σ.observed ↔ ∃ s, a (s,x) < c (s,y)) := by
  classical
  let H := ofTrace l
  let w := fun t => (sources H t).card + 1
  let group (s : Fin S) (P : TxnId → Prop) :=
    H.ids.toFinset.filter fun t => t.sid = s.val ∧ P t
  have mem (t s P) : t ∈ group s P ↔ t ∈ H ∧ t.sid = s.val ∧ P t := by
    simp [group,mem_ids]
  have bound (s P) : (group s P).sup w < K*V+2 := by
    apply Finset.sup_lt_iff (show 0 < K*V+2 by omega) |>.mpr
    intro t ht
    exact Nat.succ_lt_succ (Nat.lt_succ_of_le ((fits h hn).2 t ((mem t s P).mp ht).1))
  let top (s P) : Fin (K*V+2) := ⟨_,bound s P⟩
  let missing (x : Version) := fun t => x ∉ sources H t
  have test (x : Version) (P : TxnId → Prop) :
      (∃ t ∈ H, x ∈ sources H t ∧ P t) ↔ ∃ s, top s (missing x) < top s P := by
    constructor
    · rintro ⟨t,ht,hx,hp⟩
      obtain ⟨a,ha,hs,_⟩ := exists_arrival_of_mem_ofTrace ht
      let s : Fin S := ⟨t.sid,hs ▸ (hn a ha).1⟩
      refine ⟨s,?_⟩
      change (group s (missing x)).sup w < (group s P).sup w
      refine lt_of_lt_of_le ?_ (le_sup (f := w) ((mem t s P).mpr ⟨ht,rfl,hp⟩))
      apply (Finset.sup_lt_iff (show 0 < w t from Nat.succ_pos _)).mpr
      intro u hu
      obtain ⟨hum,hsu,hxu⟩ := (mem u s _).mp hu
      exact Nat.succ_lt_succ (source_lt hum ht hsu hxu hx)
    · rintro ⟨s,hs⟩
      obtain ⟨t,ht,hlt⟩ := Finset.lt_sup_iff.mp (show
        (group s (missing x)).sup w < (group s P).sup w from hs)
      obtain ⟨ht,hs,hp⟩ := (mem t s _).mp ht
      exact ⟨t,ht,by_contra fun hx =>
        hlt.not_ge (le_sup ((mem t s _).mpr ⟨ht,hs,hx⟩)),hp⟩
  refine ⟨fun p => top p.1 (missing p.2.val),
    fun p => top p.1 (fun t => p.2.val ∈ (H.txn t).writes),
    fun p => top p.1 (fun t => p.2.val ∈ (H.txn t).extReads),fun x y => ?_⟩
  exact ⟨(h.prior _ _).trans (test _ _),(h.observed _ _).trans (test _ _)⟩

private theorem slots {n : ℕ} (P : Fin V → Prop) (f : Fin n → Option ℕ)
    (h : ∀ v, P v → ∃ i, f i = some v.val) :
    ∃ g : Fin n → Option (Fin V), ∀ v, P v ↔ ∃ i, g i = some v := by
  classical
  let R := fun i v => P v ∧ f i = some v.val
  let g := fun i => if he : ∃ v, R i v then some he.choose else none
  refine ⟨g,fun v => ⟨fun hv => ?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := h v hv
    have he : ∃ a, R i a := ⟨v,hv,hi⟩
    exact ⟨i,(dite_eq_left he).trans (congrArg some
      (Fin.ext (Option.some.inj (he.choose_spec.2.symm.trans hi))))⟩
  · rintro ⟨i,hi⟩
    unfold g at hi
    split at hi
    next he => exact Option.some.inj hi ▸ he.choose_spec.1
    next => contradiction

private theorem actions {d : ℕ} (h : Tracks (ofTrace l) σ) (hs : Admissible.stale d l)
    (y : Version) (k : Fin K) :
    ∃ a : Fin 1 → Option (Fin V), ∃ b : Fin d → Option (Fin V), ∀ v : Fin V,
      (((k.val,v.val),y) ∈ σ.same ↔ ∃ i, a i = some v) ∧
      (((k.val,v.val),y) ∈ σ.update ↔ ∃ i, b i = some v) := by
  by_cases hy : y ∈ σ.domain
  · obtain ⟨t,ht,hw⟩ := h.domain.mp hy
    have uniq {u} (hu : u ∈ ofTrace l) (he : y ∈ ((ofTrace l).txn u).writes) : u = t :=
      CC.ManyKeys.writer_unique (x := y)
        ((writer?_eq_some_iff hs.1.1).mpr ⟨hu,Txn.mem_writes.mp he⟩)
        ((writer?_eq_some_iff hs.1.1).mpr ⟨ht,Txn.mem_writes.mp hw⟩)
    obtain ⟨a,ha,_,htx⟩ := exists_arrival_of_mem_ofTrace ht
    obtain ⟨p,r,hpr⟩ := List.append_of_mem ha
    have hp : p ++ [a] <+: l := ⟨r,by simp [hpr]⟩
    obtain ⟨w,hw⟩ := slots (n := 1) (V := V) (fun v => ((k.val,v.val),y) ∈ σ.same)
      (fun _ => a.txn.lastWrite k.val) (by
        intro v hv
        obtain ⟨u,hu,hx,he⟩ := (h.same _ _).mp hv
        rw [uniq hu he,htx] at hx
        exact ⟨0,Txn.mem_writes.mp hx⟩)
    obtain ⟨z,hz⟩ := slots (n := d) (V := V) (fun v => ((k.val,v.val),y) ∈ σ.update)
      (fun i => (Staleness.versions p k.val)[i.val]?) (by
        intro v hv
        obtain ⟨u,hu,hx,he⟩ := (h.update _ _).mp hv
        rw [uniq hu he,htx] at hx
        obtain ⟨i,hi⟩ := List.getElem?_of_mem (hs.2 p a hp _ hx)
        exact ⟨⟨i,(Staleness.get_version hi).1⟩,(Staleness.get_version hi).2⟩)
    exact ⟨w,z,fun v => ⟨hw v,hz v⟩⟩
  · refine ⟨fun _ => none,fun _ => none,fun v => ?_⟩
    simp only [h.same,h.update,reduceCtorEq,exists_false,iff_false]
    constructor <;> rintro ⟨t,ht,_,he⟩ <;> exact hy (h.domain.mpr ⟨t,ht,he⟩)

private abbrev Code (d K V S : ℕ) :=
  (Fin S × ↥(keys K V) → Bool) × Count S K V × Count S K V × Count S K V ×
    (↥(keys K V) × Fin K → Fin 1 → Option (Fin V)) ×
    (↥(keys K V) × Fin K → Fin d → Option (Fin V))

private instance (d K V S : ℕ) : Fintype (Code d K V S) := by
  letI : Fintype (Count S K V) := inferInstance
  letI : Fintype ((↥(keys K V) × Fin K → Fin 1 → Option (Fin V)) ×
    (↥(keys K V) × Fin K → Fin d → Option (Fin V))) := inferInstance
  unfold Code
  infer_instance

variable {d : ℕ}

private def Encodes (c : Code d K V S) (σ : State) : Prop :=
  (∀ (s : Fin S) (x : ↥(keys K V)), (s.val,x.val) ∈ σ.seen ↔ c.1 (s,x) = true) ∧
  (∀ x y : ↥(keys K V),
    ((x.val,y.val) ∈ σ.prior ↔ ∃ s, c.2.1 (s,x) < c.2.2.1 (s,y)) ∧
    ((x.val,y.val) ∈ σ.observed ↔ ∃ s, c.2.1 (s,x) < c.2.2.2.1 (s,y))) ∧
  (∀ (y : ↥(keys K V)) (k : Fin K) (v : Fin V),
    (((k.val,v.val),y.val) ∈ σ.same ↔ ∃ i, c.2.2.2.2.1 (y,k) i = some v) ∧
    (((k.val,v.val),y.val) ∈ σ.update ↔ ∃ i, c.2.2.2.2.2 (y,k) i = some v))

private theorem exists_code (h : Tracks (ofTrace l) σ) (hs : Admissible.stale d l)
    (hn : NamesBelow S K V l) : ∃ c : Code (min d V) K V S, Encodes c σ := by
  have hd : Admissible.stale (min d V) l := by
    rcases le_total d V with he | he
    · rwa [min_eq_left he]
    rw [min_eq_right he]
    exact ⟨hs.1,hs.2.of_length_versions_le (SI.Front.length_versions_le hs.1.1 hn)⟩
  obtain ⟨a,b,c,he⟩ := counts h hn
  choose w r hw using fun (y : ↥(keys K V)) (k : Fin K) => actions (V := V) h hd y.val k
  exact ⟨⟨fun p => decide ((p.1.val,p.2.val) ∈ σ.seen),a,b,c,
    fun p => w p.1 p.2,fun p => r p.1 p.2⟩,fun _ _ => by simp,he,hw⟩

private theorem unique {r : List (Arrival ℕ ℕ)} {τ : State} {c : Code d K V S}
    (h : Tracks (ofTrace l) σ) (hn : NamesBelow S K V l) (he : Encodes c σ)
    (h' : Tracks (ofTrace r) τ) (hn' : NamesBelow S K V r) (he' : Encodes c τ) :
    σ = τ := by
  have eq {α β : Type} {A : Finset α} {B : Finset β} {p q : Finset (α × β)}
      (hp : p ⊆ A ×ˢ B) (hq : q ⊆ A ×ˢ B)
      (e : ∀ x : ↥A, ∀ y : ↥B, (x.val,y.val) ∈ p ↔ (x.val,y.val) ∈ q) : p = q := by
    apply Subset.antisymm
    · rintro ⟨x,y⟩ hx
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hp hx)
      exact (e ⟨x,h₁⟩ ⟨y,h₂⟩).mp hx
    · rintro ⟨x,y⟩ hx
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hq hx)
      exact (e ⟨x,h₁⟩ ⟨y,h₂⟩).mpr hx
  obtain ⟨hs,hw,hp,ho,hu⟩ := (fits h hn).1
  obtain ⟨hs',hw',hp',ho',hu'⟩ := (fits h' hn').1
  have pair (x y : ↥(keys K V)) :
      ((x.val,y.val) ∈ σ.same ↔ (x.val,y.val) ∈ τ.same) ∧
      ((x.val,y.val) ∈ σ.update ↔ (x.val,y.val) ∈ τ.update) := by
    obtain ⟨hk,hv⟩ := mem_product.mp x.property
    let k : Fin K := ⟨_,mem_range.mp hk⟩
    let v : Fin V := ⟨_,mem_range.mp hv⟩
    exact ⟨(he.2.2 y k v).1.trans (he'.2.2 y k v).1.symm,
      (he.2.2 y k v).2.trans (he'.2.2 y k v).2.symm⟩
  have e₁ := eq hs hs' fun s x =>
    (he.1 ⟨_,mem_range.mp s.property⟩ x).trans (he'.1 ⟨_,mem_range.mp s.property⟩ x).symm
  have e₂ := eq hw hw' fun x y => (pair x y).1
  have e₃ := eq hp hp' fun x y => (he.2.1 x y).1.trans (he'.2.1 x y).1.symm
  have e₄ := eq ho ho' fun x y => (he.2.1 x y).2.trans (he'.2.1 x y).2.symm
  have e₅ := eq hu hu' fun x y => (pair x y).2
  cases σ
  cases τ
  exact State.mk.injEq .. |>.mpr ⟨e₁,e₂,e₃,e₄,e₅⟩

/-- One flag and three counts per session and version. For each version and key,
store one write value and up to `min d V` read values. Each value can be absent. -/
def compactBits (d K V S : ℕ) :=
  S*(K*V) + 3*(S*(K*V))*Nat.clog 2 (K*V+2) + (1+min d V)*(K*V*K)*Nat.clog 2 (V+1)

private theorem card_code (d K V S : ℕ) :
    Fintype.card (Code (min d V) K V S) ≤ 2 ^ compactBits d K V S := by
  have pow (n m : ℕ) : n ^ m ≤ 2 ^ (m * Nat.clog 2 n) := by
    rw [Nat.mul_comm m, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  simp only [Code,Count,keys,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_option,Fintype.card_coe,card_product,card_range,
    ← Nat.pow_mul]
  rw [compactBits,Nat.pow_add,Nat.pow_add]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
    (pow (K*V+2) _)) (pow (V+1) _))
  rw [Nat.add_mul,Nat.pow_add,show 3*(S*(K*V)) = S*(K*V)+(S*(K*V)+S*(K*V)) by omega]
  simp only [Nat.pow_add,Nat.mul_assoc]

/-- On all inputs in `stale d` with `NamesBelow S K V`, the tables of the checker
have a code of `compactBits d K V S` bits, for every depth and all name limits. -/
theorem usesBits_compact (I : Level) (d K V S : ℕ) :
    (checker I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (compactBits d K V S) := by
  classical
  have size := card_code d K V S
  rw [← Fintype.card_fin (2 ^ _)] at size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let has (σ : State) := ∃ c : Code (min d V) K V S, Encodes c σ
  let enc (σ : State) : Fin (2 ^ compactBits d K V S) :=
    if he : has σ then e he.choose else ⟨0,Nat.two_pow_pos _⟩
  refine ⟨enc,fun l r hl hr he => ?_⟩
  have h₁ : has ((checker I).run l) := exists_code (tracks_run I l) hl.1 hl.2
  have h₂ : has ((checker I).run r) := exists_code (tracks_run I r) hr.1 hr.2
  simp only [enc,dite_eq_left h₁,dite_eq_left h₂] at he
  exact unique (tracks_run I l) hl.2 h₁.choose_spec (tracks_run I r) hr.2
    ((e.injective he).symm ▸ h₂.choose_spec)

/-- The smaller bit bound from the two codes for the same checker. -/
def upper (d K V S : ℕ) := min (bits K V S) (compactBits d K V S)

/-- At every depth, on `stale d` with `NamesBelow S K V`, the checker has an
injective code of `upper d K V S` bits. -/
theorem usesBits_upper (I : Level) (d K V S : ℕ) :
    (checker I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (upper d K V S) := by
  unfold upper
  rcases le_total (bits K V S) (compactBits d K V S) with h | h
  · rw [min_eq_left h]
    exact usesBits I d K V S
  · rw [min_eq_right h]
    exact usesBits_compact I d K V S

end IsolationMonitoring.Optimal.Blind
