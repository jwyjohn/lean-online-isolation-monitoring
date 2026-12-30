module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Correct
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowCorrect
public import Mathlib.Logic.Function.Basic

/-!
# Replace values by lags in the five tables

`Lag.checker d I` keeps the values of only the last `d` versions of each key.
The tables use the key and the lag of each version, even after the version leaves
the window. Each arrival increments old lags once for every distinct key in its
last writes. Two writes to one key count once because the step uses
`writeKeys.toFinset`.

On `stale d`, the tables are an injective renaming of those of `Blind.checker I`.
The renaming preserves keys. The rank test therefore gives the same verdict.
`monitors` proves correctness for SI and SER at every depth.
For two inputs with the same sequence of last write sets, `same_writes`
recovers equality of the original tables from equality of the lag states.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind.Lag

open Finset History Staleness
open CC.Window (Cell Recent slide mem_slide)

/-- Apply `f` to the versions in all five tables. -/
def rename (σ : State) (f : Version → Version) : State :=
  ⟨σ.seen.image (Prod.map id f),σ.same.image (Prod.map f f),σ.prior.image (Prod.map f f),
    σ.observed.image (Prod.map f f),σ.update.image (Prod.map f f)⟩

/-- Increment the lag of each old version of a key in `W`. -/
def shift (W : Finset ℕ) (x : Version) : Version :=
  (x.1,if x.1 ∈ W then x.2+1 else x.2)

/-- Look up the external reads of `T` in the window and return their keys and lags. -/
def reads (C : Finset Cell) (T : Txn ℕ ℕ) : Finset Version :=
  (C.filter fun p => p.1 ∈ T.extReads).image fun p => (p.1.1,p.2)

/-- Add the pairs for session `s`, read versions `R` and written versions `W`. -/
def record (σ : State) (s : ℕ) (R W : Finset Version) : State :=
  let P := σ.past s ∪ R
  ⟨σ.seen ∪ ({s} ×ˢ (R ∪ W)), σ.same ∪ (W ×ˢ W), σ.prior ∪ (P ×ˢ W),
    σ.observed ∪ (P ×ˢ R), σ.update ∪ (R ×ˢ W)⟩

/-- Update the tables for session `s`, reads `R` at their old lags and written keys `W`. -/
def advance (σ : State) (s : ℕ) (R : Finset Version) (W : Finset ℕ) : State :=
  record (rename σ (shift W)) s (R.image (shift W)) (W.image fun k => (k,0))

/-- Keep a window of depth `d` and the five tables with lags in place of values.
Test the tables for SER if `I = .ser`, and for SI otherwise. -/
def checker (d : ℕ) (I : Level) : OnlineChecker ℕ ℕ where
  State := Finset Cell × State
  init := (∅, State.empty)
  step p a := (slide d p.1 a.txn,advance p.2 a.sid (reads p.1 a.txn) a.txn.writeKeys.toFinset)
  verdict p := p.2.accepts I

/-- Equality of the window and the five tables decides equality of checker states. -/
instance (d : ℕ) (I : Level) : DecidableEq (checker d I).State :=
  inferInstanceAs (DecidableEq (Finset Cell × State))

variable {σ : State} {f g : Version → Version} {I : Level} {d : ℕ}
  {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {C : Finset Cell}

private theorem past (σ : State) (f : Version → Version) (s : ℕ) :
    (rename σ f).past s = (σ.past s).image f := by
  have h (τ : State) (x : Version) : x ∈ τ.past s ↔ (s,x) ∈ τ.seen := by
    simp [State.past]
  ext x
  simp [h,rename,Prod.map]

private theorem rename_step (σ : State) (f : Version → Version) (a : Arrival ℕ ℕ) :
    rename (σ.step a) f = record (rename σ f) a.sid (a.txn.extReads.toFinset.image f)
      (a.txn.writes.image f) := by
  simp only [record,past]
  simp only [State.step,rename,image_union,prodMap_image_product,image_id]

private theorem rename_run (I : Level)
    (h : ∀ a ∈ l, ∀ x ∈ touched a.txn, f x = g x) :
    rename ((Blind.checker I).run l) f = rename ((Blind.checker I).run l) g := by
  induction l using List.reverseRecOn with
  | nil =>
    change rename State.empty f = rename State.empty g
    simp [rename,State.empty]
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat]
    let τ : State := (Blind.checker I).run l
    change rename (τ.step a) f = rename (τ.step a) g
    have eq : rename τ f = rename τ g := ih (fun b hb => h b (List.mem_append_left _ hb))
    rw [rename_step,rename_step,eq]
    have ha := h a (by simp)
    rw [image_congr (s := a.txn.extReads.toFinset) (f := f) (g := g)
      (fun x hx => ha x (mem_union_left _ hx)),
      image_congr (s := a.txn.writes) (f := f) (g := g)
        (fun x hx => ha x (mem_union_right _ hx))]

private theorem shift_inj (W : Finset ℕ) : Function.Injective (shift W) := by
  rintro ⟨k,x⟩ ⟨j,y⟩ he
  simp only [shift,Prod.mk.injEq] at he
  obtain ⟨rfl,h⟩ := he
  split at h <;> simp_all

private theorem write_image (T : Txn ℕ ℕ) :
    T.writes.image Prod.fst = T.writeKeys.toFinset := by
  ext k
  rw [List.mem_toFinset]
  change _ ↔ T.Writes k
  rw [← Txn.lastWrite_isSome]
  simp [mem_image,Txn.mem_writes,Option.isSome_iff_exists]

private theorem read_image (hc : Recent d l C)
    (hf : ∀ x i, (x,i) ∈ C → f x = (x.1,i)) (hl : Admissible.stale d (l ++ [a])) :
    reads C a.txn = a.txn.extReads.toFinset.image f := by
  ext y
  rw [reads,mem_image,mem_image]
  constructor
  · rintro ⟨⟨x,i⟩,hm,rfl⟩
    obtain ⟨hi,hr⟩ := mem_filter.mp hm
    exact ⟨x,List.mem_toFinset.mpr hr,hf x i hi⟩
  · rintro ⟨x,hx,rfl⟩
    have hr := List.mem_toFinset.mp hx
    obtain ⟨⟨x,i⟩,hi,rfl⟩ := mem_image.mp (hc.mem.mpr ((fresh_concat.mp hl.2).2 x hr))
    exact ⟨(x,i),mem_filter.mpr ⟨hi,hr⟩,(hf x i hi).symm⟩

private def assign (T : Txn ℕ ℕ) (f : Version → Version) (x : Version) :=
  if x ∈ T.writes then (x.1,0) else shift T.writeKeys.toFinset (f x)

private theorem assign_key (T : Txn ℕ ℕ) (hk : ∀ x, (f x).1 = x.1) (x : Version) :
    (assign T f x).1 = x.1 := by
  unfold assign
  split <;> simp [shift,hk]

private theorem assign_inj (T : Txn ℕ ℕ) (hk : ∀ x, (f x).1 = x.1)
    (hi : Function.Injective f) : Function.Injective (assign T f) := by
  intro x y e
  have key : x.1 = y.1 := by rw [← assign_key T hk x,e,assign_key T hk]
  by_cases hx : x ∈ T.writes <;> by_cases hy : y ∈ T.writes
  · have h := Txn.mem_writes.mp hx
    rw [key,Txn.mem_writes.mp hy] at h
    exact Prod.ext key (Option.some.inj h.symm)
  · have hw := Txn.writes_of_lastWrite (Txn.mem_writes.mp hx)
    simp [assign,hx,hy,shift,hk,← key,hw] at e
  · have hw := Txn.writes_of_lastWrite (Txn.mem_writes.mp hy)
    simp [assign,hx,hy,shift,hk,key,hw] at e
  · simp only [assign,ite_eq_right hx,ite_eq_right hy] at e
    exact hi (shift_inj _ e)

private theorem old (hl : Admissible.stale d (l ++ [a])) {x : Version}
    (hx : x.2 ∈ versions l x.1) : x ∉ a.txn.writes := by
  obtain ⟨b,hb,hx⟩ := mem_versions.mp hx
  exact fun h => (differentiated_ofTrace_concat_iff.mp hl.1.1).2 b hb _ _ hx
    (Txn.mem_writes.mp h)

private theorem step (I : Level) (hc : Recent d l C)
    (hf : ∀ x i, (x,i) ∈ C → f x = (x.1,i)) (hl : Admissible.stale d (l ++ [a])) :
    advance (rename ((Blind.checker I).run l) f) a.sid (reads C a.txn)
      a.txn.writeKeys.toFinset =
    rename ((Blind.checker I).run (l ++ [a])) (assign a.txn f) := by
  let τ : State := (Blind.checker I).run l
  let g := shift a.txn.writeKeys.toFinset ∘ f
  have e (x : Version) (hx : x.2 ∈ versions l x.1) : assign a.txn f x = g x :=
    ite_eq_right (old hl hx)
  have h : rename τ (assign a.txn f) = rename τ g := by
    apply rename_run
    intro b hb x hx
    apply e
    apply mem_versions.mpr
    rcases mem_union.mp hx with hr | hw
    · exact readsResolved_ofTrace_iff.mp (fresh_concat.mp hl.2).1.readsResolved b hb x
        (List.mem_toFinset.mp hr)
    · exact ⟨b,hb,Txn.mem_writes.mp hw⟩
  have hr : a.txn.extReads.toFinset.image (assign a.txn f) = a.txn.extReads.toFinset.image g :=
    image_congr fun x hx => e x
      (List.mem_of_mem_take ((fresh_concat.mp hl.2).2 x (List.mem_toFinset.mp hx)))
  have hw : a.txn.writes.image (assign a.txn f) =
      a.txn.writeKeys.toFinset.image (fun k => (k,0)) := by
    rw [← write_image,image_image]
    exact image_congr fun x hx => ite_eq_left hx
  rw [OnlineChecker.run_concat]
  change advance (rename τ f) _ _ _ = rename (τ.step a) _
  rw [rename_step,h,hr,hw,advance,read_image hc hf hl,image_image]
  simp only [rename,image_image]
  rfl

private def names (w : List (Finset Version)) : Version → Version :=
  w.foldl (fun f W x => if x ∈ W then (x.1,0) else shift (W.image Prod.fst) (f x)) id

private theorem assignment (I : Level) (hl : Admissible.stale d l) :
    let p : Finset Cell × State := (checker d I).run l
    Recent d l p.1 ∧ ∃ f : Version → Version, Function.Injective f ∧
      (∀ x, (f x).1 = x.1) ∧ (∀ x i, (x,i) ∈ p.1 → f x = (x.1,i)) ∧
      p.2 = rename ((Blind.checker I).run l) f ∧ f = names (l.map fun a => a.txn.writes) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨?_,id,Function.injective_id,fun _ => rfl,?_,?_,rfl⟩
    · change Recent d [] ∅
      simp [Recent,versions]
    · intro x i
      exact fun h => (notMem_empty _ h).elim
    · change State.empty = rename State.empty id
      simp [State.empty,rename]
  | append_singleton l a ih =>
    obtain ⟨hc,f,hi,hk,hf,he,hn⟩ := ih (hl.of_prefix (List.prefix_append _ _))
    rw [OnlineChecker.run_concat]
    refine ⟨hc.slide a,assign a.txn f,assign_inj _ hk hi,assign_key _ hk,?_,?_,?_⟩
    · intro x i h
      rcases (mem_slide.mp h).2 with ⟨j,hj,rfl⟩ | ⟨hw,rfl⟩
      · have hx := old hl (List.mem_of_getElem? ((hc x j).mp hj).2)
        simp [assign,hx,hf x j hj,shift,Txn.Writes]
      · exact ite_eq_left hw
    · exact (congrArg (fun σ => advance σ a.sid _ _) he).trans (step I hc hf hl)
    · rw [hn,List.map_append]
      funext x
      simp [names,assign,write_image]

/-- After any input in `stale d`, the window has exactly the versions of lag below `d`.
An injection that preserves keys gives their lags and renames the five tables
of `Blind.checker I` to those of `Lag.checker d I`. -/
theorem run_spec (I : Level) (hl : Admissible.stale d l) :
    let p : Finset Cell × State := (checker d I).run l
    Recent d l p.1 ∧ ∃ f : Version → Version, Function.Injective f ∧
      (∀ x, (f x).1 = x.1) ∧ (∀ x i, (x,i) ∈ p.1 → f x = (x.1,i)) ∧
      p.2 = rename ((Blind.checker I).run l) f := by
  obtain ⟨hc,f,hi,hk,hf,he,_⟩ := assignment I hl
  exact ⟨hc,f,hi,hk,hf,he⟩

/-- For any level parameter, let two inputs in `stale d` have the same sequence of
sets of last writes. Equal lag states then imply equal states with values. -/
theorem same_writes {r : List (Arrival ℕ ℕ)} (hl : Admissible.stale d l)
    (hr : Admissible.stale d r)
    (hw : l.map (fun a => a.txn.writes) = r.map (fun a => a.txn.writes))
    (he : (checker d I).run l = (checker d I).run r) :
    (Blind.checker I).run l = (Blind.checker I).run r := by
  obtain ⟨_,f,hi,_,_,ha,hf⟩ := assignment I hl
  obtain ⟨_,g,_,_,_,hb,hg⟩ := assignment I hr
  have eq : f = g := by rw [hf,hg,hw]
  rw [← eq] at hb
  have h := ha.symm.trans ((congrArg Prod.snd he).trans hb)
  have p := image_injective (Prod.map_injective.mpr ⟨hi,hi⟩)
  have q := image_injective (Prod.map_injective.mpr ⟨Function.injective_id (α := ℕ),hi⟩)
  change (_ : State) = (_ : State)
  cases h₁ : ((Blind.checker I).run l : State)
  cases h₂ : ((Blind.checker I).run r : State)
  rw [h₁,h₂] at h
  simp only [rename,State.mk.injEq,p.eq_iff,q.eq_iff] at h
  exact State.mk.injEq .. |>.mpr h

private theorem domain (σ : State) (f : Version → Version) :
    (rename σ f).domain = σ.domain.image f := by
  simp only [State.domain,rename,image_image]
  rfl

private theorem valid (hi : Function.Injective f) (hk : ∀ x, (f x).1 = x.1)
    (r : Version → ℕ) :
    (rename σ f).Valid I r ↔ σ.Valid I (r ∘ f) := by
  have same (x y : Version) : (f x,f y) ∈ (rename σ f).same ↔ (x,y) ∈ σ.same := by
    simp [rename,mem_image,Prod.map,hi.eq_iff]
  simp only [State.Valid,domain,forall_mem_image,exists_mem_image,same,Function.comp_apply]
  simp only [rename,forall_mem_image,Prod.map,hk]

private theorem accepts (hi : Function.Injective f) (hk : ∀ x, (f x).1 = x.1)
    (h : σ.accepts I = true) : (rename σ f).accepts I = true := by
  obtain ⟨r,hr,hb,hz⟩ := State.bounded_of_accepts h
  let u := Function.extend f r (fun _ => 0)
  have e : u ∘ f = r := funext fun x => hi.extend_apply r (fun _ => 0) x
  refine State.accepts_of_valid ((valid hi hk u).mpr (e.symm ▸ hr)) ?_ ?_
  · rw [domain,card_image_of_injective _ hi]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hi.extend_apply r (fun _ => 0) x).trans_lt (hb x hx)
  · rw [domain]
    intro y hy
    by_cases h : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := h
      exact (hi.extend_apply r (fun _ => 0) x).trans (hz x (fun hx => hy (mem_image_of_mem f hx)))
    · exact Function.extend_apply' _ _ _ h

/-- At every depth `d`, the checker with lag tables monitors SI or SER on all of
`Admissible.stale d`. The name limits and the number of arrivals are unrestricted. -/
theorem monitors (hi : .si ≤ I) (d : ℕ) :
    (checker d I).Monitors I (Admissible.stale d) := by
  intro l hl
  obtain ⟨_,f,hf,hk,_,he⟩ := run_spec I hl
  let p : Finset Cell × State := (checker d I).run l
  let τ : State := (Blind.checker I).run l
  change p.2.accepts I = true ↔ _
  change p.2 = rename τ f at he
  rw [he]
  constructor
  · intro h
    obtain ⟨r,hr⟩ := State.valid_of_accepts h
    exact sat_of_valid hi hl.1 (tracks_run I l) ((valid hf hk r).mp hr)
  · exact fun h => accepts hf hk ((Blind.monitors hi d l hl).mpr h)

end IsolationMonitoring.Optimal.Blind.Lag
