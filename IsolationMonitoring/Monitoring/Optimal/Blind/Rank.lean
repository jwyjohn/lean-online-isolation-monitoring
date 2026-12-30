module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Tables
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyReads
public import IsolationMonitoring.Isolation.Hierarchy

/-!
# From a commit order to the ranks of versions

The rank of a version counts all versions whose writers precede its writer.
Each rank is below the number of written versions. On differentiated histories
with resolved external reads, a commit order for SI or SER gives an assignment that
passes all four tests. Thus the search accepts each such history.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open History Relation
open CC.ManyKeys (Writer writer_unique)

variable {H : History ℕ ℕ} {σ : State} {x y z : Version} {t u v : TxnId}
  {I : Level} {co : TxnId → TxnId → Prop} {f : Version → ℕ}

/-- Each version with a writer occurs in the domain of a state that tracks the history. -/
theorem Tracks.mem (h : Tracks H σ) (hx : Writer H x u) : x ∈ σ.domain :=
  h.domain.mpr ⟨u, mem_of_writer? hx, Txn.mem_writes.mpr (lastWrite_of_writer? hx)⟩

/-- If the tables track a history, each version in the domain has a writer in it. -/
theorem Tracks.writer (h : Tracks H σ) (hx : x ∈ σ.domain) :
    ∃ u, Writer H x u := by
  obtain ⟨u,hu,hw⟩ := h.domain.mp hx
  cases e : H.writer? x.1 x.2 with
  | some v => exact ⟨v,e⟩
  | none => exact (writer?_eq_none_iff.mp e u hu (Txn.mem_writes.mp hw)).elim

/-- On a differentiated history with tables that track it, the first table of
version pairs tests equality of the two writers. -/
theorem Tracks.same_iff (h : Tracks H σ) (hd : H.Differentiated)
    (hx : Writer H x u) (hy : Writer H y v) : (x,y) ∈ σ.same ↔ u = v := by
  rw [h.same]
  constructor
  · rintro ⟨t,ht,ha,hb⟩
    have e := writer_unique hx ((writer?_eq_some_iff hd).mpr ⟨ht,Txn.mem_writes.mp ha⟩)
    exact e.trans (writer_unique ((writer?_eq_some_iff hd).mpr
      ⟨ht,Txn.mem_writes.mp hb⟩) hy)
  · rintro rfl
    exact ⟨u,mem_of_writer? hx,Txn.mem_writes.mpr (lastWrite_of_writer? hx),
      Txn.mem_writes.mpr (lastWrite_of_writer? hy)⟩

private theorem ranks (h : Tracks H σ) [IsStrictTotalOrder TxnId co] :
    ∃ f : Version → ℕ, (∀ x ∈ σ.domain, f x < σ.domain.card) ∧
      (∀ x ∉ σ.domain, f x = 0) ∧
      ∀ {x y u v}, Writer H x u → Writer H y v → (f x < f y ↔ co u v) := by
  classical
  let lower (x : Version) := σ.domain.filter fun y =>
    ∃ u v, Writer H y u ∧ Writer H x v ∧ co u v
  have mem {x y : Version} {u v : TxnId} (hx : Writer H x u) (hy : Writer H y v) :
      x ∈ lower y ↔ co u v := by
    unfold lower
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,a,b,ha,hb,hab⟩
      rwa [writer_unique hx ha,writer_unique hy hb]
    · exact fun e => ⟨h.mem hx,u,v,hx,hy,e⟩
  have lt {a b : Version} {p q : TxnId} (ha : Writer H a p) (hb : Writer H b q)
      (hpq : co p q) : (lower a).card < (lower b).card := by
    apply Finset.card_lt_card
    refine ⟨?_,fun hh => Std.Irrefl.irrefl (r := co) p
      ((mem ha ha).mp (hh ((mem ha hb).mpr hpq)))⟩
    intro z hz
    obtain ⟨w,hw⟩ := h.writer (Finset.mem_filter.mp hz).1
    exact (mem hw hb).mpr (IsTrans.trans _ _ _ ((mem hw ha).mp hz) hpq)
  refine ⟨fun x => (lower x).card, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u,hu⟩ := h.writer hx
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _,fun hh =>
      Std.Irrefl.irrefl (r := co) u ((mem hu hu).mp (hh hx))⟩
  · intro x hx
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨_,_,_,_,hw,_⟩ := Finset.mem_filter.mp hy
    exact hx (h.mem hw)
  · intro x y u v hx hy
    refine ⟨fun hlt => ?_, lt hx hy⟩
    by_contra hn
    have e := Std.Trichotomous.trichotomous (r := co) u v hn
      (fun hv => (lt hy hx hv).not_ge hlt.le)
    subst v
    have he : lower x = lower y := by
      ext z
      by_cases hz : z ∈ σ.domain
      · obtain ⟨a,ha⟩ := h.writer hz
        rw [mem ha hx,mem ha hy]
      · simp [lower,hz]
    exact hlt.ne (congrArg Finset.card he)

private theorem source_path (hd : H.Differentiated) (hr : H.ReadsResolved)
    (hc : IsCommitOrder I H.toAbs co) (ht : t ∈ H) (hx : x ∈ sources H t) :
    ∃ u a, Writer H x u ∧ ReflTransGen co u a ∧ H.toAbs.rel a t := by
  have read {a : TxnId} (ha : a ∈ H) (he : x ∈ (H.txn a).extReads) :
      ∃ u, Writer H x u ∧ H.toAbs.rel u a := by
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (hr a (mem_ids.mpr ha) x he)
    have hw : H.toAbs.wrK x.1 u a := mem_toAbs_reads.mpr ⟨x.2,he,hu⟩
    exact ⟨u,hu,.inr hw.wr⟩
  rcases mem_sources.mp hx with ⟨a,ha,he⟩ | he
  · rcases Finset.mem_union.mp he with h | h
    · obtain ⟨u,hu,hua⟩ := read ha.mem_left (List.mem_toFinset.mp h)
      exact ⟨u,a,hu,.single (hc.rel_le _ _ hua),.inl ha⟩
    · exact ⟨a,a,(writer?_eq_some_iff hd).mpr ⟨ha.mem_left,Txn.mem_writes.mp h⟩,
        .refl,.inl ha⟩
  · obtain ⟨u,hu,hu'⟩ := read ht he
    exact ⟨u,u,hu,.refl,hu'⟩

/-- Let a state track a differentiated history in which all external reads have writers.
If the history satisfies SI or SER, the corresponding search accepts. -/
theorem accepts_of_sat (hi : .si ≤ I) (h : Tracks H σ) (hd : H.Differentiated)
    (hr : H.ReadsResolved) (hs : H ⊨ I) : σ.accepts I = true := by
  obtain ⟨co,hc⟩ := hs
  have := hc.strictTotal
  obtain ⟨f,hb,hz,lt⟩ := ranks (co := co) h
  have le {x y : Version} {u v : TxnId} (hx : Writer H x u) (hy : Writer H y v)
      (he : f x ≤ f y) : ReflTransGen co u v := by
    by_cases huv : co u v
    · exact .single huv
    have e := Std.Trichotomous.trichotomous (r := co) u v huv
      (fun hvu => he.not_gt ((lt hy hx).mpr hvu))
    exact e ▸ ReflTransGen.refl
  have limit {J : Level} (hj : IsCommitOrder J H.toAbs co) {t v : TxnId} {x z : Version}
      (ht : t ∈ H) (hx : x ∈ (H.txn t).extReads) (hv : Writer H z v)
      (hk : z.1 = x.1) (hp : ∀ j, J.premise H.toAbs co v t j) : f z ≤ f x := by
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (hr t (mem_ids.mpr ht) x hx)
    have hm : H.toAbs.wrK x.1 u t := mem_toAbs_reads.mpr ⟨x.2,hx,hu⟩
    obtain ⟨j,hj'⟩ := List.getElem?_of_mem hm
    have hw : H.toAbs.Writes v x.1 := hk ▸ Txn.writes_of_lastWrite (lastWrite_of_writer? hv)
    by_contra! hh
    have huv := (lt (x := x) hu hv).mp hh
    have hn : v ≠ u := fun e => Std.Irrefl.irrefl (r := co) u (e ▸ huv)
    exact hh.not_ge ((lt hv hu).mpr (hj.ax _ _ _ _ _ hj' hn hw (hp j))).le
  refine State.accepts_of_valid ⟨?_,?_,?_,?_⟩ hb hz
  · intro x hx y hy
    obtain ⟨u,hu⟩ := h.writer hx
    obtain ⟨v,hv⟩ := h.writer hy
    rw [h.same_iff hd hu hv, le_antisymm_iff, ← not_lt, ← not_lt, lt hu hv, lt hv hu]
    exact ⟨fun e => Std.Trichotomous.trichotomous (r := co) _ _ e.2 e.1,
      fun e => by subst v; exact ⟨Std.Irrefl.irrefl _,Std.Irrefl.irrefl _⟩⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨t,ht,hx,hy⟩ := (h.prior x y).mp hp
    obtain ⟨u,a,hu,ha,he⟩ := source_path hd hr hc ht hx
    have hy' : Writer H y t := (writer?_eq_some_iff hd).mpr ⟨ht,Txn.mem_writes.mp hy⟩
    apply (lt hu hy').mpr
    have : TransGen co u t := .tail' ha (hc.rel_le _ _ he)
    rwa [transGen_eq_self] at this
  · rintro ⟨x,y⟩ hp z hm hk he
    obtain ⟨t,ht,hx,hy⟩ := (h.observed x y).mp hp
    obtain ⟨u,a,hu,ha,ha'⟩ := source_path hd hr hc ht hx
    obtain ⟨v,hv⟩ := h.writer hm
    exact limit (hc.mono hi) ht hy hv hk
      (fun _ => .inl ⟨a,(le hv hu he).trans ha,ha'⟩)
  · rintro ⟨x,w⟩ hp z hm hk he
    obtain ⟨t,ht,hx,hw⟩ := (h.update x w).mp hp
    obtain ⟨v,hv⟩ := h.writer hm
    have hw' : Writer H w t := (writer?_eq_some_iff hd).mpr ⟨ht,Txn.mem_writes.mp hw⟩
    split at he
    · subst I
      exact limit hc ht hx hv hk (fun _ => (lt hv hw').mp he)
    · obtain ⟨y,hy,hy',hle,hlt⟩ := he
      obtain ⟨u,hu⟩ := h.writer hy
      have hu' : H.toAbs.Writes u w.1 := by
        rw [← show y.1 = w.1 from hy']
        exact Txn.writes_of_lastWrite (lastWrite_of_writer? hu)
      exact limit (hc.mono hi) ht hx hv hk (fun _ => .inr
        ⟨u,w.1,le hv hu hle,(lt hu hw').mp hlt,hu',Txn.writes_of_lastWrite
          (Txn.mem_writes.mp hw)⟩)

end IsolationMonitoring.Optimal.Blind
