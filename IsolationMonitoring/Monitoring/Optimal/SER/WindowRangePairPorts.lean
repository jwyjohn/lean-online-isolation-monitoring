module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountGraph
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowSize
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCode

/-!
# SER ports and the roles of the expanded input

Each retained writer port has a key and a lag. Each reader port of a newest
version has a key. A session keeps its number. On accepted inputs with no
blind overwrite and staleness at most two, these labels identify the path
tests of the SI front checker on the expansion. A reader of the newest
version has a second read. Its first transaction precedes this second read.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window.Pair

open History Staleness Relation Admissible
open SI.Front (Role Writer Group graph)

variable {l : List (Arrival ℕ ℕ)} {σ : State} {c : Core} {x y : TxnId}
  {u v i : ℕ} {r : Role ℕ} {q : Src}

/-- Name a session by its number, a writer by each of its stored lags on its key,
and a reader group by its key when the version has lag zero. -/
def labels (σ : State) : Src → Finset (Role ℕ)
  | .sess s => {.last s}
  | .ver t => (σ.slots.filter fun p => p.1 = t).image fun p => .version t.1 p.2
  | .rg t => if (t,0) ∈ σ.slots then {.readers t.1} else ∅

private theorem version_label :
    r ∈ labels σ (.ver (u,v)) ↔ ∃ i, ((u,v),i) ∈ σ.slots ∧ Role.version u i = r := by
  rw [labels,Finset.mem_image]
  constructor
  · rintro ⟨⟨x,i⟩,hp,he⟩
    obtain ⟨hs,rfl⟩ := Finset.mem_filter.mp hp
    exact ⟨i,hs,he⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,Finset.mem_filter.mpr ⟨hi,rfl⟩,rfl⟩

private theorem slot_writer (hl : updateStale 2 l) (h : Inv 2 l σ c)
    (hv : ((u,v),i) ∈ σ.slots) :
    ∃ t, (ofTrace l).writer? u v = some t ∧ Writer (expand l) u i (first t) := by
  have he : (versions l u)[i]? = some v := ((h.slots _ _).mp hv).2
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp
    (writer?_ofTrace_isSome_iff.mpr (mem_versions.mp (List.mem_of_getElem? he)))
  exact ⟨t,ht,v,by rwa [versions_expand],writer_first hl ht⟩

private theorem first_path (hl : updateStale 2 l) (h : Inv 2 l σ c) (hy : y ∈ ofTrace l) :
    ReflTransGen (graph (expand l)) (first x) (first y) ↔
      ReflTransGen (ofTrace l).toAbs.serGraph x y := by
  simpa only [base_first] using path_expand_iff (x := x) hl h.chains.noFork (mem_first.mpr hy)

private theorem readers (hl : updateStale 2 l) (h : Inv 2 l σ c)
    (hv : ((u,v),0) ∈ σ.slots) :
    _root_.IsolationMonitoring.Reach (graph (expand l)) (first x)
        (Group (expand l) (.readers u)) ↔
      _root_.IsolationMonitoring.Reach (ofTrace l).toAbs.serGraph x
        (Source (ofTrace l) (.rg (u,v))) := by
  obtain ⟨w,hw,hw'⟩ := slot_writer hl h hv
  have hn : ¬ ∃ t, Target (ofTrace l) (u,v) t :=
    fun e => Nat.lt_irrefl 0 ((h.closed hv).mp ((h.model.closed _).mpr e))
  constructor
  · rintro ⟨p,hp,hg | ⟨a,t,ha,hr,he⟩⟩
    · obtain rfl := hg.unique hw'
      exact ⟨w,(first_path hl h (mem_of_writer? hw)).mp hp,hn,Or.inl hw⟩
    · obtain rfl := ha.unique hw'
      obtain ⟨b,hb,hb'⟩ := mem_toAbs_reads.mp hr
      obtain rfl : b = v := Option.some.inj ((lastWrite_of_writer? hb').symm.trans
        (lastWrite_of_writer? (writer_first hl hw)))
      have ht := (mem_of_rel he).2
      refine ⟨base t,(path_expand_iff hl h.chains.noFork ht).mp (hp.tail (Or.inl he)),
        hn,Or.inr ⟨Option.isSome_iff_exists.mpr ⟨_,hw⟩,?_⟩⟩
      rcases cases_pair t with et | et
      · rw [et,txn_first] at hb
        exact hb
      · rw [et,txn_second,repeat_mem] at hb
        exact hb.1
  · rintro ⟨t,hp,_,ht | ht⟩
    · obtain rfl : w = t := Option.some.inj (hw.symm.trans ht)
      exact ⟨_,(first_path hl h (mem_of_writer? hw)).mpr hp,Or.inl hw'⟩
    · have hm := ht.mem
      refine ⟨_,(first_path hl h hm).mpr hp,Or.inr ⟨_,second t,hw',?_,
        Or.inl ⟨rfl,Nat.lt_succ_self _,mem_second.mpr hm⟩⟩⟩
      apply mem_toAbs_reads.mpr
      rw [txn_second]
      exact ⟨v,repeat_mem.mpr ⟨ht.2,fun he => hn ⟨t,ht,he⟩⟩,writer_first hl hw⟩

/-- Assume `updateStale 2 l` and the SER window invariant. A label of a port
is valid and the port is active. For each transaction, an SI path from its first
copy to the label exists exactly when a SER path to the port exists. -/
theorem label_spec (hl : updateStale 2 l) (h : Inv 2 l σ c) (hr : r ∈ labels σ q) :
    r.valid 2 = true ∧ active σ.live q = true ∧
    (_root_.IsolationMonitoring.Reach (graph (expand l)) (first x) (Group (expand l) r) ↔
      _root_.IsolationMonitoring.Reach (ofTrace l).toAbs.serGraph x
        (Source (ofTrace l) q)) := by
  cases q with
  | sess s =>
    obtain rfl := Finset.mem_singleton.mp hr
    refine ⟨rfl,rfl,?_⟩
    constructor
    · rintro ⟨t,hp,ht,he⟩
      exact ⟨_,(path_expand_iff hl h.chains.noFork ht).mp hp,mem_base ht,he⟩
    · rintro ⟨t,hp,ht,he⟩
      exact ⟨_,(first_path hl h ht).mpr hp,mem_first.mpr ht,he⟩
  | ver t =>
    obtain ⟨u,v⟩ := t
    obtain ⟨i,hi,rfl⟩ := version_label.mp hr
    obtain ⟨w,hw,hw'⟩ := slot_writer hl h hi
    refine ⟨decide_eq_true ((h.slots _ _).mp hi).1,
      decide_eq_true (State.mem_live.mpr ⟨_,hi⟩),?_⟩
    constructor
    · rintro ⟨y,hp,hy⟩
      obtain rfl := Writer.unique hy hw'
      exact ⟨w,(first_path hl h (mem_of_writer? hw)).mp hp,hw⟩
    · rintro ⟨y,hp,hy⟩
      obtain rfl : w = y := Option.some.inj (hw.symm.trans hy)
      exact ⟨_,(first_path hl h (mem_of_writer? hw)).mpr hp,hw'⟩
  | rg t =>
    obtain ⟨u,v⟩ := t
    rw [labels] at hr
    split at hr
    · rename_i ht
      obtain rfl := Finset.mem_singleton.mp hr
      exact ⟨rfl,decide_eq_true (State.mem_live.mpr ⟨_,ht⟩),readers hl h ht⟩
    · exact (Finset.notMem_empty _ hr).elim

/-- Under the invariant at depth two, each valid role with a member in the
expansion is the label of a port. -/
theorem exists_label (h : Inv 2 l σ c) (hr : r.valid 2 = true) (hg : Group (expand l) r y) :
    ∃ q, r ∈ labels σ q := by
  cases r with
  | last s => exact ⟨.sess s,Finset.mem_singleton_self _⟩
  | version u i =>
    obtain ⟨v,hv,_⟩ := hg
    rw [versions_expand] at hv
    exact ⟨.ver (u,v),version_label.mpr
      ⟨i,(h.slots _ _).mpr ⟨of_decide_eq_true hr,hv⟩,rfl⟩⟩
  | readers u =>
    have hw : ∃ t, Writer (expand l) u 0 t := by
      rcases hg with ht | ⟨_,_,ht,_⟩ <;> exact ⟨_,ht⟩
    obtain ⟨_,v,hv,_⟩ := hw
    rw [versions_expand] at hv
    have ht : ((u,v),0) ∈ σ.slots := (h.slots _ _).mpr ⟨by decide,hv⟩
    exact ⟨.rg (u,v),by simp [labels,ht]⟩

end IsolationMonitoring.Optimal.SER.Window.Pair
