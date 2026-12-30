module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSend

/-!
# Reader choices on chains of target writes

Each of `m` sessions writes a source and then `q` targets in order.
It sends a signal after each target. Each of the next `n` sessions chooses
a prefix of the signals of each writer. The target of writer `i` at step `j`
uses key `2*m+i+j` and value `j`. Thus the writers can share target keys.

`record` gives the marks in the reader rows after this input at depth two.
The number of values is independent of the number of writers. `period_spec`
permits a key offset and a round number after an earlier successful run.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Cuts

open History Staleness ManyKeys Tags

variable {m n q : ℕ}

/-- The number of signals selected for each writer and reader. -/
abbrev Choice (m n q : ℕ) := Fin m × Fin n → Fin (q+1)

/-- The key offset and the round number within a block. -/
abbrev Offset := ℕ × ℕ

/-- Writer `i` starts with the round number on key `i` plus the offset. -/
def startAt (r : Offset) (i : Fin m) : Version := (r.1+i.val,r.2)

/-- The target at `(i,j)` uses key `2*m+i+j` plus the offset and value `r.2*q+j`. -/
def point (r : Offset) (p : Fin m × Fin q) : Version :=
  (r.1+2*m+p.1.val+p.2.val,r.2*q+p.2.val)

/-- The signal at `(i,j)` uses key `m+i` plus the offset and value `r.2*q+j`. -/
def bell (r : Offset) (p : Fin m × Fin q) : Version := (r.1+m+p.1.val,r.2*q+p.2.val)

/-- Session `m+t` reads the signal of writer `i` at index `j` if `j < F (i,t)`. -/
def audience (F : Choice m n q) (p : Fin m × Fin q) :=
  ((List.finRange n).filter fun t => decide (p.2.val < (F (p.1,t)).val)).map fun t => m+t.val

/-- Writer `i` writes the target and then its signal. The selected sessions
read the signal before any other write. -/
def step (r : Offset) (F : Choice m n q) (p : Fin m × Fin q) :=
  writeAt p.1.val (point r p) :: send p.1.val (bell r p) (audience F p)

/-- All writer and position pairs in order of increasing position, with ties. -/
def stages (m q : ℕ) :=
  sortList (fun p b : Fin m × Fin q => p.2.val ≤ b.2.val) (Subsets.items m q)

/-- Sessions below `m` write their sources and then send signals to the next
`n` sessions in the order of `stages m q` at offset and round `r`. -/
def period (r : Offset) (F : Choice m n q) :=
  (List.finRange m).map (fun i => writeAt i.val (startAt r i)) ++
    (stages m q).flatMap (step r F)

/-- Run one period at key offset zero in round zero. -/
def input (F : Choice m n q) := period (0,0) F

/-- A session in the audience is a reader whose prefix contains this position. -/
theorem selected {F : Choice m n q} {p : Fin m × Fin q} {u : ℕ} :
    u ∈ audience F p ↔ ∃ t : Fin n, p.2.val < (F (p.1,t)).val ∧ m+t.val = u := by
  simp [audience]

/-- Reader `m+t` is in the audience exactly when its prefix contains this position. -/
theorem heard (F : Choice m n q) (p : Fin m × Fin q) (t : Fin n) :
    m+t.val ∈ audience F p ↔ p.2.val < (F (p.1,t)).val := by
  rw [selected]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain rfl : v = t := Fin.ext (Nat.add_left_cancel he)
    exact hv
  · exact fun h => ⟨t,h,rfl⟩

variable {r : Offset} {o : Graph} {l₀ : List (Arrival ℕ ℕ)}

/-- All source, target and signal versions of a period are absent.
Each earlier version of a signal key has its own key mark in the writer's session. -/
structure Ready (o : Graph) (r : Offset) (m q : ℕ) : Prop where
  /-- The sources are new. -/
  src : ∀ i : Fin m, startAt r i ∉ o.vers
  /-- The targets are new. -/
  dst : ∀ p : Fin m × Fin q, point r p ∉ o.vers
  /-- The signals are new. -/
  sig : ∀ p : Fin m × Fin q, bell r p ∉ o.vers
  /-- The session that sends a signal has all old versions of its key. -/
  old : ∀ (p : Fin m × Fin q) y, y ∈ o.vers → y.1 = (bell r p).1 → Has o p.1.val y y.1

private theorem init (h₀ : Good 2 l₀ o) (ho : Ready o r m q)
    (is : List (Fin m)) (hn : is.Nodup) :
    ∃ g, Good 2 (l₀ ++ is.map fun i => writeAt i.val (startAt r i)) g ∧ Keeps o g ∧
      (∀ x, x ∈ g.vers ↔ x ∈ o.vers ∨ ∃ i ∈ is, x = startAt r i) ∧
      ∀ u (i : Fin m) k, Has g u (startAt r i) k ↔
        i ∈ is ∧ u = i.val ∧ k = r.1+i.val := by
  induction is using List.reverseRecOn with
  | nil =>
    refine ⟨o,by simpa using h₀,Keeps.refl _,by simp,?_⟩
    intro u i k
    simp only [List.not_mem_nil,false_and,iff_false]
    exact fun ⟨_,_,e,_⟩ => ho.src i (h₀.live.inv.le_mem e).1
  | append_singleton is j ih =>
    obtain ⟨g,hg,kept,hv,ht⟩ := ih (List.nodup_append'.mp hn).1
    have hj := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have hf : startAt r j ∉ g.vers := by
      rw [hv,or_iff_right (ho.src j)]
      rintro ⟨i,hi,he⟩
      exact hj ((show i = j from Fin.ext (Nat.add_left_cancel (Prod.mk.inj he).1.symm)) ▸ hi)
    obtain ⟨p,hp,he,keep,hr⟩ := send_marks hg hf j.val [] (by simp)
    rw [List.map_append,List.map_singleton,← List.append_assoc]
    refine ⟨p,hp,kept.trans keep,?_,?_⟩
    · simp [he,hv,or_and_right,exists_or,or_left_comm,or_comm]
    intro u i k
    have hempty (a) : ¬ Has g j.val (startAt r i) a := by
      rw [ht]
      rintro ⟨hi,e,_⟩
      exact hj (Fin.ext e ▸ hi)
    have hno : ¬ Reaches g j.val (startAt r i) := fun ⟨a,ha⟩ => hempty a ha
    rw [hr,ht]
    simp only [hempty,hno,List.not_mem_nil,or_false,false_or,List.mem_append,List.mem_singleton]
    simp only [startAt,Prod.mk.injEq,eq_self,and_true,Nat.add_right_inj,Fin.val_inj]
    constructor
    · rintro (⟨hi,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> simp_all
    · rintro ⟨hi | rfl,rfl,rfl⟩
      · exact .inl ⟨hi,rfl,rfl⟩
      · exact .inr ⟨rfl,rfl,rfl⟩

private structure Rows (o : Graph) (r : Offset) (F : Choice m n q)
    (ps : List (Fin m × Fin q)) (g : Graph) : Prop where
  keep : Keeps o g
  vers : ∀ x, x ∈ g.vers ↔ x ∈ o.vers ∨ (∃ i : Fin m, x = startAt r i) ∨
    ∃ p ∈ ps, x = point r p ∨ x = bell r p
  own : ∀ p ∈ ps, Has g p.1.val (bell r p) (bell r p).1
  reach : ∀ i j : Fin m, Reaches g i.val (startAt r j) ↔ i = j
  target : ∀ (i j : Fin m) (a : Fin q),
    Has g i.val (startAt r j) (point r (j,a)).1 ↔ i = j ∧ (j,a) ∈ ps
  reader : ∀ (j : Fin m) (a : Fin q) (t : Fin n),
    Has g (m+t.val) (startAt r j) (point r (j,a)).1 ↔ (j,a) ∈ ps ∧ a.val < (F (j,t)).val

private theorem initial (h₀ : Good 2 l₀ o) (ho : Ready o r m q) (F : Choice m n q) :
    ∃ g, Good 2 (l₀ ++ (List.finRange m).map fun i => writeAt i.val (startAt r i)) g ∧
      Rows o r F [] g := by
  obtain ⟨g,hg,keep,hv,ht⟩ := init h₀ ho (List.finRange m) (List.nodup_finRange m)
  refine ⟨g,hg,keep,by simpa using hv,by simp,?_,?_,?_⟩
  · simp [Reaches,ht,Fin.ext_iff]
  · intro i j a
    simp [ht,point]
    omega
  · intro j a t
    simp [ht,point]
    omega

private theorem next {F : Choice m n q} {ps : List (Fin m × Fin q)} {g : Graph}
    {l : List (Arrival ℕ ℕ)} (hg : Good 2 l g) (h : Rows o r F ps g)
    (h₀ : Ready o r m q) (p : Fin m × Fin q)
    (hn : p ∉ ps) (ho : ∀ b ∈ ps, b.2.val ≤ p.2.val) :
    ∃ g', Good 2 (l ++ step r F p) g' ∧ Rows o r F (ps ++ [p]) g' := by
  have hp : point r p ∉ g.vers := by
    rw [h.vers,or_iff_right (h₀.dst p)]
    rintro (⟨i,e⟩ | ⟨b,hb,e | e⟩)
    · simp only [point,startAt,Prod.mk.injEq] at e; omega
    · apply hn
      suffices p = b by exact this ▸ hb
      simp only [point,Prod.mk.injEq] at e
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (Nat.add_left_cancel e.2))
    · simp only [point,bell,Prod.mk.injEq] at e; omega
  obtain ⟨b,hb,ev,kb,rb⟩ := send_marks hg hp p.1.val [] (by simp)
  have onkey {x : Version} (hx : x ∈ b.vers) (he : x.1 = (bell r p).1) :
      x ∈ o.vers ∨ ∃ t ∈ ps, x = bell r t ∧ t.1 = p.1 := by
    rw [ev,Finset.mem_union,h.vers,Finset.mem_singleton] at hx
    rcases hx with (e | ⟨i,rfl⟩ | ⟨t,ht,rfl | rfl⟩) | rfl
    · exact .inl e
    · simp only [startAt,bell] at he; omega
    · simp only [point,bell] at he; omega
    · exact .inr ⟨t,ht,rfl,Fin.ext (Nat.add_left_cancel he)⟩
    · simp only [point,bell] at he; omega
  have hz : bell r p ∉ b.vers := by
    intro e
    obtain ⟨t,ht,he,hi⟩ := (onkey e rfl).resolve_left (h₀.sig p)
    have eq : t = p := Prod.ext hi (Fin.ext (Nat.add_left_cancel (Prod.mk.inj he).2.symm))
    exact hn (eq ▸ ht)
  have own : ∀ y ∈ b.vers, y.1 = (bell r p).1 → y ∈ b.sess p.1.val := by
    intro y hy he
    have e : Has b p.1.val y y.1 := by
      rcases onkey hy he with e | ⟨t,ht,rfl,hi⟩
      · exact (h.keep.trans kb).sess _ _ _ (h₀.old p y e he)
      · rw [← hi]
        exact kb.sess _ _ _ (h.own t ht)
    obtain ⟨v,hv,hk,hr⟩ := hits_key.mp e
    exact (hb.live.inv.sess _).down hb.live.inv hv hk hr
  obtain ⟨c,hc,ec,kc,rc⟩ := send_marks hb hz p.1.val (audience F p) (fun _ => own)
  have absent (i : Fin m) : i.val ∉ audience F p := by
    rw [selected]
    rintro ⟨_,_,e⟩
    omega
  have start (j : Fin m) : startAt r j ≠ point r p := by
    simp only [startAt,point,ne_eq,Prod.mk.injEq]
    omega
  have target (i j : Fin m) (a : Fin q) :
      Has b i.val (startAt r j) (point r (j,a)).1 ↔ i = j ∧ (j,a) ∈ ps ++ [p] := by
    rw [rb,h.target,h.target,h.reach]
    simp only [List.not_mem_nil,or_false,start,false_or,List.mem_append,List.mem_singleton,
      Fin.val_inj]
    obtain ⟨u,v⟩ := p
    simp [point,Fin.ext_iff]
    grind
  have he (j : Fin m) (a : Fin q) : (bell r p).1 ≠ (point r (j,a)).1 := by
    simp only [bell,point]; omega
  rw [step,List.append_cons]
  refine ⟨c,hc,(h.keep.trans kb).trans kc,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [ec,ev,Finset.mem_union,Finset.mem_singleton,h.vers,List.mem_append,
      List.mem_singleton,or_and_right,exists_or,exists_eq_left,or_assoc]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (rc _ _ _).mpr (.inl ((rb _ _ _).mpr (.inl (h.own t ht))))
    · obtain rfl := List.mem_singleton.mp ht
      exact (rc _ _ _).mpr (.inr ⟨.inl rfl,.inr ⟨.inl rfl,rfl⟩⟩)
  · intro i j
    have aux (k) : Has c i.val (startAt r j) k → i = j := by
      intro hk
      have old (u : Fin m) (v) (e : Has g u.val (startAt r j) v) : u = j :=
        (h.reach u j).mp ⟨v,e⟩
      have mid (u : Fin m) (v) (e : Has b u.val (startAt r j) v) : u = j := by
        rw [rb] at e
        simp only [List.not_mem_nil,or_false,Fin.val_inj,start,false_or,h.reach] at e
        rcases e with e | ⟨rfl,e | ⟨e,_⟩⟩
        · exact old u _ e
        · exact old _ _ e
        · exact e
      rw [rc] at hk
      have ne : startAt r j ≠ bell r p := by
        simp only [startAt,bell,ne_eq,Prod.mk.injEq]; omega
      simp only [absent,or_false,Fin.val_inj,ne,false_or] at hk
      rcases hk with hk | ⟨rfl,hk | ⟨⟨w,hw⟩,_⟩⟩
      · exact mid _ _ hk
      · exact mid _ _ hk
      · exact mid _ _ hw
    refine ⟨fun ⟨k,hk⟩ => aux k hk,fun e => ?_⟩
    obtain ⟨k,hk⟩ := (h.reach i j).mpr e
    exact ⟨k,(rc _ _ _).mpr (.inl ((rb _ _ _).mpr (.inl hk)))⟩
  · intro i j a
    rw [rc,target,target]
    simp [he,absent]
    grind
  · intro j a t
    have ne : m+t.val ≠ p.1.val := by omega
    rw [rc,rb,target,h.reader]
    simp only [ne,List.not_mem_nil,or_self,false_and,or_false,false_or,heard,he,and_false]
    constructor
    · rintro (⟨hm,hl⟩ | ⟨hl,e,hm⟩)
      · exact ⟨List.mem_append_left _ hm,hl⟩
      · refine ⟨hm,?_⟩
        have le : a.val ≤ p.2.val := by
          rcases List.mem_append.mp hm with hh | hh
          · exact ho _ hh
          · rw [← List.mem_singleton.mp hh]
        rw [e] at hl
        exact le.trans_lt hl
    · rintro ⟨hm,hl⟩
      rcases List.mem_append.mp hm with hh | hh
      · exact .inl ⟨hh,hl⟩
      · obtain rfl := (List.mem_singleton.mp hh).symm
        exact .inr ⟨hl,rfl,hm⟩

/-- The list of stages has increasing positions with ties and contains
each pair of a writer and a position exactly once. -/
theorem stages_spec (m q : ℕ) :
    (stages m q).Pairwise (fun p b => p.2.val ≤ b.2.val) ∧
      (stages m q).Nodup ∧ ∀ p, p ∈ stages m q := by
  refine ⟨?_,?_,?_⟩
  · let le (p b : Fin m × Fin q) := p.2.val ≤ b.2.val
    let : Std.Total le := ⟨fun _ _ => Nat.le_total _ _⟩
    let : IsTrans (Fin m × Fin q) le := ⟨fun _ _ _ => Nat.le_trans⟩
    rw [stages,sortList_eq]
    exact List.pairwise_insertionSort le _
  · rw [stages,sortList_eq]
    exact (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)
  · simp [stages,sortList_eq,Subsets.mem_items]

/-- After a successful run at depth two with `Ready o r m q`, the period at `r`
succeeds. It keeps the old version rows and session marks. It adds precisely
the sources, targets and signals. Each writer below `m` has its signals.
Each session `m+t` has the mark from source `j` to target `a` exactly when
`a < F (j,t)`. -/
theorem period_spec (h₀ : Good 2 l₀ o) (ho : Ready o r m q) (F : Choice m n q) :
    ∃ g, Good 2 (l₀ ++ period r F) g ∧ Keeps o g ∧
      (∀ x, x ∈ g.vers ↔ x ∈ o.vers ∨ (∃ i : Fin m, x = startAt r i) ∨
        ∃ p : Fin m × Fin q, x = point r p ∨ x = bell r p) ∧
      (∀ p : Fin m × Fin q, Has g p.1.val (bell r p) (bell r p).1) ∧
      ∀ (j : Fin m) (a : Fin q) (t : Fin n),
        Has g (m+t.val) (startAt r j) (point r (j,a)).1 ↔ a.val < (F (j,t)).val := by
  obtain ⟨sorted,nodup,hm⟩ := stages_spec m q
  have run : ∃ g, Good 2 (l₀ ++ period r F) g ∧ Rows o r F (stages m q) g := by
    rw [period,← List.append_assoc]
    generalize stages m q = ps at sorted nodup ⊢
    induction ps using List.reverseRecOn with
    | nil => simpa using initial h₀ ho F
    | append_singleton ps p ih =>
      obtain ⟨hs,_,ho⟩ := List.pairwise_append.mp sorted
      obtain ⟨g,hg,h⟩ := ih hs (List.nodup_append'.mp nodup).1
      rw [List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      exact next hg h ‹Ready o r m q› p (List.nodup_cons.mp (List.nodup_append_comm.mp nodup)).1
        (fun b hb => ho b hb p (by simp))
  obtain ⟨g,hg,h⟩ := run
  exact ⟨g,hg,h.keep,by simpa [hm] using h.vers,fun p => h.own p (hm _),
    fun j a t => (h.reader j a t).trans (and_iff_right (hm _))⟩

/-- At depth two the input at offset zero succeeds. Each source is the latest
version on its key. In session `m+t` the source of writer `j` has a mark for
its target at index `a` exactly when `a < F (j,t)`. -/
theorem record (F : Choice m n q) :
    ∃ g, Good 2 (input F) g ∧
      (∀ i : Fin m, 0 ∈ (versions (input F) i.val).take 1) ∧
      ∀ (j : Fin m) (a : Fin q) (t : Fin n),
        Has g (m+t.val) (startAt (0,0) j) (point (0,0) (j,a)).1 ↔ a.val < (F (j,t)).val := by
  have h₀ : Good 2 [] Graph.empty := ⟨⟨Admissible.writerFirst_nil,fresh_nil _⟩,rfl⟩
  obtain ⟨g,hg,_,h,_,hr⟩ := period_spec (r := (0,0)) h₀
    (by constructor <;> simp [Graph.empty]) F
  rw [List.nil_append] at hg
  refine ⟨g,hg,?_,hr⟩
  intro i
  have hm : ∀ v, v ∈ versions (input F) i.val ↔ (i.val,v) ∈ g.vers := by
    intro v
    rw [vers_run hg.run,mem_versions]
    rfl
  apply Tags.source_fresh hg.adm.1.1 (i,(0 : Fin 1))
  · intro v hv
    rcases (h _).mp ((hm v).mp hv) with e | ⟨j,he⟩ | ⟨b,he | he⟩
    · simp [Graph.empty] at e
    · simp only [startAt,Prod.mk.injEq] at he; omega
    · simp only [point,Prod.mk.injEq] at he; omega
    · simp only [bell,Prod.mk.injEq] at he; omega
  · exact (hm 0).mpr ((h _).mpr (.inr (.inl ⟨i,by simp [startAt]⟩)))

end IsolationMonitoring.Optimal.CC.Window.Cuts
