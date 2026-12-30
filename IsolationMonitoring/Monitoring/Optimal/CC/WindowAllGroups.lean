module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllChoices
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSignal

/-!
# Several writers for each source version

The first `c*b` sessions form `c` groups of `b` writers. Each group receives
one source. Each writer in the group has a separate list of `q` target keys.
The next `n` sessions select a prefix of each writer's list. The last `c`
sessions supply the sources. A signal key can belong to several writers
in one group. Different groups have disjoint signal keys.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Groups

open History ManyKeys Tags Staleness Cuts

variable {c b n q : ℕ}

/-- Writer `i` receives the source for its group. -/
def group (i : Fin (c*b)) : Fin c := (finProdFinEquiv.symm i).1

/-- The target number records the writer's position in the group and
the position in its list. -/
def number (p : Fin (c*b) × Fin q) := pack (finProdFinEquiv.symm p.1).2 p.2

/-- The source for group `i` has value zero on key `i`. -/
def src (i : Fin c) : Version := (i.val,0)

/-- The target keys start at `2*c+b*q`. The value gives the group. -/
def dst (p : Fin (c*b) × Fin q) : Version :=
  (2*c+b*q+(number p).val,(group p.1).val)

/-- Each block of `c` target numbers has one signal key per group.
The remainder modulo `c` gives the signal value. -/
def sig (p : Fin (c*b) × Fin q) : Version :=
  (c+((group p.1).val+c*((number p).val/c)),(number p).val%c)

/-- The sessions of the `b` writers in group `i`. -/
def team (b : ℕ) (i : Fin c) :=
  ((List.finRange (c*b)).filter fun j => decide (group j = i)).map Fin.val

/-- Session `c*b+n+i` writes the source for group `i` and all its writers read it. -/
def start (b n : ℕ) (i : Fin c) := Cuts.send (c*b+n+i.val) (src i) (team b i)

/-- A writer writes its target and sends its signal to the readers that
selected this position. -/
def step (F : Choice (c*b) n q) (p : Fin (c*b) × Fin q) :=
  writeAt p.1.val (dst p) :: Cuts.send p.1.val (sig p) (audience F p)

/-- Supply the sources and run the writers in order of position in their lists.
The writer, reader and source sessions are below `c*b+n+c`. -/
def input (F : Choice (c*b) n q) :=
  ((List.finRange c).flatMap (start b n)) ++ ((stages (c*b) q).flatMap (step F))

private theorem same {p t : Fin (c*b) × Fin q}
    (h : (sig p).1 = (sig t).1) : group p.1 = group t.1 := by
  have e := congrArg (fun i => i%c) (Nat.add_left_cancel h)
  simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (group p.1).isLt,
    Nat.mod_eq_of_lt (group t.1).isLt,Fin.val_inj] using e

private theorem unique {p t : Fin (c*b) × Fin q} (h : group p.1 = group t.1)
    (e : (number p).val = (number t).val) : p = t := by
  have he := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext e))
  exact Prod.ext (finProdFinEquiv.symm.injective (Prod.ext h he.1)) he.2

private theorem sig_inj {p t : Fin (c*b) × Fin q} (h : sig p = sig t) : p = t := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have e := same (p := p) (t := t) h₁
  apply unique e
  rw [e] at h₁
  have eq := Nat.add_left_cancel (Nat.add_left_cancel h₁)
  rw [← Nat.div_add_mod (number p).val c,eq,h₂,Nat.div_add_mod]

private theorem interval (p : Fin (c*b) × Fin q) :
    c ≤ (sig p).1 ∧ (sig p).1 < 2*c+b*q ∧ 2*c+b*q ≤ (dst p).1 := by
  have h := Nat.mul_div_le (number p).val c
  simp only [sig,dst]
  omega

private theorem team_iff (i : Fin (c*b)) (j : Fin c) :
    i.val ∈ team b j ↔ group i = j := by
  simp only [team,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨a,h,e⟩
    exact (show a = i from Fin.ext e) ▸ h
  exact fun h => ⟨_,h,rfl⟩

private theorem init (b n : ℕ) (is : List (Fin c)) (hn : is.Nodup) :
    ∃ g, Good 2 (is.flatMap (start b n)) g ∧
      (∀ y, y ∈ g.vers ↔ ∃ i ∈ is, y = src i) ∧
      ∀ u i k, Has g u (src i) k ↔ i ∈ is ∧
        (u = c*b+n+i.val ∨ u ∈ team b i) ∧ i.val = k := by
  induction is using List.reverseRecOn with
  | nil =>
    refine ⟨Graph.empty,⟨⟨Admissible.writerFirst_nil,fresh_nil _⟩,rfl⟩,?_,?_⟩ <;>
      simp [Graph.empty,Graph.sess,row,Has,hits_key]
  | append_singleton is i ih =>
    obtain ⟨g,hg,vg,rg⟩ := ih (List.nodup_append'.mp hn).1
    have hi : i ∉ is := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have miss (y) (hy : y ∈ g.vers) : y.1 ≠ (src i).1 := by
      obtain ⟨j,hj,rfl⟩ := (vg _).mp hy
      exact fun e => hi ((show j = i from Fin.ext e) ▸ hj)
    obtain ⟨p,hp,ev,_,rp⟩ := send_marks hg (z := src i)
      (fun h => miss _ h rfl) (c*b+n+i.val) (team b i) (fun _ y h e => (miss y h e).elim)
    rw [List.flatMap_append,List.flatMap_singleton]
    refine ⟨p,hp,?_,?_⟩
    · intro y
      simp only [ev,Finset.mem_union,Finset.mem_singleton,vg,List.mem_append,
        List.mem_singleton,or_and_right,exists_or,exists_eq_left]
    intro u j k
    have absent (t) : ¬ Has g (c*b+n+i.val) (src j) t := by
      rw [rg]
      rintro ⟨hj,e | e,_⟩
      · exact hi (Fin.ext (Nat.add_left_cancel e) ▸ hj)
      obtain ⟨v,_,he⟩ := List.mem_map.mp e
      omega
    have nr : ¬ Reaches g (c*b+n+i.val) (src j) := fun ⟨_,h⟩ => absent _ h
    rw [rp,or_iff_right (absent _),or_iff_left nr,rg]
    by_cases h : j = i
    · subst j; simp [hi,src]
    have he : j.val ≠ i.val := fun e => h (Fin.ext e)
    simp [h,src,he]

private structure Rows (F : Choice (c*b) n q) (ps : List (Fin (c*b) × Fin q))
    (g : Graph) : Prop where
  vers : ∀ y, y ∈ g.vers ↔ (∃ i : Fin c, y = src i) ∨
    ∃ p ∈ ps, y = dst p ∨ y = sig p
  reach : ∀ (i : Fin (c*b)) (j : Fin c), Reaches g i.val (src j) ↔ group i = j
  absent : ∀ p : Fin (c*b) × Fin q, ∀ j, group p.1 ≠ j → ∀ u,
    ¬ Has g u (src j) (sig p).1
  separate : ∀ (p : Fin (c*b) × Fin q) (i : Fin (c*b)), group p.1 ≠ group i →
    ∀ x, ¬ Has g i.val x (sig p).1
  writer : ∀ (i : Fin (c*b)) p,
    Has g i.val (src (group p.1)) (dst p).1 ↔ i = p.1 ∧ p ∈ ps
  reader : ∀ p (t : Fin n), Has g (c*b+t.val) (src (group p.1)) (dst p).1 ↔
    p ∈ ps ∧ p.2.val < (F (p.1,t)).val

private theorem initial (F : Choice (c*b) n q) :
    ∃ g, Good 2 ((List.finRange c).flatMap (start b n)) g ∧ Rows F [] g := by
  obtain ⟨g,hg,vg,rg⟩ := init b n _ (List.nodup_finRange c)
  refine ⟨g,hg,?_,?_,?_,?_,?_,?_⟩
  · simpa using vg
  · intro i j
    have he : i.val ≠ c*b+n+j.val := by omega
    simp [Reaches,rg,he,team_iff]
  · intro p j _ u
    rw [rg]
    have := interval p
    omega
  · intro p i _ x h
    obtain ⟨y,hy,he,_⟩ := hits_key.mp h
    obtain ⟨j,_,rfl⟩ := (vg _).mp (hg.live.inv.sess_mem hy)
    have := interval p
    change j.val = (sig p).1 at he
    omega
  · intro i p
    have := interval p
    simp only [rg,List.not_mem_nil,and_false,iff_false]
    omega
  · intro p t
    have := interval p
    simp only [rg,List.not_mem_nil,false_and,iff_false]
    omega

private theorem next {F : Choice (c*b) n q} {ps : List (Fin (c*b) × Fin q)}
    {l : List (Arrival ℕ ℕ)} {g : Graph} (hg : Good 2 l g) (h : Rows F ps g)
    (p : Fin (c*b) × Fin q) (hn : p ∉ ps) (ho : ∀ t ∈ ps, t.2.val ≤ p.2.val) :
    ∃ r, Good 2 (l ++ step F p) r ∧ Rows F (ps ++ [p]) r := by
  have hp := interval p
  have fresh : dst p ∉ g.vers ∧ sig p ∉ g.vers := by
    simp only [h.vers]
    constructor
    · rintro (⟨i,e⟩ | ⟨t,ht,e | e⟩)
      · have : (dst p).1 = i.val := (Prod.mk.inj e).1
        omega
      · obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
        exact hn (unique (p := p) (t := t) (Fin.ext e₂) (Nat.add_left_cancel e₁) ▸ ht)
      · have := interval t
        have : (dst p).1 = (sig t).1 := (Prod.mk.inj e).1
        omega
    · rintro (⟨i,e⟩ | ⟨t,ht,e | e⟩)
      · have : (sig p).1 = i.val := (Prod.mk.inj e).1
        omega
      · have := interval t
        have : (sig p).1 = (dst t).1 := (Prod.mk.inj e).1
        omega
      exact hn (sig_inj e ▸ ht)
  obtain ⟨v,hv,ev,_,rv⟩ := send_marks hg fresh.1 p.1.val [] (by simp)
  have ne (j : Fin c) : src j ≠ dst p ∧ src j ≠ sig p := by
    constructor <;> intro e <;> have he := congrArg Prod.fst e <;> unfold src at he <;>
      dsimp only at he <;> omega
  have miss : sig p ∉ v.vers := by
    rw [ev,Finset.mem_union,Finset.mem_singleton]
    rintro (h | h)
    · exact fresh.2 h
    have : (sig p).1 = (dst p).1 := congrArg Prod.fst h
    omega
  obtain ⟨r,hr,er,kr,rr,neg,skip⟩ := shared_send_absent hv miss p.1.val (audience F p)
  have absent (i : Fin (c*b)) : i.val ∉ audience F p := by
    rw [Cuts.selected]
    rintro ⟨_,_,e⟩
    omega
  have mid (i : Fin (c*b)) (j : Fin c) :
      Reaches v i.val (src j) ↔ group i = j := by
    rw [← h.reach]
    constructor
    · rintro ⟨k,hk⟩
      rw [rv] at hk
      simp only [List.not_mem_nil,or_false,Fin.val_inj,(ne j).1,false_or] at hk
      rcases hk with hk | ⟨rfl,hk | ⟨hk,_⟩⟩
      · exact ⟨_,hk⟩
      · exact ⟨_,hk⟩
      exact hk
    rintro ⟨k,hk⟩
    exact ⟨k,(rv _ _ _).mpr (.inl hk)⟩
  have missing (t : Fin (c*b) × Fin q) (j) (e : group t.1 ≠ j) (u) :
      ¬ Has v u (src j) (sig t).1 := by
    have ht := interval t
    have he : (dst p).1 ≠ (sig t).1 := by omega
    simp [rv,h.absent t j e,he]
  have safe (t : Fin (c*b) × Fin q) (j) (e : group t.1 ≠ j) (u) :
      ¬ Has r u (src j) (sig t).1 := by
    by_cases eq : (sig t).1 = (sig p).1
    · have nt : group p.1 ≠ j := fun he => e ((same eq).trans he)
      rw [eq]
      exact neg _ (ne j).2 (mt (mid p.1 j).mp nt) (missing p j nt) u
    rw [rr _ _ _ eq]
    simp [missing t j e]
  have target (i : Fin (c*b)) (t : Fin (c*b) × Fin q) :
      Has v i.val (src (group t.1)) (dst t).1 ↔ i = t.1 ∧ t ∈ ps ++ [p] := by
    rw [rv,h.writer,h.writer,h.reach]
    have he : group p.1 = group t.1 ∧ (dst p).1 = (dst t).1 ↔ p = t :=
      ⟨fun ⟨e,f⟩ => unique e (Nat.add_left_cancel f),fun e => by rw [e]; simp⟩
    simp only [List.not_mem_nil,or_false,Fin.val_inj,(ne _).1,false_or,he,
      List.mem_append,List.mem_singleton]
    grind only
  have sep (t : Fin (c*b) × Fin q) (i : Fin (c*b)) (e : group t.1 ≠ group i) (x) :
      ¬ Has r i.val x (sig t).1 := by
    have ht := interval t
    have he : (dst p).1 ≠ (sig t).1 := by omega
    have hh (y) : ¬ Has v i.val y (sig t).1 := by
      rw [rv]
      have hne : i = p.1 → ¬ Has g p.1.val y (sig t).1 :=
        fun hi => hi ▸ h.separate t i e y
      simp [h.separate t i e,he]
      exact fun h => hne (Fin.ext h)
    by_cases eq : (sig t).1 = (sig p).1
    · have ne : i.val ≠ p.1.val := fun h =>
        e ((same eq).trans (congrArg group (Fin.ext h).symm))
      rw [eq] at hh ⊢
      exact skip _ ne (absent i) hh x
    rw [rr _ _ _ eq]
    simp [hh,absent]
  have key (t : Fin (c*b) × Fin q) : (dst t).1 ≠ (sig p).1 := by
    have := interval t
    omega
  rw [step,List.append_cons]
  refine ⟨r,hr,?_,?_,safe,sep,?_,?_⟩
  · intro y
    simp only [er,ev,Finset.mem_union,Finset.mem_singleton,h.vers,List.mem_append,
      List.mem_singleton,or_and_right,exists_or,exists_eq_left,or_assoc]
  · intro i j
    rw [← mid]
    constructor
    · rintro ⟨k,hk⟩
      by_cases e : k = (sig p).1
      · subst k
        by_cases eq : group p.1 = j
        · by_cases hi : group p.1 = group i
          · exact (mid _ _).mpr (hi.symm.trans eq)
          exact (sep p i hi _ hk).elim
        exact (safe p j eq _ hk).elim
      exact ⟨k,by simpa [rr _ _ _ e,absent] using hk⟩
    rintro ⟨k,hk⟩
    exact ⟨k,kr.sess _ _ _ hk⟩
  · intro i t
    rw [rr _ _ _ (key t),target,target]
    simp [absent]
  · intro t u
    have hi : c*b+u.val ≠ p.1.val := by omega
    rw [rr _ _ _ (key t),target,rv,h.reader]
    simp only [hi,List.not_mem_nil,or_self,false_and,or_false,heard]
    constructor
    · rintro (⟨hm,hl⟩ | ⟨hl,e,hm⟩)
      · exact ⟨List.mem_append_left _ hm,hl⟩
      · refine ⟨hm,?_⟩
        have le : t.2.val ≤ p.2.val := by
          rcases List.mem_append.mp hm with hh | hh
          · exact ho _ hh
          · rw [← List.mem_singleton.mp hh]
        rw [e] at hl
        exact le.trans_lt hl
    · rintro ⟨hm,hl⟩
      rcases List.mem_append.mp hm with hh | hh
      · exact .inl ⟨hh,hl⟩
      obtain rfl := (List.mem_singleton.mp hh).symm
      exact .inr ⟨hl,rfl,hm⟩

/-- The input with `c` groups of `b` writers, `n` readers and `c` source sessions
succeeds at depth two. Each source is the last version on its key.
Reader `c*b+t` has the mark from the group source through the target key
exactly when the writer's position is in the reader's prefix. -/
theorem record (F : Choice (c*b) n q) :
    ∃ g, Good 2 (input F) g ∧
      (∀ i : Fin c, 0 ∈ (versions (input F) i.val).take 1) ∧
      ∀ (p : Fin (c*b) × Fin q) (t : Fin n), Has g (c*b+t.val) (src (group p.1)) (dst p).1 ↔
        p.2.val < (F (p.1,t)).val := by
  obtain ⟨sorted,nodup,hm⟩ := stages_spec (c*b) q
  have run : ∃ g, Good 2 (input F) g ∧ Rows F (stages (c*b) q) g := by
    unfold input
    generalize stages (c*b) q = ps at sorted nodup ⊢
    induction ps using List.reverseRecOn with
    | nil => simpa using initial F
    | append_singleton ps p ih =>
      obtain ⟨hs,_,ho⟩ := List.pairwise_append.mp sorted
      obtain ⟨g,hg,h⟩ := ih hs (List.nodup_append'.mp nodup).1
      rw [List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      exact next hg h p (List.nodup_cons.mp (List.nodup_append_comm.mp nodup)).1
        (fun t ht => ho t ht p (by simp))
  obtain ⟨g,hg,h⟩ := run
  refine ⟨g,hg,?_,fun p t => (h.reader p t).trans (and_iff_right (hm p))⟩
  intro i
  have mem (v) : v ∈ versions (input F) i.val ↔ (i.val,v) ∈ g.vers := by
    rw [vers_run hg.run,mem_versions]
  apply Tags.source_fresh hg.adm.1.1 (i,(0 : Fin 1))
  · intro v hv
    rcases (h.vers _).mp ((mem v).mp hv) with ⟨j,he⟩ | ⟨t,_,he⟩
    · simp only [src,Prod.mk.injEq] at he; omega
    have := interval t
    rcases he with he | he <;> have he' := (Prod.mk.inj he).1 <;> omega
  exact (mem 0).mpr ((h.vers _).mpr (.inl ⟨i,rfl⟩))

/-- For `1 ≤ c`, the groups use sessions below `c*b+n+c`, keys below
`2*c+2*(b*q)` and values below `c`. -/
theorem names (F : Choice (c*b) n q) (hc : 1 ≤ c) :
    NamesBelow (c*b+n+c) (2*c+2*(b*q)) c (input F) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    simp only [start,Cuts.send,List.mem_cons,List.mem_map] at hi
    rcases hi with rfl | ⟨u,hu,rfl⟩
    · simp [writeAt,src,Op.key,Op.val]; omega
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    simp [Probes.read,src,Op.key,Op.val]; omega
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
  have hsig : (sig p).2 < c := Nat.mod_lt _ hc
  have hdst : (dst p).2 < c := (group p.1).isLt
  have hk : (dst p).1 < 2*c+2*(b*q) := by simp only [dst]; omega
  have hs := interval p
  simp only [step,Cuts.send,List.mem_cons,List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨u,hu,rfl⟩
  · simp [writeAt,Op.key,Op.val]; omega
  · simp [writeAt,Op.key,Op.val]; omega
  obtain ⟨t,_,rfl⟩ := Cuts.selected.mp hu
  simp [Probes.read,Op.key,Op.val]; omega

end IsolationMonitoring.Optimal.CC.Window.Groups
