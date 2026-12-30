module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllBands

/-!
# Choose the readers of each target

Each writer writes every target key once per round. It sends a signal
after each write. For each target the writer selects a prefix of the
readers. The writes occur in order of decreasing prefix length. Thus
a later signal cannot expose an earlier target to an extra reader.

The keys form four groups of size `B*m`. Sources and saved rows use
the first and last groups. Signals and targets use the two middle groups.
`period_spec` computes all target marks at the end of the signals.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Targets

open History ManyKeys Tags Cuts Bands

variable {B w m n : ℕ} {g : Graph} {l : List (Arrival ℕ ℕ)}

/-- A target index consists of a block and a position in that block. -/
abbrev Key (B m : ℕ) := Fin B × Fin m

/-- A writer and its target. -/
abbrev Item (B m : ℕ) := Fin m × Key B m

/-- Each round and item selects a prefix of the `m` readers. -/
abbrev Choices (w B m : ℕ) := Fin w → Item B m → Fin (m+1)

/-- Assign the sources to the first `B*m` keys and values below `n`. -/
abbrev Layout (w B m n : ℕ) := Placement w m (B*m) n

/-- The target is in the third group. The round and writer give its value. -/
def dst (i : Fin w) (p : Item B m) : Version :=
  (2*(B*m)+(pack p.2.1 p.2.2).val,(pack i p.1).val)

/-- The signal key in the second group identifies the block and writer.
The round and target position give the value. -/
def bell (i : Fin w) (p : Item B m) : Version :=
  (B*m+(pack p.2.1 p.1).val,(pack i p.2.2).val)

/-- The first `f p` sessions from `m` onwards receive the signal of `p`. -/
def audience (f : Item B m → Fin (m+1)) (p : Item B m) :=
  ((List.finRange m).filter fun t => decide (t.val < (f p).val)).map fun t => m+t.val

/-- The writer of `p` writes its target and signals the selected readers. -/
def step (i : Fin w) (f : Item B m → Fin (m+1)) (p : Item B m) :=
  writeAt p.1.val (dst i p) :: Cuts.send p.1.val (bell i p) (audience f p)

/-- Order all items by decreasing length of the selected prefix. -/
def order (f : Item B m → Fin (m+1)) :=
  ((List.finRange m) ×ˢ (Subsets.items B m)).dedup.mergeSort fun a b =>
    decide ((f b).val ≤ (f a).val)

private theorem heard (f : Item B m → Fin (m+1)) (p : Item B m) (t : Fin m) :
    m+t.val ∈ audience f p ↔ t.val < (f p).val := by
  simp [audience,Fin.val_inj]

private theorem num {a b : ℕ} {i j : Fin a} {t u : Fin b}
    (he : (pack i t).val = (pack j u).val) : i = j ∧ t = u :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.ext he))

private theorem key {i j : Fin w} {p a : Item B m}
    (he : (bell i p).1 = (bell j a).1) : p.2.1 = a.2.1 ∧ p.1 = a.1 :=
  num (Nat.add_left_cancel he)

/-- Equal target versions identify the round, writer and target. -/
theorem dst_inj {i j : Fin w} {p a : Item B m}
    (he : dst i p = dst j a) : i = j ∧ p = a := by
  have ht := num (Nat.add_left_cancel (Prod.mk.inj he).1)
  have hw := num (Prod.mk.inj he).2
  exact ⟨hw.1,Prod.ext hw.2 (Prod.ext ht.1 ht.2)⟩

/-- Equal signals identify the round, writer and target. -/
theorem bell_inj {i j : Fin w} {p a : Item B m}
    (he : bell i p = bell j a) : i = j ∧ p = a := by
  have ht := key (i := i) (j := j) (Prod.mk.inj he).1
  have hw := num (Prod.mk.inj he).2
  exact ⟨hw.1,Prod.ext ht.2 (Prod.ext ht.1 hw.2)⟩

private theorem diff (i j : Fin w) (p a : Item B m) : (bell i p).1 ≠ (dst j a).1 := by
  simp only [bell,dst]
  omega

/-- For every signal key, its writer session has all previous versions of that key. -/
def Own (w B m : ℕ) (g : Graph) :=
  ∀ (i : Fin w) (p : Item B m) y, y ∈ g.vers → y.1 = (bell i p).1 → Has g p.1.val y y.1

variable {E : Layout w B m n} {i : Fin w} {f : Item B m → Fin (m+1)} {o : Graph}

private structure Rows (E : Layout w B m n) (o : Graph) (i : Fin w)
    (f : Item B m → Fin (m+1)) (ps : List (Item B m)) (g : Graph) : Prop where
  keep : Keeps o g
  vers : ∀ y, y ∈ g.vers ↔ y ∈ o.vers ∨ ∃ p ∈ ps, y = dst i p ∨ y = bell i p
  own : Own w B m g
  reach : ∀ u j : Fin m, Reaches g u.val (src E i j) ↔ u = j
  mark : ∀ (u : Fin m) (a : Item B m),
    Has g u.val (src E i a.1) (dst i a).1 ↔ u = a.1 ∧ a ∈ ps
  read : ∀ a (t : Fin m),
    Has g (m+t.val) (src E i a.1) (dst i a).1 ↔ a ∈ ps ∧ t.val < (f a).val

private theorem advance {ps : List (Item B m)} (hg : Good 2 l g) (h : Rows E o i f ps g)
    (hd : ∀ a : Item B m, dst i a ∉ o.vers) (hs : ∀ a : Item B m, bell i a ∉ o.vers)
    (p : Item B m) (hn : p ∉ ps) (ho : ∀ a ∈ ps, (f p).val ≤ (f a).val) :
    ∃ q, Good 2 (l ++ step i f p) q ∧ Rows E o i f (ps ++ [p]) q := by
  have hf : dst i p ∉ g.vers := by
    rw [h.vers,or_iff_right (hd p)]
    rintro ⟨a,ha,he | he⟩
    · exact hn ((dst_inj he).2 ▸ ha)
    · exact diff i i a p (Prod.mk.inj he.symm).1
  obtain ⟨b,hb,vb,kb,rb⟩ := send_marks hg hf p.1.val [] (by simp)
  have hz : bell i p ∉ b.vers := by
    rw [vb,Finset.mem_union,Finset.mem_singleton,h.vers,or_iff_right (hs p)]
    rintro (⟨a,ha,he | he⟩ | he)
    · exact diff i i p a (Prod.mk.inj he).1
    · exact hn ((bell_inj he).2 ▸ ha)
    · exact diff i i p p (Prod.mk.inj he).1
  have ob : Own w B m b := by
    intro j a y hy he
    rw [vb,Finset.mem_union,Finset.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact kb.sess _ _ _ (h.own j a _ hy he)
    · exact (diff j i a p he.symm).elim
  have owner (y) (hy : y ∈ b.vers) (he : y.1 = (bell i p).1) : y ∈ b.sess p.1.val := by
    obtain ⟨z,hm,hk,hr⟩ := hits_key.mp (ob i p y hy he)
    exact (hb.live.inv.sess _).down hb.live.inv hm hk hr
  obtain ⟨c,hc,vc,kc,rc⟩ := send_marks hb hz p.1.val (audience f p) (fun _ => owner)
  have absent (j : Fin m) : j.val ∉ audience f p := by
    intro e
    obtain ⟨t,_,ht⟩ := List.mem_map.mp e
    omega
  have ne (j) : src E i j ≠ dst i p ∧ src E i j ≠ bell i p := by
    simp only [src,source,dst,bell,ne_eq,Prod.mk.injEq]
    omega
  have mark (u : Fin m) (a : Item B m) :
      Has b u.val (src E i a.1) (dst i a).1 ↔ u = a.1 ∧ a ∈ ps ++ [p] := by
    have eq : (dst i p).1 = (dst i a).1 ↔ p.2 = a.2 :=
      ⟨fun e => finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel e)),
        fun e => by simp [dst,e]⟩
    rw [rb,h.mark,h.mark,h.reach]
    simp only [List.not_mem_nil,or_false,(ne _).1,false_or,eq,List.mem_append,List.mem_singleton,
      Fin.val_inj,Prod.ext_iff]
    grind
  rw [step,List.append_cons]
  refine ⟨c,hc,(h.keep.trans kb).trans kc,?_,?_,?_,?_,?_⟩
  · intro y
    simp only [vc,vb,Finset.mem_union,Finset.mem_singleton,h.vers,List.mem_append,
      List.mem_singleton,or_and_right,exists_or,exists_eq_left,or_assoc]
  · intro j a y hy he
    rw [vc,Finset.mem_union,Finset.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact kc.sess _ _ _ (ob j a _ hy he)
    · rw [← (key (i := i) (j := j) he).2,rc]
      simp
  · intro u j
    have mid (s : Fin m) : Reaches b s.val (src E i j) → s = j := by
      rintro ⟨k,hk⟩
      rw [rb] at hk
      simp only [List.not_mem_nil,or_false,Fin.val_inj,(ne _).1,false_or,h.reach] at hk
      rcases hk with e | ⟨rfl,e | ⟨e,_⟩⟩
      · exact (h.reach _ _).mp ⟨_,e⟩
      · exact (h.reach _ _).mp ⟨_,e⟩
      · exact e
    refine ⟨?_,fun e => ?_⟩
    · rintro ⟨k,hk⟩
      rw [rc] at hk
      simp only [absent,or_false,Fin.val_inj,(ne _).2,false_or] at hk
      rcases hk with e | ⟨rfl,e | ⟨e,_⟩⟩
      · exact mid _ ⟨_,e⟩
      · exact mid _ ⟨_,e⟩
      · exact mid _ e
    · obtain ⟨k,hk⟩ := (h.reach u j).mpr e
      exact ⟨k,(kb.trans kc).sess _ _ _ hk⟩
  · intro u a
    rw [rc,mark,mark]
    simp [diff,absent]
    grind
  · intro a t
    have hne : m+t.val ≠ p.1.val := by omega
    rw [rc,rb,mark,h.read]
    simp only [hne,List.not_mem_nil,or_self,false_and,or_false,false_or,heard,diff,and_false]
    constructor
    · rintro (⟨ha,ht⟩ | ⟨ht,_,ha⟩)
      · exact ⟨List.mem_append_left _ ha,ht⟩
      · refine ⟨ha,ht.trans_le ?_⟩
        rcases List.mem_append.mp ha with e | e
        · exact ho a e
        · rw [List.mem_singleton.mp e]
    · rintro ⟨ha,ht⟩
      rcases List.mem_append.mp ha with e | e
      · exact .inl ⟨e,ht⟩
      · obtain rfl := List.mem_singleton.mp e
        exact .inr ⟨ht,rfl,ha⟩

/-- After a successful run at depth two, assume the writer sessions have
their previous signals. Assume all targets and signals of round `i` are fresh.
Each source has just the mark on its own key in its writer's session.
Then the ordered writes and signals succeed. The run keeps earlier rows and
adds just the targets and signals. Each target mark appears in exactly
the first `f a` reader sessions starting at `m`. -/
theorem period_spec (hg : Good 2 l g) (own : Own w B m g)
    (hd : ∀ a : Item B m, dst i a ∉ g.vers) (hs : ∀ a : Item B m, bell i a ∉ g.vers)
    (init : ∀ u j k, Has g u (src E i j) k ↔ u = j.val ∧ (src E i j).1 = k)
    (f : Item B m → Fin (m+1)) :
    ∃ q, Good 2 (l ++ (order f).flatMap (step i f)) q ∧ Keeps g q ∧
      (∀ y, y ∈ q.vers ↔ y ∈ g.vers ∨ ∃ p : Item B m, y = dst i p ∨ y = bell i p) ∧
      Own w B m q ∧ ∀ a (t : Fin m),
        Has q (m+t.val) (src E i a.1) (dst i a).1 ↔ t.val < (f a).val := by
  have sort : (order f).Pairwise (fun a b => (f b).val ≤ (f a).val) := by
    simpa [order] using List.pairwise_mergeSort
      (le := fun a b => decide ((f b).val ≤ (f a).val))
      (fun _ _ _ => by simp only [decide_eq_true_eq]; exact fun h e => e.trans h)
      (fun _ _ => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total _ _)
      (((List.finRange m) ×ˢ (Subsets.items B m)).dedup)
  have hn : (order f).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  have run : ∃ q, Good 2 (l ++ (order f).flatMap (step i f)) q ∧ Rows E g i f (order f) q := by
    generalize order f = ps at *
    induction ps using List.reverseRecOn with
    | nil =>
      refine ⟨g,by simpa using hg,Keeps.refl _,by simp,own,?_,?_,?_⟩
      · simp [Reaches,init,Fin.ext_iff]
      · intro u a
        rw [init]
        simp [src,source,dst]
        omega
      · intro a t
        simp [init]
        omega
    | append_singleton ps p ih =>
      obtain ⟨hs',_,ho⟩ := List.pairwise_append.mp sort
      obtain ⟨b,hb,h⟩ := ih hs' (List.nodup_append'.mp hn).1
      rw [List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      exact advance hb h hd hs p (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
        (fun a ha => ho a ha p (by simp))
  obtain ⟨q,hq,h⟩ := run
  have hm (p : Item B m) : p ∈ order f := by
    obtain ⟨a,b⟩ := p
    simp [order,List.mem_product,Subsets.mem_items]
  exact ⟨q,hq,h.keep,by simpa [hm] using h.vers,h.own,
    fun a t => (h.read a t).trans (and_iff_right (hm _))⟩

end IsolationMonitoring.Optimal.CC.Window.Targets
