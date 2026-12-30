module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllRounds
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSignal

/-!
# Repeated choices with two groups of keys

In each round the first `m` sessions write one source each. Each writer
then sends a signal. Each of the next `m` sessions selects a subset of
the signals and saves its row. A placement assigns each writer in each
round a distinct pair of a key below `k` and a value below `n`. The signals
and saved rows use the next `k` keys. Values of saved rows start at `n`.
`record` shows that each saved row records exactly the selected source marks.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Bands

open History ManyKeys Staleness Tags Cuts

variable {k n w m : ℕ} {g : Graph} {l : List (Arrival ℕ ℕ)}

/-- Give each round and writer a distinct source among the `k*n` pairs. -/
abbrev Placement (w m k n : ℕ) := Fin w × Fin m ↪ Fin k × Fin n

/-- The selected bits by round, writer and reader. -/
abbrev Matrix (w m : ℕ) := Fin w × Fin m × Fin m → Bool

variable (E : Placement w m k n) (F : Matrix w m)

/-- Session `j` writes its assigned source for round `i`. -/
def src (i : Fin w) (j : Fin m) : Version := source (E (i,j))

/-- The signal uses the corresponding key of the second group. -/
def sig (i : Fin w) (j : Fin m) : Version := (k+(src E i j).1,(src E i j).2)

/-- Session `m+t` saves its row on the signal key for `t`, at a value at least `n`. -/
def row (i : Fin w) (t : Fin m) : Version := ((sig E i t).1,n+(src E i t).2)

/-- The readers of signal `j` in round `i` are the sessions `m+t` with a set bit. -/
def readers (i : Fin w) (j : Fin m) :=
  ((List.finRange m).filter fun t => F (i,j,t)).map fun t => m+t.val

/-- The first `m` sessions write sources and send signals. The next `m` sessions
read their selected signals and then save their rows. -/
def period (i : Fin w) :=
  (List.finRange m).map (fun j => writeAt j.val (src E i j)) ++
    (List.finRange m).flatMap (fun j => Cuts.send j.val (sig E i j) (readers F i j)) ++
    (List.finRange m).map (fun t => writeAt (m+t.val) (row E i t))

/-- Execute the `w` rounds in order with the same `2*m` sessions. -/
def input := (List.finRange w).flatMap (period E F)

private theorem selected (i : Fin w) (j t : Fin m) :
    m+t.val ∈ readers F i j ↔ F (i,j,t) = true := by
  simp [readers,Fin.val_inj]

private theorem bounds (i : Fin w) (j : Fin m) :
    (src E i j).1 < k ∧ (src E i j).2 < n :=
  ⟨(E (i,j)).1.isLt,(E (i,j)).2.isLt⟩

private theorem unique {i a : Fin w} {j b : Fin m}
    (hx : (src E i j).1 = (src E a b).1) (hy : (src E i j).2 = (src E a b).2) :
    i = a ∧ j = b :=
  Prod.mk.inj (E.injective (Prod.ext (Fin.ext hx) (Fin.ext hy)))

/-- After a successful run at depth two, assume all sources of round `i` are new.
Distinct writers in `ts` write their sources. The run succeeds and keeps all old rows.
Only these versions are new. Each source has just its own key mark in its writer's session
when that writer occurs in the list. -/
theorem put (i : Fin w) (hg : Good 2 l g) (hf : ∀ j, src E i j ∉ g.vers)
    (ts : List (Fin m)) (hn : ts.Nodup) :
    ∃ p, Good 2 (l ++ ts.map fun j => writeAt j.val (src E i j)) p ∧ Keeps g p ∧
      (∀ y, y ∈ p.vers ↔ y ∈ g.vers ∨ ∃ j ∈ ts, y = src E i j) ∧
      ∀ u j a, Has p u (src E i j) a ↔ j ∈ ts ∧ u = j.val ∧ (src E i j).1 = a := by
  induction ts using List.reverseRecOn with
  | nil =>
    refine ⟨g,by simpa using hg,Keeps.refl _,by simp,fun u j a => ?_⟩
    simp only [List.not_mem_nil,false_and,iff_false]
    exact fun ⟨_,_,he,_⟩ => hf j (hg.live.inv.le_mem he).1
  | append_singleton ts t ih =>
    obtain ⟨p,hp,kp,vp,rp⟩ := ih (List.nodup_append'.mp hn).1
    have ht := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have eq (j) : src E i j = src E i t ↔ j = t :=
      ⟨fun h => (unique E (Prod.mk.inj h).1 (Prod.mk.inj h).2).2,congrArg _⟩
    have hf' : src E i t ∉ p.vers := by
      rw [vp,or_iff_right (hf t)]
      rintro ⟨j,hj,he⟩
      exact ht ((eq _).mp he.symm ▸ hj)
    obtain ⟨b,hb,ev,kb,rb⟩ := send_marks hp hf' t.val [] (by simp)
    rw [List.map_append,List.map_singleton,← List.append_assoc]
    refine ⟨b,hb,kp.trans kb,?_,fun u j a => ?_⟩
    · simp [ev,vp,or_and_right,exists_or,or_comm,or_left_comm]
    have hn' : ¬ Reaches p t.val (src E i j) := by
      rintro ⟨z,hz⟩
      obtain ⟨hj,he,_⟩ := (rp _ _ _).mp hz
      exact ht (Fin.ext he ▸ hj)
    rw [rb,eq,or_iff_left hn',rp,rp]
    simp only [List.not_mem_nil,or_false,List.mem_append,List.mem_singleton]
    grind

private theorem broadcast (i : Fin w) (hg : Good 2 l g) (hf : ∀ j, sig E i j ∉ g.vers)
    (init : ∀ u j, Has g u (src E i j) (src E i j).1 ↔ u = j.val)
    (ts : List (Fin m)) (hn : ts.Nodup) :
    ∃ p, Good 2 (l ++ ts.flatMap (fun j => Cuts.send j.val (sig E i j) (readers F i j))) p ∧
      Keeps g p ∧ (∀ y, y ∈ p.vers ↔ y ∈ g.vers ∨ ∃ j ∈ ts, y = sig E i j) ∧
      ∀ u j, Has p u (src E i j) (src E i j).1 ↔
        u = j.val ∨ j ∈ ts ∧ u ∈ readers F i j := by
  induction ts using List.reverseRecOn with
  | nil => exact ⟨g,by simpa using hg,Keeps.refl _,by simp,by simpa using init⟩
  | append_singleton ts t ih =>
    obtain ⟨p,hp,kp,vp,rp⟩ := ih (List.nodup_append'.mp hn).1
    have ht := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have hf' : sig E i t ∉ p.vers := by
      rw [vp,or_iff_right (hf t)]
      rintro ⟨j,hj,he⟩
      have eq := unique E (Nat.add_left_cancel (Prod.mk.inj he).1) (Prod.mk.inj he).2
      exact ht (eq.2 ▸ hj)
    obtain ⟨b,hb,ev,kb,rb⟩ := shared_send hp hf' t.val (readers F i t)
    rw [List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
    refine ⟨b,hb,kp.trans kb,?_,fun u j => ?_⟩
    · simp [ev,vp,or_and_right,exists_or,or_comm,or_left_comm]
    have hkey : (src E i j).1 ≠ (sig E i t).1 :=
      ((bounds E i j).1.trans_le (Nat.le_add_right _ _)).ne
    have ne : t.val ∉ readers F i j := by
      intro h
      obtain ⟨z,_,he⟩ := List.mem_map.mp h
      omega
    rw [rb _ _ _ hkey,rp,rp]
    simp only [ne,and_false,or_false,List.mem_append,List.mem_singleton,Fin.val_inj]
    grind

private def Written (i : Fin w) (x : Version) :=
  ∃ j, x = src E i j ∨ x = sig E i j ∨ x = row E i j

private theorem disjoint {i a : Fin w} {x : Version}
    (hi : Written E i x) (ha : Written E a x) : i = a := by
  obtain ⟨j,hj⟩ := hi
  obtain ⟨b,hb⟩ := ha
  have := bounds E i j
  have := bounds E a b
  apply (unique E (i := i) (j := j) (a := a) (b := b) ?_ ?_).1 <;>
    rcases hj with rfl | rfl | rfl <;>
    simp only [row,sig,Prod.ext_iff] at hb <;> omega

private theorem stored (is : List (Fin w)) (hn : is.Nodup) :
    ∃ g, Good 2 (is.flatMap (period E F)) g ∧
      (∀ y ∈ g.vers, ∃ i ∈ is, Written E i y) ∧
      ∀ i ∈ is, ∀ t, src E i t ∈ g.vers ∧ row E i t ∈ g.vers ∧ ∀ j,
        Hits g.le (g.past (row E i t)) (src E i j) (some (src E i j).1) ↔ F (i,j,t) = true := by
  induction is using List.reverseRecOn with
  | nil =>
    refine ⟨Graph.empty,⟨⟨Admissible.writerFirst_nil,fresh_nil _⟩,rfl⟩,?_,?_⟩ <;>
      simp [Graph.empty]
  | append_singleton is i ih =>
    obtain ⟨g,hg,vg,rg⟩ := ih (List.nodup_append'.mp hn).1
    have hi := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have fresh {y} (h : Written E i y) : y ∉ g.vers := by
      intro hy
      obtain ⟨a,ha,he⟩ := vg y hy
      exact hi (disjoint E h he ▸ ha)
    obtain ⟨p,hp,kp,vp,rp⟩ := put E i hg (fun t => fresh ⟨t,.inl rfl⟩)
      (List.finRange m) (List.nodup_finRange m)
    have hs (t) : sig E i t ∉ p.vers := by
      rw [vp,or_iff_right (fresh ⟨t,.inr (.inl rfl)⟩)]
      rintro ⟨j,_,he⟩
      exact ((bounds E i j).1.trans_le
        (Nat.le_add_right k (src E i t).1)).ne (Prod.mk.inj he).1.symm
    obtain ⟨b,hb,kb,vb,rb⟩ := broadcast E F i hp hs (by simp [rp])
      (List.finRange m) (List.nodup_finRange m)
    have hr (t) : row E i t ∉ b.vers := by
      rw [vb,vp,or_iff_right (fresh ⟨t,.inr (.inr rfl)⟩)]
      rintro (⟨j,_,he⟩ | ⟨j,_,he⟩)
      · exact ((bounds E i j).1.trans_le
          (Nat.le_add_right k (src E i t).1)).ne (Prod.mk.inj he).1.symm
      · exact ((bounds E i j).2.trans_le
          (Nat.le_add_right n (src E i t).2)).ne (Prod.mk.inj he).2.symm
    have hinj : Function.Injective (row E i) := by
      intro a t he
      exact (unique E (Nat.add_left_cancel (Prod.mk.inj he).1)
        (Nat.add_left_cancel (Prod.mk.inj he).2)).2
    obtain ⟨c,hc,kc,vc,_,rc⟩ := Cuts.saved hb k (row E i) hinj
      (fun _ => Nat.le_add_right _ _) hr (List.finRange m) (List.nodup_finRange m)
    have keep := (kp.trans kb).trans kc
    refine ⟨c,by simpa [period] using hc,?_,?_⟩
    · intro y hy
      rw [vc,vb,vp] at hy
      rcases hy with ((hy | ⟨j,_,rfl⟩) | ⟨j,_,rfl⟩) | ⟨j,_,rfl⟩
      · obtain ⟨a,ha,he⟩ := vg _ hy
        exact ⟨a,List.mem_append_left _ ha,he⟩
      · exact ⟨i,by simp,j,.inl rfl⟩
      · exact ⟨i,by simp,j,.inr (.inl rfl)⟩
      · exact ⟨i,by simp,j,.inr (.inr rfl)⟩
    intro a ha t
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨h₁,h₂,h₃⟩ := rg a ha t
      exact ⟨keep.sub h₁,keep.sub h₂,fun j => (keep.past _ h₂ _ _).trans (h₃ j)⟩
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨ht,he⟩ := rc t (by simp)
    refine ⟨kc.sub (kb.sub ((vp _).mpr (.inr ⟨t,by simp,rfl⟩))),ht,fun j => ?_⟩
    rw [he _ _ (bounds E a j).1,rb,selected]
    simp [show m+t.val ≠ j.val by omega]

/-- The input with `m` writers and `m` readers succeeds at depth two.
Every source and saved version is among the last `2*n` versions of its key.
A source occurs in the saved row of a reader in its round exactly when
the reader selected its signal. -/
theorem record :
    ∃ g, Good 2 (input E F) g ∧ ∀ i t,
      (src E i t).2 ∈ (versions (input E F) (src E i t).1).take (2*n) ∧
      (row E i t).2 ∈ (versions (input E F) (row E i t).1).take (2*n) ∧
      ∀ j, src E i j ∈ g.past (row E i t) ↔ F (i,j,t) = true := by
  obtain ⟨g,hg,vg,rg⟩ := stored E F (List.finRange w) (List.nodup_finRange w)
  have bound (x) (hx : x ∈ g.vers) : x.2 < 2*n := by
    obtain ⟨i,_,j,hj⟩ := vg x hx
    have := bounds E i j
    rcases hj with rfl | rfl | rfl
    · omega
    · simp only [sig]; omega
    · simp only [row]; omega
  have fresh (x) (hx : x ∈ g.vers) :
      x.2 ∈ (versions (input E F) x.1).take (2*n) := by
    apply source_fresh hg.adm.1.1 ((⟨x.1,Nat.lt_succ_self _⟩ : Fin (x.1+1)),
      (⟨x.2,bound x hx⟩ : Fin (2*n)))
    · intro v hv
      exact bound (x.1,v) ((vers_run hg.run _).mpr (mem_versions.mp hv))
    exact mem_versions.mpr ((vers_run hg.run x).mp hx)
  refine ⟨g,hg,fun i t => ?_⟩
  obtain ⟨hs,ht,he⟩ := rg i (by simp) t
  refine ⟨fresh _ hs,fresh _ ht,fun j => ?_⟩
  rw [← he,hits_key]
  exact ⟨fun h => ⟨_,h,rfl,hg.live.inv.refl (rg i (by simp) j).1⟩,
    fun ⟨_,hy,hk,hr⟩ => (hg.live.inv.past _).down hg.live.inv hy hk hr⟩

end IsolationMonitoring.Optimal.CC.Window.Bands
