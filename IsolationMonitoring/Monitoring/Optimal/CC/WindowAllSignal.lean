module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSend

/-!
# Signals on keys shared by several writers

When a session reads a new signal, CC can infer order edges to that signal.
These edges keep the old version rows and do not change marks for other keys.
`shared_send` gives the session marks for those keys after the selected reads.
It allows any earlier writers of the signal key.
`shared_send_absent` also preserves the absence of a mark on the signal key
when the source differs from the signal and cannot reach its writer.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Cuts

open History Staleness ManyKeys Tags OnlineChecker
open Txn (mem_writes writes)

variable {l : List (Arrival ℕ ℕ)} {d : ℕ} {g : Graph} {z : Version}

private theorem receive (hg : Good d l g) (hz : z.2 ∈ (versions l z.1).take d)
    (endz : ∀ y, g.le z y = true → y = z) (rs : List ℕ) :
    ∃ q, Good d (l ++ rs.map (fun u => Probes.read u z)) q ∧ q.vers = g.vers ∧
      (∀ y, y ≠ z → ∀ x k,
        Hits q.le (q.past y) x (some k) ↔ Hits g.le (g.past y) x (some k)) ∧
      (∀ u x k, Has g u x k → Has q u x k) ∧
      (∀ u x k, k ≠ z.1 →
        (Has q u x k ↔ Has g u x k ∨ u ∈ rs ∧ Hits g.le (g.past z) x (some k))) ∧
      (∀ x, (∀ u, ¬ Has g u x z.1) → ¬ Hits g.le (g.past z) x (some z.1) →
        ∀ u, ¬ Has q u x z.1) ∧
      ∀ u, u ∉ rs → (∀ x, ¬ Has g u x z.1) → ∀ x, ¬ Has q u x z.1 := by
  induction rs generalizing l g with
  | nil => exact ⟨g,by simpa using hg,rfl,by simp,by simp,by simp,fun _ h _ => h,
      fun _ _ h => h⟩
  | cons a rs ih =>
    let P := g.sess a ∪ g.past z
    let p := g.push a P ∅ (extend g.le P z)
    have hv := (vers_run hg.run z).mpr (mem_versions.mp (List.mem_of_mem_take hz))
    have hn : conflict g.le P z = false := by
      rw [Bool.eq_false_iff,ne_eq,conflict,decide_eq_true_eq]
      exact fun ⟨y,_,_,hy,he⟩ => hy (endz _ he)
    have hp : Good d (l ++ [Probes.read a z]) p := by
      refine ⟨stale_append_read_iff.mpr ⟨hg.adm,hz⟩,?_⟩
      rw [run_concat_of_some hg.run]
      unfold P at hn
      simp [Graph.step,Graph.parents,infer,hv,hn,p,P]
      rfl
    have ho : p.le = extend g.le P z := addWriter_empty _ _
    have ep : ∀ y, p.le z y = true → y = z := by
      rw [ho]
      exact fun y h => endz y ((extend_iff.mp h).elim id And.right)
    have same (F : Finset Version) (x k) (h : z ∉ F ∨ k ≠ z.1) :
        Hits p.le F x (some k) ↔ Hits g.le F x (some k) := by
      rw [ho,hits_key,hits_key]
      apply exists_congr
      intro y
      refine and_congr_right fun hy => and_congr_right fun he => ?_
      rw [extend_iff]
      apply or_iff_left
      rintro ⟨_,hr⟩
      obtain rfl := endz _ hr
      exact h.elim (fun e => e hy) (fun e => e he.symm)
    have past (y x k) (h : y ≠ z ∨ k ≠ z.1) :
        Hits p.le (p.past y) x (some k) ↔ Hits g.le (g.past y) x (some k) := by
      rw [show p.past y = _ from Graph.past_push _ _ _ _ _ _,ite_eq_right (by simp)]
      erw [hits_close hp.live.inv hp.live.acyclic]
      exact same _ _ _ (h.imp_left fun ne e => ne (endz _ (hg.live.inv.past_le e)))
    have mono (u x k) (h : Has g u x k) : Has p u x k := by
      unfold Has
      rw [show p.sess u = _ from Graph.sess_push _ _ _ _ _ _]
      erw [hits_close hp.live.inv hp.live.acyclic,ho]
      obtain ⟨y,hy,he,hr⟩ := hits_key.mp h
      refine hits_key.mpr ⟨y,?_,he,extend_iff.mpr (.inl hr)⟩
      by_cases e : u = a
      · subst u; simp [P,hy]
      · simp [e,hy]
    have row (u x k) (hk : k ≠ z.1) :
        Has p u x k ↔ Has g u x k ∨ u = a ∧ Hits g.le (g.past z) x (some k) := by
      unfold Has
      rw [show p.sess u = _ from Graph.sess_push _ _ _ _ _ _]
      erw [hits_close hp.live.inv hp.live.acyclic,same _ _ _ (.inr hk)]
      by_cases e : u = a
      · subst u; simp [P,hits_key,or_and_right,exists_or]
      · simp [e]
    obtain ⟨q,hq,ev,pr,sm,sr,neg,skip⟩ := ih hp (by rw [versions_concat]; exact hz) ep
    rw [List.map_cons,List.append_cons]
    refine ⟨q,hq,ev.trans (Finset.union_empty _),
      fun y ne x k => (pr _ ne x k).trans (past _ _ _ (.inl ne)),
      fun u x k h => sm _ _ _ (mono _ _ _ h),fun u x k hk => ?_,?_,?_⟩
    · rw [sr u x k hk,row u x k hk,past _ _ _ (.inr hk),List.mem_cons,or_and_right,or_assoc]
    swap
    · intro u hu miss
      simp only [List.mem_cons,not_or] at hu
      apply skip u hu.2
      intro x
      unfold Has
      rw [show p.sess u = _ from Graph.sess_push _ _ _ _ _ _,ite_eq_right hu.1]
      erw [hits_close hp.live.inv hp.live.acyclic]
      intro h
      obtain ⟨y,hy,hk,_⟩ := hits_key.mp h
      exact miss y (hits_key.mpr ⟨y,hy,hk,hg.live.inv.refl (hg.live.inv.sess_mem hy)⟩)
    intro x hrow hmiss
    have hm : ¬ Hits g.le P x (some z.1) := by
      obtain e := hrow a
      unfold Has at e
      simp [P,hits_key,or_and_right,exists_or] at e hmiss ⊢
      grind
    have no (F : Finset Version) (h : ¬ Hits g.le F x (some z.1)) :
        ¬ Hits p.le F x (some z.1) := by
      rw [ho]
      intro e
      obtain ⟨y,hy,hk,hr⟩ := hits_key.mp e
      exact h (hits_key.mpr ⟨y,hy,hk,(extend_iff.mp hr).resolve_right (fun v => hm v.1)⟩)
    apply neg x
    · intro u
      unfold Has
      rw [show p.sess u = _ from Graph.sess_push _ _ _ _ _ _]
      erw [hits_close hp.live.inv hp.live.acyclic]
      split
      · rw [Finset.union_empty]; exact no _ hm
      exact no _ (hrow u)
    rw [show p.past z = _ from Graph.past_push _ _ _ _ _ _,ite_eq_right (by simp)]
    erw [hits_close hp.live.inv hp.live.acyclic]
    exact no _ hmiss

/-- Assume a successful run at depth `d+1` and a new version `z`. Session `s`
writes `z`, then the sessions in `rs` read it. The run succeeds. Only `z` is new.
Earlier version rows keep their marks. On other keys the readers gain exactly
the writer's marks. For a source distinct from `z` that cannot reach the writer,
if no session has its mark on the signal key, no session gains that mark.
A session outside the participants with no marks on that key gains none. -/
theorem shared_send_absent (hg : Good (d+1) l g) (hz : z ∉ g.vers) (s : ℕ) (rs : List ℕ) :
    ∃ q, Good (d+1) (l ++ send s z rs) q ∧ q.vers = g.vers ∪ {z} ∧ Keeps g q ∧
      (∀ u x k, k ≠ z.1 → (Has q u x k ↔ Has g u x k ∨ u ∈ rs ∧ Has g s x k)) ∧
      (∀ x, x ≠ z → ¬ Reaches g s x → (∀ u, ¬ Has g u x z.1) →
        ∀ u, ¬ Has q u x z.1) ∧
      ∀ u, u ≠ s → u ∉ rs → (∀ x, ¬ Has g u x z.1) → ∀ x, ¬ Has q u x z.1 := by
  let p := g.push s (g.sess s) {z} g.le
  have hp := hg.write s hz
  obtain ⟨b,hb,_,kb,rb⟩ := send_marks hg hz s [] (by simp)
  have eb : b = p := Option.some.inj (hb.run.symm.trans hp.run)
  subst b
  have hrow (u x k) (hk : k ≠ z.1) : Has p u x k ↔ Has g u x k := by
    rw [rb]
    simp [Ne.symm hk]
    grind
  have hv : z.2 ∈ (versions (l ++ [writeAt s z]) z.1).take (d+1) := by
    rw [versions_concat,mem_writes.mp (show z ∈ writes (writeAt s z).txn by simp)]
    simp
  have he (y) (e : p.le z y = true) : y = z := by
    exact Finset.mem_singleton.mp ((addWriter_iff.mp e).resolve_left
      (fun h => hz (hg.live.inv.le_mem h).1)).1
  obtain ⟨q,hq,ev,pr,sm,sr,neg,skip⟩ := receive hp hv he rs
  have hr : p.past z = p.sess s := by simp [p,Graph.past_push,Graph.sess_push]
  rw [send,List.append_cons]
  refine ⟨q,hq,ev,⟨fun _ hy => ev.symm ▸ kb.sub hy,?_,
    fun u x k h => sm _ _ _ (kb.sess u x k h)⟩,fun u x k hk => ?_,?_,?_⟩
  · intro y hy x k
    exact (pr y (fun e => hz (e ▸ hy)) x k).trans (kb.past y hy x k)
  · rw [sr _ _ _ hk,hr,hrow _ _ _ hk,← hrow s x k hk]
    rfl
  · intro x ne miss absent
    have hn (u) : ¬ Has p u x z.1 := by simp [rb,ne,miss,absent]
    exact neg x hn (by rw [hr]; exact hn s)
  · intro u ne hn absent
    apply skip u hn
    intro x
    rw [rb]
    simp [ne,absent]

/-- Assume a successful run at depth `d+1` and a new version `z`.
Session `s` writes `z`, then each session of `rs` reads it. The run succeeds
at this depth. Only `z` is new and all earlier version rows keep their marks.
For keys other than the signal key, the readers gain exactly the writer's marks. -/
theorem shared_send (hg : Good (d+1) l g) (hz : z ∉ g.vers) (s : ℕ) (rs : List ℕ) :
    ∃ q, Good (d+1) (l ++ send s z rs) q ∧ q.vers = g.vers ∪ {z} ∧ Keeps g q ∧
      ∀ u x k, k ≠ z.1 → (Has q u x k ↔ Has g u x k ∨ u ∈ rs ∧ Has g s x k) := by
  obtain ⟨q,hq,ev,k,r,_⟩ := shared_send_absent hg hz s rs
  exact ⟨q,hq,ev,k,r⟩

end IsolationMonitoring.Optimal.CC.Window.Cuts
