module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewLive
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowTags

/-!
# Test two writes of one transaction

A key mark from a version in its own row tests a write by the same transaction.
The path to that write and the return path must both have length zero.
The other write can be outside the window.

`diagonal_probe` reads the source in session 1 and tests the resulting session mark.
Sessions 2 and 3 supply two new writes. The input uses only session 0.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History ManyKeys Relation OnlineChecker Staleness Tags
open Txn (writes mem_writes)

variable {d k : ℕ} {g : Graph} {l : List (Arrival ℕ ℕ)} {x b c : Version} {u : TxnId}

/-- In a successful full run on `Admissible.stale d`, suppose `u` writes `x`.
The mark from `x` to key `k` in the past of `x` holds exactly when `u` writes `k`. -/
theorem diagonal (h : Good d l g) (hx : Writer (ofTrace l) x u) :
    Hits g.le (g.past x) x (some k) ↔ ∃ v, ((ofTrace l).txn u).lastWrite k = some v := by
  rw [hits_via h.live.inv h.live.acyclic hx hx]
  constructor
  · rintro ⟨z,w,hw,hp,_,hq⟩
    obtain rfl := Acyclic.antisymm h.live.acyclic hp
      (ReflTransGen.mono (fun _ _ e => Or.inl e) _ _ hq)
    exact ⟨w,lastWrite_of_writer? hw⟩
  · rintro ⟨v,hv⟩
    exact ⟨u,v,(writer?_eq_some_iff h.adm.1.1).mpr ⟨mem_of_writer? hx,hv⟩,
      .refl,by simp,.refl⟩

private theorem unused (h : Good d l g) (hb : b ∉ g.vers) : Unused l b := by
  intro a ha
  refine ⟨fun he => hb ?_,fun hw => hb ((vers_run h.run _).mpr ⟨a,ha,hw⟩)⟩
  exact (vers_run h.run _).mpr (readsResolved_ofTrace_iff.mp h.adm.1.readsResolved a ha b he)

private theorem test_tag (h : Good (d+1) l g)
    (hs : ∀ a ∈ l, a.sid < 2) (hb : b ∉ g.vers) (hc : c ∉ g.vers)
    (hx : x.2 ∈ (versions l x.1).take d) (hk : c.1 = x.1) (hne : x.1 ≠ b.1) :
    Admissible.stale (d+1) (l ++ test 2 1 x b c) ∧
      (ofTrace (l ++ test 2 1 x b c) ⊨ .cc ↔ ¬ Hits g.le (g.sess 1) x (some b.1)) := by
  have hcb : c ≠ b := fun e => hne (hk.symm.trans (congrArg Prod.fst e))
  have hcx : c ≠ x := by
    rintro rfl
    exact hc ((vers_run h.run _).mpr (mem_versions.mp (List.mem_of_mem_take hx)))
  have he := h.live.empty_session (s := 2) fun a ha => (hs a ha).ne
  let p := g.push 2 (g.sess 2) {b} g.le
  have hp := h.write 2 hb
  have hv : b.2 ∈ (versions (l ++ [writeAt 2 b]) b.1).take (d+1) := by
    rw [versions_concat,mem_writes.mp (show b ∈ writes (writeAt 2 b).txn by simp)]
    simp
  obtain ⟨p',hp',hi,eq⟩ := h.live.independent_write he (unused h hb) (show 1 ≠ 2 by decide)
  obtain rfl : p' = p := Option.some.inj (hp'.run.symm.trans hp.run)
  let q := p.push 1 (p.sess 1 ∪ {b}) ∅ (extend p.le (p.sess 1 ∪ {b}) b)
  have hq : Good (d+1) (l ++ [writeAt 2 b] ++ [Probes.read 1 b]) q :=
    ⟨stale_append_read_iff.mpr ⟨hp.adm,hv⟩,(hp.live.read_independent hi 1).run⟩
  have hc' : c ∉ q.vers := by simp [q,p,Graph.push,hc,hcb]
  have ht : q.sess 3 = ∅ := by
    apply hq.live.empty_session
    intro a ha
    simp only [List.mem_append,List.mem_singleton] at ha
    rcases ha with (ha | rfl) | rfl
    · exact (Nat.lt_succ_of_lt (hs a ha)).ne
    · exact Nat.ne_of_lt (Nat.lt_succ_self 2)
    · exact (show 1 ≠ 3 by decide)
  have hw : Admissible.stale (d+1) (l ++ test 2 1 x b c) := by
    rw [test,List.append_cons,List.append_cons,List.append_cons]
    have ha := (unused hq hc').adm_readWrite hq.live.adm 3 hcb
    refine stale_append_read_iff.mpr ⟨Admissible.stale_iff.mpr ⟨ha.1,ha.2.1,
      fresh_concat.mpr ⟨hq.adm.2,?_⟩⟩,?_⟩
    · have hv' : b.2 ∈
          (versions (l ++ [writeAt 2 b] ++ [Probes.read 1 b]) b.1).take (d+1) := by
        rw [versions_concat]
        exact hv
      simpa using hv'
    · have hb' : (writeAt 2 b).txn.lastWrite x.1 = none := by
        simp [writeAt,Txn.lastWrite,Txn.bufAux,hne]
      have hc'' := mem_writes.mp (show c ∈ writes (readWriteAt 3 b c).txn by simp)
      rw [hk] at hc''
      rw [versions_concat,versions_concat,versions_concat,hc'',hb']
      simpa [Probes.read,Txn.lastWrite,Txn.bufAux] using (Or.inr hx : x.2 = c.2 ∨ _)
  have hxb : p.le x b ≠ true := fun e => hne (congrArg Prod.fst (hi.below x e))
  have hoff : q.le x b = true ↔ Hits g.le (g.sess 1) x (some b.1) := by
    have hm : Hits p.le (p.sess 1) x (some b.1) ↔ Hits g.le (g.sess 1) x (some b.1) := by
      rw [eq]
      exact hits_old (W := {b}) fun y hy e =>
        hb (Finset.mem_singleton.mp e ▸ h.live.inv.sess_mem hy)
    rw [← hm,hits_key]
    change addWriter _ _ ∅ x b = true ↔ _
    rw [addWriter_empty,extend_apply,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      or_iff_right hxb,and_iff_left (hp.live.inv.refl hi.mem)]
    simp [hxb,or_and_right,exists_or]
  have fail : checker.run (l ++ test 2 1 x b c) = none ↔ Hits g.le (g.sess 1) x (some b.1) := by
    rw [test,List.append_cons,List.append_cons]
    exact (hq.live.order_probe ht (unused hq hc') hk hcx hcb).trans hoff
  refine ⟨hw,?_⟩
  rw [← monitors_writerFirst _ hw.1,verdictAfter_eq_true_iff,← fail]
  cases checker.run (l ++ test 2 1 x b c) <;> simp
  · rfl
  · exact ⟨_,rfl⟩

/-- Let a successful input in `Admissible.stale (d+1)` use only session 0.
Let `u` write `x` among the last `d` versions of its key. Take two unwritten pairs
`b,c`, with `c` on the key of `x` and `b` on another key. Session 1 reads `x`.
Session 2 writes `b` and session 1 reads it. Session 3 reads `b`, writes `c`
and then reads `x`. The extension is admissible. It satisfies CC exactly when
`u` did not write the key of `b`. -/
theorem diagonal_probe (h : Good (d+1) l g) (hs : ∀ a ∈ l, a.sid = 0)
    (hb : b ∉ g.vers) (hc : c ∉ g.vers) (hu : Writer (ofTrace l) x u)
    (hx : x.2 ∈ (versions l x.1).take d) (hk : c.1 = x.1) (hne : x.1 ≠ b.1) :
    let r := l ++ Probes.read 1 x :: test 2 1 x b c
    Admissible.stale (d+1) r ∧
      (ofTrace r ⊨ .cc ↔ ¬ ∃ v, ((ofTrace l).txn u).lastWrite b.1 = some v) := by
  have he := h.live.empty_session (s := 1) fun a ha => by rw [hs a ha]; exact Nat.zero_ne_one
  let p := g.push 1 (g.past x) ∅ g.le
  have hp : Good (d+1) (l ++ [Probes.read 1 x]) p := by
    refine ⟨stale_append_read_iff.mpr ⟨h.adm,List.take_subset_take_left _ (Nat.le_succ d) hx⟩,?_⟩
    rw [run_concat_of_some h.run,h.live.first_step (a := Probes.read 1 x) he
      (reads_read _ _),writes_read]
    rfl
  have he' : p.sess 1 = g.past x := by
    simpa [p,Graph.sess_push,addWriter_empty] using (h.live.inv.past x).closed h.live.inv
  have hs' : ∀ a ∈ l ++ [Probes.read 1 x], a.sid < 2 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [hs a ha]; omega
    · rw [List.mem_singleton.mp ha,sid_read]; omega
  have hx' : x.2 ∈ (versions (l ++ [Probes.read 1 x]) x.1).take d := by
    rw [versions_concat]
    exact hx
  have hv : p.vers = g.vers := by simp [p,Graph.push]
  have ho : p.le = g.le := addWriter_empty _ _
  have ht := test_tag hp hs' (hv.symm ▸ hb) (hv.symm ▸ hc) hx' hk hne
  rw [he',ho,diagonal h hu] at ht
  rw [List.append_cons]
  exact ht

end IsolationMonitoring.Optimal.CC.Window.Few
