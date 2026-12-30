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
  have ht := hp.test_tag hs' (show 1 < 2 by decide) (hv.symm ▸ hb) (hv.symm ▸ hc) hx' hk hne
  rw [Has,he',ho,diagonal h hu] at ht
  rw [List.append_cons]
  exact ht

end IsolationMonitoring.Optimal.CC.Window.Few
