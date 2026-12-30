module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewBlind
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeAll

/-!
# A lower bound from two blind writes

Session 0 writes two rows that differ at each key. One read in that session tests a
coordinate of the second row. At depth two, the read can name either written value.
The test works at each level from RA through SER.

`needsBits_values` gives half the bit length of the value alphabet, rounded up.
`needsBits_rows` also uses the number of keys. Both results require correctness on
all of `Admissible.stale d`. The codes count states there with the given name limits.
At depth two, `growth_gap` excludes every constant factor and additive constant
for the update bound, even with fixed positive key and session limits.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open History OnlineChecker SingleSession CC.Window.Few SI.Front

variable {d K V S b a : ℕ} {I : Level}

/-- Let the rows differ at every key. At depth at least two, session 0 can write
both rows and read either value of key `k`. At each level from RA to SER this
input in `stale d` satisfies the level exactly for the second value. -/
theorem row_probe (hi : .ra ≤ I) (hd : 2 ≤ d) {x y : Fin K → ℕ}
    (hne : ∀ k, x k ≠ y k) (k : Fin K) {v : ℕ} (hv : v = x k ∨ v = y k) :
    let l := [blind x, blind y, readOne k.val v]
    Admissible.stale d l ∧ (ofTrace l ⊨ I ↔ y k = v) := by
  obtain ⟨h, e⟩ := blind_probe hne k hv
  have hs : SingleSession [blind x, blind y, readOne k.val v] := by
    refine ⟨0, ?_⟩
    simp [blind, writeFun, readOne]
  exact ⟨h.mono hd, (sat_iff_sat hs hi (by decide : Level.ra ≤ .cc)).trans e⟩

private theorem row_names {x : Fin K → ℕ} (hx : ∀ k, x k < V) (hs : 1 ≤ S) :
    NamesBelow S K V [blind x] := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  refine ⟨hs, ?_⟩
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
  have h := List.mem_range.mp hk
  exact ⟨h, by simpa [Op.val, h] using hx ⟨k,h⟩⟩

private theorem rows {x y : Fin K → ℕ} (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : 1 ≤ K)
    (hx : ∀ k, x k < V) (hy : ∀ k, y k < V) (hne : ∀ k, x k ≠ y k) :
    Admissible.stale d [blind x, blind y] ∧ NamesBelow S K V [blind x, blind y] := by
  have h := (blind_probe hne ⟨0,hk⟩ (.inl rfl)).1
  exact ⟨(h.mono hd).of_prefix (List.prefix_append [blind x, blind y] [_]),
    (namesBelow_append (l₁ := [blind x]) (l₂ := [blind y])).mpr
      ⟨row_names hx hs, row_names hy hs⟩⟩

/-- Let `2 ≤ d`, `1 ≤ K` and `1 ≤ S`. Each checker correct for any fixed level from RA
through SER on all of `stale d` needs at least `⌈(clog₂ V)/2⌉` bits on the inputs
there with `NamesBelow S K V`. The writes and the test read use key 0 and session 0. -/
theorem needsBits_values (hi : .ra ≤ I) (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) :
    NeedsBits I (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      ((Nat.clog 2 V + 1) / 2) := by
  intro C hc b hb
  obtain ⟨enc, inj⟩ := hb
  let w (x : Fin V) := blind (fun _ : Fin 1 => x.val)
  have one (x : Fin V) : Admissible.stale d [w x] ∧ NamesBelow S K V [w x] := by
    refine ⟨?_, (row_names (x := fun _ : Fin 1 => x.val) (fun _ => x.isLt) hs).mono
      le_rfl hk le_rfl⟩
    exact ⟨(oneSessionOneKey_writes (List.nodup_singleton x.val)).1,
      fresh_of_extReads_eq_nil (fun a ha => (writeOnly_writes [x.val] a ha).2.2)⟩
  have two (x y : Fin V) (h : x ≠ y) :
      Admissible.stale d [w x, w y] ∧ NamesBelow S K V [w x, w y] := by
    have t := rows (x := fun _ : Fin 1 => x.val) (y := fun _ => y.val) hd hs le_rfl
      (fun _ => x.isLt) (fun _ => y.isLt) (fun _ => Fin.val_ne_of_ne h)
    exact ⟨t.1, t.2.mono le_rfl hk le_rfl⟩
  let code (x : Fin V) := (enc (C.run [w x]), enc (C.run [w x, w x]))
  have hinj : Function.Injective code := by
    intro x y he
    by_contra hn
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    have e := inj _ _ (one x) (one y) e₁
    have ex : C.run [w x, w x] = C.run [w y, w x] := run_append_of_run_eq e [w x]
    have ey : C.run [w x, w y] = C.run [w y, w y] := run_append_of_run_eq e [w y]
    have hxy : ∀ _ : Fin 1, x.val ≠ y.val := fun _ => Fin.val_ne_of_ne hn
    obtain ⟨ha,ea⟩ := row_probe (x := fun _ => x.val) (y := fun _ => y.val)
      hi hd hxy 0 (.inr rfl)
    obtain ⟨hb,eb⟩ := row_probe (x := fun _ : Fin 1 => y.val) (y := fun _ => x.val)
      hi hd (fun k => (hxy k).symm) 0 (.inl rfl)
    refine hc.not_distinguishable_of_run_eq (inj _ _ (two x y hn) (two y x (Ne.symm hn)) ?_)
      ⟨[readOne 0 y.val],ha,hb,fun h => hxy 0 (eb.mp (h.mp (ea.mpr rfl)))⟩
    rw [ey, ← ex]
    exact e₂.symm
  have hv : V ≤ 2 ^ (2*b) := by
    simpa [Nat.two_mul, Nat.pow_add] using Fintype.card_le_of_injective code hinj
  have := Nat.clog_le_of_le_pow hv
  omega

/-- Suppose `2 ≤ d`, `1 ≤ K`, `1 ≤ S` and `a+2 ≤ V`. Let a checker monitor a level
from RA through SER on all of `stale d`. A code on that set with `NamesBelow S K V`
satisfies this bound on the number of rows. Both rows and the probe use session 0. -/
theorem rows_card (hi : .ra ≤ I) (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : a+2 ≤ V)
    (C : OnlineChecker ℕ ℕ) (hc : C.Monitors I (Admissible.stale d))
    (hh : C.UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    (a+1)^K ≤ (2^b * (K+1)^K) * 2^b := by
  obtain ⟨enc,henc⟩ := hh
  let old (x : Table (Fin K) a) (k : Fin K) := (x k).val
  let new (s : Finset (Fin K)) (y : Table (Fin K) a) (k : Fin K) :=
    if k ∈ s then (y k).val else a+1
  let f x := enc (C.run [blind (old x)])
  let g x s y := enc (C.run [blind (old x),blind (new s y)])
  have diff {s x y} (ha : Avoids s x y) (k : Fin K) : old x k ≠ new s y k := by
    unfold old new
    split
    · exact fun e => ha _ ‹_› (Fin.ext e)
    · exact (x k).isLt.ne
  have both {s x y} (ha : Avoids s x y) :=
    rows (V := V) hd hs hk (fun k => by unfold old; omega)
      (fun k => by unfold new; split <;> omega) (diff ha)
  have first (x : Table (Fin K) a) :=
    CC.Window.within_prefix (both (s := ∅) (x := x) (y := x) (by simp [Avoids]))
      (List.prefix_append [blind (old x)] [blind (new ∅ x)])
  have step (x w s y) (he : f x = f w) (_ : Avoids s x y) (_ : Avoids s w y) :
      g x s y = g w s y :=
    congrArg enc (run_append_of_run_eq (henc _ _ (first x) (first w) he) [blind (new s y)])
  have sep (x w s y z) (ha : Avoids s x y) (hb : Avoids s w z) (he : g x s y = g w s z) :
      Avoids s w y := by
    intro k hmem ek
    have eq : new s y k = old w k := by simp [new,old,hmem,ek]
    obtain ⟨h₁,e₁⟩ := row_probe hi hd (diff ha) k (.inr rfl)
    obtain ⟨h₂,e₂⟩ := row_probe hi hd (diff hb) k (.inl eq)
    exact hc.not_distinguishable_of_run_eq (henc _ _ (both ha) (both hb) he)
      ⟨[readOne k.val (new s y k)],h₁,h₂,fun e =>
        diff hb k (eq.symm.trans (e₂.mp (e.mp (e₁.mpr rfl))).symm)⟩
  simpa using two_codes f g step sep

/-- Under the conditions of `rows_card`, each checker correct on all of `stale d`
for a level from RA through SER needs this many bits there with `NamesBelow S K V`.
The counted writes and the read probe use session 0. -/
theorem needsBits_rows (hi : .ra ≤ I) (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S)
    (hv : a+2 ≤ V) :
    NeedsBits I (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      ((Nat.clog 2 ((a+1)^K) - Nat.clog 2 ((K+1)^K) + 1) / 2) := by
  intro C hc b hb
  have h := rows_card hi hd hk hs hv C hc hb
  have h' := h.trans (Nat.mul_le_mul_right (2^b) (Nat.mul_le_mul_left (2^b)
    (Nat.le_pow_clog Nat.one_lt_two ((K+1)^K))))
  rw [← Nat.pow_add, ← Nat.pow_add] at h'
  have := Nat.clog_le_of_le_pow h'
  omega

private theorem log_gap (u v : ℕ) :
    ∃ N, ∀ V ≥ N, u * Nat.clog 2 (Nat.clog 2 V+3) + v < Nat.clog 2 V := by
  let a := 2*(2*u+v+3)+2
  refine ⟨2^(2^a),fun V hv => ?_⟩
  let x := Nat.clog 2 V
  let y := Nat.clog 2 (x+3)
  let n := (y-1)/2
  have hy : a ≤ y := by
    have h : 2^a ≤ x := by
      have := Nat.clog_mono_right 2 hv
      rwa [Nat.clog_pow _ _ Nat.one_lt_two] at this
    have := Nat.clog_mono_right 2 (h.trans (Nat.le_add_right x 3))
    rwa [Nat.clog_pow _ _ Nat.one_lt_two] at this
  have hn : 2*u+v+3 ≤ n+1 := by unfold a at hy; unfold n; omega
  have ht : y ≤ 2*(n+1) := by unfold n; omega
  have h₁ : u*y + v + 3 ≤ (n+1)*(n+1) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hn)
    have hm := Nat.mul_le_mul_left u ht
    rw [← Nat.mul_assoc,Nat.mul_comm u 2] at hm
    have hp := Nat.mul_le_mul_left (v+3) (show 1 ≤ n+1 by omega)
    rw [Nat.mul_one] at hp
    rw [Nat.add_assoc (2*u),Nat.add_mul]
    omega
  have h₂ : (n+1)*(n+1) ≤ 2^(2*n) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
  have h₃ : 2^(2*n) < x+3 := Nat.pow_lt_of_lt_clog (by
    change 2*n < y
    unfold a at hy
    unfold n
    omega)
  change u*y + v < x
  omega

/-- Fix positive key and session limits and constants `c,c'`. For every sufficiently
large value limit, no checker correct on all of `stale 2` at a level from RA through
SER can use `c * allDepthGrowth 2 K V S + c'` bits there with `NamesBelow S K V`.
The writes and the probe in the lower bound use key 0 and session 0. -/
theorem growth_gap (hk : 1 ≤ K) (hs : 1 ≤ S) (c c' : ℕ) :
    ∃ N, 2 ≤ N ∧ ∀ V ≥ N, ∀ I : Level, .ra ≤ I →
      ∀ C : OnlineChecker ℕ ℕ, C.Monitors I (Admissible.stale 2) →
        ¬ C.UsesBits (fun l => Admissible.stale 2 l ∧ NamesBelow S K V l)
          (c * allDepthGrowth 2 K V S + c') := by
  obtain ⟨N,hN⟩ := log_gap (2*c*(K*2)) (2*(c*pathCost 2 K S+c'))
  refine ⟨max N 2, le_max_right _ _, fun V hv I hi C hc hb => ?_⟩
  have h := needsBits_values hi le_rfl hk hs C hc _ hb
  have hV := (le_max_right N 2).trans hv
  have lt : 2 * (c * allDepthGrowth 2 K V S + c') < Nat.clog 2 V := by
    apply lt_of_eq_of_lt _ (hN V ((le_max_left _ _).trans hv))
    simp only [allDepthGrowth, Nat.not_succ_le_self, ite_false, growth, nameCost,
      min_eq_left hV, ite_true]
    ring
  omega

end IsolationMonitoring.Optimal.Blind
