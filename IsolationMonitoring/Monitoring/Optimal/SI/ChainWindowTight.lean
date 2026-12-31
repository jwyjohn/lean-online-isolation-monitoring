module

public import IsolationMonitoring.Monitoring.Optimal.SI.ChainWindowBits
public import IsolationMonitoring.Monitoring.Optimal.Blind.Values

/-!
# Tight value bounds for the one-key chain window checker

`needsBits_values` gives a logarithmic lower bound for every checker with key type
`Unit` that is correct on all stale inputs. The proof uses two blind writes and a
read probe. `monitors_tightBits` combines this bound with the finite code of the
chain window checker.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.ChainWindow

open History Staleness SingleSession
open Optimal.SI.OneKey

variable {d V S b : ℕ} {I : Level}

private def writeAt (x : ℕ) : Arrival Unit ℕ := ⟨0, ⟨[.write () x]⟩⟩

private def readAt (v : ℕ) : Arrival Unit ℕ := ⟨0, ⟨[.read () v]⟩⟩

private theorem write_pair_stale {x y : ℕ} (hxy : x ≠ y) :
    Admissible.stale d [writeAt x, writeAt y] := by
  refine ⟨?_, ?_⟩
  · apply Admissible.writerFirst_of_extReads_eq_nil
    · rw [differentiated_ofTrace_iff]
      simp [writeAt, Txn.lastWrite, Txn.bufAux]
      exact fun h => hxy h.symm
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨by change Txn.intConsAux (fun _ => none) [.write () x] = true; rfl, by rfl⟩
      · rcases List.mem_singleton.mp ha with rfl
        exact ⟨by change Txn.intConsAux (fun _ => none) [.write () y] = true; rfl, by rfl⟩
  · apply OnlineChecker.fresh_of_extReads_eq_nil
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · rcases List.mem_singleton.mp ha with rfl
      rfl

private theorem write_read_stale {x y v : ℕ} (hxy : x ≠ y) (hv : v = x ∨ v = y)
    (hd : 2 ≤ d) :
    Admissible.stale d [writeAt x, writeAt y, readAt v] := by
  have hp := write_pair_stale (d := d) hxy
  have hmem : v ∈ (versions [writeAt x, writeAt y] ()).take d := by
    rcases hv with rfl | rfl
    · change v ∈ List.take d [y, v]
      rw [List.take_of_length_le (by simp; omega)]
      simp
    · change v ∈ List.take d [v, x]
      rw [List.take_of_length_le (by simp; omega)]
      simp
  simpa [readAt] using (stale_append_read_iff.mpr ⟨hp, hmem⟩)

private theorem write_read_probe {x y v : ℕ} (hxy : x ≠ y) (hv : v = x ∨ v = y)
    (hi : .ra ≤ I) (hd : 2 ≤ d) :
    Admissible.stale d [writeAt x, writeAt y, readAt v] ∧
      (ofTrace [writeAt x, writeAt y, readAt v] ⊨ I ↔ y = v) := by
  have hl := write_read_stale (d := d) hxy hv hd
  refine ⟨hl, ?_⟩
  have hs : SingleSession [writeAt x, writeAt y, readAt v] := by
    refine ⟨0, ?_⟩
    intro a ha
    simp [writeAt, readAt] at ha ⊢
    rcases ha with rfl | ha
    · rfl
    · rcases ha with rfl | ha
      · rfl
      · rcases ha with rfl
        rfl
  rw [sat_iff_execAll hs hl.1.differentiated hl.1.wellFormed hi]
  simp [execAll, Txn.exec, runOps, writeAt, readAt]

private theorem write_single_stale {x : ℕ} :
    Admissible.stale d [writeAt x] := by
  refine ⟨Admissible.writerFirst_of_extReads_eq_nil ?_ ?_, ?_⟩
  · rw [differentiated_ofTrace_iff]
    simp [writeAt]
  · intro a ha
    rcases List.mem_singleton.mp ha with rfl
    constructor
    · change Txn.intConsAux (fun _ => none) [.write () x] = true
      rfl
    · rfl
  · apply OnlineChecker.fresh_of_extReads_eq_nil
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    rfl

/--
For `hi : .ra ≤ I`, `d ≥ 2` and `S ≥ 1`, every checker with key type `Unit`
that monitors `I` on all of `Admissible.stale d` needs
`(Nat.clog 2 V + 1) / 2` bits on `Within d V S`.
-/
theorem needsBits_values (hi : .ra ≤ I) (hd : 2 ≤ d) (hs : 1 ≤ S) :
    OnlineChecker.NeedsBits I (Admissible.stale d) (Within d V S)
      ((Nat.clog 2 V + 1) / 2) := by
  intro C hc b hb
  obtain ⟨enc, hinj⟩ := hb
  let w (x : Fin V) := writeAt x.val
  have one (x : Fin V) : Within d V S [w x] := by
    refine ⟨write_single_stale, ?_⟩
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    constructor
    · change 0 < S
      omega
    · intro o ho
      simp [w, writeAt] at ho
      subst o
      exact x.isLt
  have two (x y : Fin V) (hxy : x ≠ y) : Within d V S [w x, w y] := by
    refine ⟨write_pair_stale (d := d) (Fin.val_ne_of_ne hxy), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · constructor
      · change 0 < S
        omega
      · intro o ho
        simp [w, writeAt] at ho
        subst o
        exact x.isLt
    · rcases List.mem_singleton.mp ha with rfl
      constructor
      · change 0 < S
        omega
      · intro o ho
        simp [w, writeAt] at ho
        subst o
        exact y.isLt
  let code (x : Fin V) := (enc (C.run [w x]), enc (C.run [w x, w x]))
  have code_inj : Function.Injective code := by
    intro x y he
    by_contra hxy
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    have e := hinj _ _ (one x) (one y) e₁
    have ex : C.run [w x, w x] = C.run [w y, w x] :=
      OnlineChecker.run_append_of_run_eq e [w x]
    have ey : C.run [w x, w y] = C.run [w y, w y] :=
      OnlineChecker.run_append_of_run_eq e [w y]
    have hxy' : x.val ≠ y.val := Fin.val_ne_of_ne hxy
    obtain ⟨ha, ea⟩ := write_read_probe (d := d) hxy' (.inr rfl) hi hd
    obtain ⟨hb', eb⟩ := write_read_probe (d := d) (Ne.symm hxy') (.inl rfl) hi hd
    refine hc.not_distinguishable_of_run_eq
      (hinj _ _ (two x y hxy) (two y x (Ne.symm hxy)) ?_)
      ⟨[readAt y.val], ha, hb', ?_⟩
    · rw [ey, ← ex]
      exact e₂.symm
    · intro h
      exact hxy' (eb.mp (h.mp (ea.mpr rfl)))
  have hV : V ≤ 2 ^ (2 * b) := by
    simpa [Nat.two_mul, Nat.pow_add] using Fintype.card_le_of_injective code code_inj
  have hcV := Nat.clog_le_of_le_pow hV
  omega

private theorem clog_succ_le (V : ℕ) :
    Nat.clog 2 (V + 1) ≤ Nat.clog 2 V + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_succ]
  have hv := Nat.le_pow_clog Nat.one_lt_two V
  have hp := Nat.two_pow_pos (Nat.clog 2 V)
  omega

/--
For `hi : .si ≤ I`, `d ≥ 2` and `S ≥ 1`, the Unit-key chain window checker
monitors `I` on all stale inputs. Its lower bound is
`(Nat.clog 2 V + 1) / 2`, its factor is `2 * (4 * d + 3 * S)`,
and its additive term is
`4 * d + 3 * S + S * Nat.clog 2 (S + 1) + (d + S) ^ 2 + 1`.
The compared correct checkers also have key type `Unit` and are correct on all
of `Admissible.stale d`.
-/
theorem monitors_tightBits (hi : .si ≤ I) (hd : 2 ≤ d) (hs : 1 ≤ S) :
    (checker (ν := ℕ) d).Monitors I (Admissible.stale d) ∧
    (checker (ν := ℕ) d).TightBits I (Admissible.stale d)
      (fun (V : ℕ) l => Within d V S l)
      (fun V => (Nat.clog 2 V + 1) / 2) (2 * (4 * d + 3 * S))
      (4 * d + 3 * S + S * Nat.clog 2 (S + 1) + (d + S) ^ 2 + 1) := by
  refine ⟨monitors d hi, ?_⟩
  constructor
  · intro V
    apply (usesBits d V S).mono_bits
    unfold bits
    dsimp
    have h₁ := clog_succ_le V
    have h₂ : Nat.clog 2 V + 1 ≤
        2 * ((Nat.clog 2 V + 1) / 2) + 1 := by omega
    have h₃ : (4 * d + 3 * S) * Nat.clog 2 (V + 1) ≤
        (4 * d + 3 * S) * (2 * ((Nat.clog 2 V + 1) / 2) + 1) :=
      Nat.mul_le_mul_left _ (h₁.trans h₂)
    have hA : 0 < 4 * d + 3 * S := by omega
    calc
      _ ≤ 1 + (4 * d + 3 * S) *
          (2 * ((Nat.clog 2 V + 1) / 2) + 1) +
          (S * Nat.clog 2 (S + 1) + (d + S) ^ 2) := by omega
      _ = _ := by ring
  · intro V
    exact needsBits_values (by exact (by decide : Level.ra ≤ Level.si).trans hi) hd hs

end IsolationMonitoring.Optimal.SI.ChainWindow
