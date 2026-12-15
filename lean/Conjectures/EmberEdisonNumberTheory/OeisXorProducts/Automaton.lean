import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Finite-state recognition of the XOR equation among three ordinary products.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026b/carryless_automata.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisXorProducts

open Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic

/-- Three ordinary multiplication carries. -/
abbrev XorCarryState (a b c : Nat) : Type :=
  Fin (a + 1) × Fin (b + 1) × Fin (c + 1)

theorem carry_step_bound (k carry : Nat) (hcarry : carry ≤ k) (bit : Bool) :
    (carry + bitNat bit * k) / 2 ≤ k := by
  cases bit <;> simp [bitNat] <;> omega

theorem xor_add_two (u v x y : Nat) :
    Nat.xor (u + 2 * x) (v + 2 * y) =
      Nat.xor (u % 2) (v % 2) +
        2 * Nat.xor (u / 2 + x) (v / 2 + y) := by
  rw [← Nat.mod_add_div (Nat.xor (u + 2 * x) (v + 2 * y)) 2]
  have hmod :
      Nat.xor (u + 2 * x) (v + 2 * y) % 2 =
        Nat.xor ((u + 2 * x) % 2) ((v + 2 * y) % 2) := by
    simpa [pow_one] using
      (Nat.xor_mod_two_pow (a := u + 2 * x) (b := v + 2 * y) (n := 1))
  have hdiv :
      Nat.xor (u + 2 * x) (v + 2 * y) / 2 =
        Nat.xor ((u + 2 * x) / 2) ((v + 2 * y) / 2) :=
    Nat.xor_div_two
  rw [hmod, hdiv]
  have hu_mod : (u + 2 * x) % 2 = u % 2 := by omega
  have hv_mod : (v + 2 * y) % 2 = v % 2 := by omega
  have hu_div : (u + 2 * x) / 2 = u / 2 + x := by omega
  have hv_div : (v + 2 * y) / 2 = v / 2 + y := by omega
  rw [hu_mod, hv_mod, hu_div, hv_div]

theorem add_two_eq_add_two_iff {p q r s : Nat} (hp : p < 2) (hr : r < 2) :
    p + 2 * q = r + 2 * s ↔ p = r ∧ q = s := by
  omega

theorem xor_add_two_eq_add_two_iff (u v w x y z : Nat) :
    Nat.xor (u + 2 * x) (v + 2 * y) = w + 2 * z ↔
      Nat.xor (u % 2) (v % 2) = w % 2 ∧
        Nat.xor (u / 2 + x) (v / 2 + y) = w / 2 + z := by
  rw [xor_add_two]
  have hw : w + 2 * z = w % 2 + 2 * (w / 2 + z) := by omega
  rw [hw]
  have hlow : Nat.xor (u % 2) (v % 2) < 2 := by
    simpa using
      (Nat.xor_lt_two_pow (n := 1) (Nat.mod_lt u (by decide)) (Nat.mod_lt v (by decide)))
  exact add_two_eq_add_two_iff hlow (Nat.mod_lt w (by decide))

/-- Unbounded reference scan used only for the proof. -/
def xorScan (a b c : Nat) : List Bool → Nat × Nat × Nat → Bool
  | [], p => decide (Nat.xor p.1 p.2.1 = p.2.2)
  | bit :: bits, p =>
    let u := p.1 + bitNat bit * a
    let v := p.2.1 + bitNat bit * b
    let w := p.2.2 + bitNat bit * c
    if Nat.xor (u % 2) (v % 2) = w % 2 then
      xorScan a b c bits (u / 2, v / 2, w / 2)
    else
      false

theorem xorScan_eq_true_iff (a b c : Nat) (bits : List Bool) (x y z : Nat) :
    xorScan a b c bits (x, y, z) = true ↔
      Nat.xor (x + ordinaryBits a bits) (y + ordinaryBits b bits) =
        z + ordinaryBits c bits := by
  induction bits generalizing x y z with
  | nil =>
    simp [xorScan, ordinaryBits]
  | cons bit bits ih =>
    let u := x + bitNat bit * a
    let v := y + bitNat bit * b
    let w := z + bitNat bit * c
    have hleftA :
        x + ordinaryBits a (bit :: bits) = u + 2 * ordinaryBits a bits := by
      dsimp [ordinaryBits, u]
      omega
    have hleftB :
        y + ordinaryBits b (bit :: bits) = v + 2 * ordinaryBits b bits := by
      dsimp [ordinaryBits, v]
      omega
    have hleftC :
        z + ordinaryBits c (bit :: bits) = w + 2 * ordinaryBits c bits := by
      dsimp [ordinaryBits, w]
      omega
    have hres :
        Nat.xor (x + ordinaryBits a (bit :: bits))
            (y + ordinaryBits b (bit :: bits)) =
          z + ordinaryBits c (bit :: bits) ↔
        Nat.xor (u + 2 * ordinaryBits a bits) (v + 2 * ordinaryBits b bits) =
          w + 2 * ordinaryBits c bits := by
      rw [hleftA, hleftB, hleftC]
    change
      ((if Nat.xor (u % 2) (v % 2) = w % 2 then
        xorScan a b c bits (u / 2, v / 2, w / 2)
      else false) = true) ↔
      Nat.xor (x + ordinaryBits a (bit :: bits))
          (y + ordinaryBits b (bit :: bits)) =
        z + ordinaryBits c (bit :: bits)
    rw [hres, xor_add_two_eq_add_two_iff]
    by_cases h : Nat.xor (u % 2) (v % 2) = w % 2
    · rw [ite_eq_left h]
      constructor
      · intro hscan
        exact ⟨h, (ih (u / 2) (v / 2) (w / 2)).mp hscan⟩
      · intro htail
        exact (ih (u / 2) (v / 2) (w / 2)).mpr htail.2
    · rw [ite_eq_right h]
      constructor
      · intro hfalse
        cases hfalse
      · intro htail
        exact False.elim (h htail.1)

theorem xorScan_start_iff (a b c : Nat) (bits : List Bool) :
    xorScan a b c bits (0, 0, 0) = true ↔
      Nat.xor (a * bitsValue bits) (b * bitsValue bits) = c * bitsValue bits := by
  rw [xorScan_eq_true_iff]
  simp [ordinaryBits_eq_mul]

/-- One bounded transition. A failed output-bit comparison is represented by `none`. -/
def xorStep (a b c : Nat) (q : XorCarryState a b c) (bit : Bool) :
    Option (XorCarryState a b c) :=
  let u := q.1.val + bitNat bit * a
  let v := q.2.1.val + bitNat bit * b
  let w := q.2.2.val + bitNat bit * c
  if Nat.xor (u % 2) (v % 2) = w % 2 then
    have hu : u / 2 < a + 1 := by
      have hq : q.1.val ≤ a := by omega
      have hbound := carry_step_bound a q.1.val hq bit
      omega
    have hv : v / 2 < b + 1 := by
      have hq : q.2.1.val ≤ b := by omega
      have hbound := carry_step_bound b q.2.1.val hq bit
      omega
    have hw : w / 2 < c + 1 := by
      have hq : q.2.2.val ≤ c := by omega
      have hbound := carry_step_bound c q.2.2.val hq bit
      omega
    some (⟨u / 2, hu⟩, ⟨v / 2, hv⟩, ⟨w / 2, hw⟩)
  else
    none

def xorStepTotal (a b c : Nat) :
    Option (XorCarryState a b c) → Bool → Option (XorCarryState a b c)
  | none, _ => none
  | some q, bit => xorStep a b c q bit

/-- The finite automaton for `X(a, b, c)`, reading least-significant bits first. -/
def xorAutomaton (a b c : Nat) : DFA Bool (Option (XorCarryState a b c)) where
  step := xorStepTotal a b c
  start := some (⟨0, Nat.zero_lt_succ a⟩, ⟨0, Nat.zero_lt_succ b⟩,
    ⟨0, Nat.zero_lt_succ c⟩)
  accept := {q | ∃ p : XorCarryState a b c,
    q = some p ∧ Nat.xor p.1.val p.2.1.val = p.2.2.val}

theorem xorCarryState_finite (a b c : Nat) : Finite (XorCarryState a b c) := by
  unfold XorCarryState
  infer_instance

theorem xorTransitionState_finite (a b c : Nat) :
    Finite (Option (XorCarryState a b c)) := by
  unfold XorCarryState
  infer_instance

private def xorScanFromOption (a b c : Nat) (word : List Bool) :
    Option (XorCarryState a b c) → Bool
  | none => false
  | some p => xorScan a b c word (p.1.val, p.2.1.val, p.2.2.val)

private theorem acceptsFrom_eq_scan (a b c : Nat) (word : List Bool)
    (q : Option (XorCarryState a b c)) :
    word ∈ (xorAutomaton a b c).acceptsFrom q ↔
      xorScanFromOption a b c word q = true := by
  induction word generalizing q with
  | nil =>
    rw [DFA.mem_acceptsFrom, DFA.evalFrom_nil]
    cases q with
    | none => simp [xorAutomaton, xorScanFromOption]
    | some p =>
      rcases p with ⟨x, y, z⟩
      simp [xorAutomaton, xorScanFromOption, xorScan]
  | cons bit word ih =>
    rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons, ← DFA.mem_acceptsFrom, ih]
    cases q with
    | none => rfl
    | some p =>
      change xorScanFromOption a b c word (xorStep a b c p bit) = true ↔
        xorScan a b c (bit :: word) (p.1.val, p.2.1.val, p.2.2.val) = true
      by_cases h :
          Nat.xor ((p.1.val + bitNat bit * a) % 2)
              ((p.2.1.val + bitNat bit * b) % 2) =
            (p.2.2.val + bitNat bit * c) % 2
      · simp only [xorStep, xorScan, ite_eq_left h, xorScanFromOption]
      · simp only [xorStep, xorScan, ite_eq_right h, xorScanFromOption]

/-- Main language theorem for the concrete automaton. -/
theorem xorAutomaton_accepts (a b c : Nat) (word : List Bool) :
    word ∈ (xorAutomaton a b c).accepts ↔
      Nat.xor (a * bitsValue word) (b * bitsValue word) = c * bitsValue word := by
  unfold DFA.accepts
  rw [acceptsFrom_eq_scan]
  exact xorScan_start_iff a b c word

/-- Public API: existence of the requested finite DFA with the exact carry-state type. -/
theorem exists_xorProducts_dfa (a b c : Nat) :
    ∃ M : DFA Bool (Option (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))),
      Finite (Option (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))) ∧
        ∀ word : List Bool,
          word ∈ M.accepts ↔
            Nat.xor (a * bitsValue word) (b * bitsValue word) = c * bitsValue word := by
  refine ⟨xorAutomaton a b c, xorTransitionState_finite a b c, ?_⟩
  intro word
  exact xorAutomaton_accepts a b c word


end Conjectures.EmberEdisonNumberTheory.OeisXorProducts
