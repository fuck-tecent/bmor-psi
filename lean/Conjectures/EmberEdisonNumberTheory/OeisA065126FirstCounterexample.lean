import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisFirstCounterexample
import Conjectures.EmberEdisonNumberTheory.OeisA065126DivisorSquareResidue

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/docs/disproved.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA065126FirstCounterexample : (¬ ((ArithmeticFunction.sigma 2 ((121 : ℕ) ^ 2) : ZMod 10) = 3 ↔
      ∃ p ∈ (121 : ℕ).primeFactors, p % 10 = 1 ∨ p % 10 = 9) ∧
  ∀ m : ℕ, 1 ≤ m → m < 121 → ((ArithmeticFunction.sigma 2 (m ^ 2) : ZMod 10) = 3 ↔
      ∃ p ∈ m.primeFactors, p % 10 = 1 ∨ p % 10 = 9)) := by
  let agrees (m : ℕ) : Prop := ((ArithmeticFunction.sigma 2 (m ^ 2) : ZMod 10) = 3 ↔
      ∃ p ∈ m.primeFactors, p % 10 = 1 ∨ p % 10 = 9)
  let residue (m : ℕ) : ZMod 10 :=
    m.primeFactors.prod (fun p => if p % 10 = 1 ∨ p % 10 = 9 then
      2 * (m.factorization p : ZMod 10) + 1 else 1)
  let test (m : ℕ) : Bool := decide
    (residue m = 3 ↔ ∃ p ∈ m.primeFactors, p % 10 = 1 ∨ p % 10 = 9)
  have hcheck : (List.range' 1 121).find? (fun m ↦ !test m) = some 121 := by
    set_option maxRecDepth 100000 in
    decide +kernel
  obtain ⟨_, _, hbad, hbefore⟩ := ((Conjectures.EmberEdisonNumberTheory.OeisFirstCounterexample test 1 121).2 121).mp hcheck
  have test_spec (m : ℕ) (hm : 1 ≤ m) : test m = true ↔ agrees m := by
    have hq := Conjectures.EmberEdisonNumberTheory.OeisA065126DivisorSquareResidue.1 m (by omega)
    simp only [test, decide_eq_true_eq, agrees, hq, residue]
  refine ⟨fun h ↦ ?_, fun m hm hn ↦ (test_spec m hm).mp (hbefore m hm hn)⟩
  have hgood := (test_spec 121 (by omega)).mpr h
  rw [hbad] at hgood
  contradiction
