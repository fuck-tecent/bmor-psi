import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisBalaUnitFactorial.UnitFactorial

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_p3r3_supercongruences.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaUnitFactorial : ((∀ p N : ℕ, 0 < p →
  N.factorial = p ^ (N / p) * (N / p).factorial *
    (∏ k ∈ (Finset.Ico 1 (N + 1)).filter (fun k => ¬ p ∣ k), k)) ∧
(∀ p A B : ℕ, 0 < p → B ≤ A →
  (p * A).choose (p * B) *
      (∏ k ∈ (Finset.Ico 1 (p * B + 1)).filter (fun k => ¬ p ∣ k), k) *
      (∏ k ∈ (Finset.Ico 1 (p * (A - B) + 1)).filter (fun k => ¬ p ∣ k), k) =
    A.choose B *
      (∏ k ∈ (Finset.Ico 1 (p * A + 1)).filter (fun k => ¬ p ∣ k), k))) := by
  constructor
  · intro p N hp
    exact Bala.factorial_eq_pow_mul_factorial_mul_unitFactorial p N hp
  · intro p A B hp hBA
    exact Bala.choose_mul_unitFactorial p A B hp hBA
