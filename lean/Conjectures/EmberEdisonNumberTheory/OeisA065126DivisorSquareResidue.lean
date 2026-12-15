import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA065126DivisorSquareResidue.DivisorSum

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/empirical_residue_batch.md#a065126-σ₂m²-mod-10
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA065126DivisorSquareResidue : ((∀ m : ℕ, m ≠ 0 →
  (ArithmeticFunction.sigma 2 (m ^ 2) : ZMod 10) =
    m.primeFactors.prod (fun p => if p % 10 = 1 ∨ p % 10 = 9 then
      2 * (m.factorization p : ZMod 10) + 1 else 1)) ∧
  (ArithmeticFunction.sigma 2 (121 ^ 2) : ZMod 10) = 5) := by
  exact ⟨A065126.sigma_two_sq_mod_ten, A065126.sigma_two_sq_121⟩
