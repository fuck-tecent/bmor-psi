import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos212RationalDistanceCurve.Erdos212

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/erdos212/Erdos212.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos212RationalDistanceCurve : (by
  exact
    let rationalDistance := fun u : Set ℂ =>
      u.Pairwise (fun z w => dist z w ∈ Set.range (Rat.cast : ℚ → ℝ))
    (∀ u : Set ℂ, u.Countable → rationalDistance u → (interior (closure u)).Nonempty →
      ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧
        ∀ z ∈ u, MvPolynomial.eval ![z.re, z.im] p = 0) →
      ∀ u : Set ℂ, rationalDistance u → IsNowhereDense u) := by
  dsimp only
  intro h u hu
  exact Erdos212.isNowhereDense_of_notZariskiDenseWeak h hu
