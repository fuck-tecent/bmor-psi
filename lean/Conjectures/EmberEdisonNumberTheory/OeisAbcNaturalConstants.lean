import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants.NaturalConstants

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/OpenAIAbcBridge.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants : (∀ n : ℕ, ∃ T : ℕ, 0 < T ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
        (c : ℝ) ≤ (T : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^
          (1 + 1 / ((n : ℝ) + 1))) := by
  exact OpenAIAbcBridge.platformWeakStatement
