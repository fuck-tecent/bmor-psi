import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
import Conjectures.EmberEdisonNumberTheory.OeisPillai.Pillai

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Pillai.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPillai : (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      {(x, y, m, n) : ℕ × ℕ × ℕ × ℕ | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧
        (m, n) ≠ (2, 2) ∧ a * x ^ n - b * y ^ m = c}.Finite) := by
  exact PillaiFromAlpoge.pillais_conjecture_of_weak OpenAIAbcBridge.platformWeakStatement
