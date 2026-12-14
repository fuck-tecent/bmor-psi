import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
import Conjectures.EmberEdisonNumberTheory.OeisBrocardDabrowski.Brocard

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Brocard.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBrocardDabrowski : ((∀ A : ℕ, 0 < A →
      {p : ℕ × ℕ | p.1.factorial + A = p.2 ^ 2}.Finite) ∧
      {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2}.Finite) := by
  exact ⟨BrocardFromAlpoge.brocard_dabrowski_of_weak OpenAIAbcBridge.platformWeakStatement,
    BrocardFromAlpoge.brocard_finite_of_weak OpenAIAbcBridge.platformWeakStatement⟩
