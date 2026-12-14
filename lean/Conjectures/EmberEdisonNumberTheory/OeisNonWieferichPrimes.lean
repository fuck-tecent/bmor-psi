import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
import Conjectures.EmberEdisonNumberTheory.OeisNonWieferichPrimes.NonWieferich

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/NonWieferich.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisNonWieferichPrimes : ({p : ℕ | p.Prime ∧
      ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)}.Infinite) := by
  refine (NonWieferichFromAlpoge.infinite_not_wieferich_of_weak
    OpenAIAbcBridge.platformWeakStatement).mono ?_
  rintro p ⟨hp, hw⟩
  exact ⟨hp, fun hd => hw ⟨hp, hd⟩⟩
