import Mathlib
import Conjectures.Goldbach.OaiDec12B19Schanuel
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelAlgebraicSpan.Core

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/Core.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisSchanuelAlgebraicSpan : (by
  exact
    (∀ I T : Set ℂ, AlgebraicIndependent ℚ ((↑) : I → ℂ) →
      (∀ y ∈ I, IsAlgebraic (Algebra.adjoin ℚ T) y) → I.encard ≤ T.encard) ∧
    ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z → ∀ T : Set ℂ,
      (∀ g ∈ Set.range z ∪ Set.range (Complex.exp ∘ z),
        IsAlgebraic (Algebra.adjoin ℚ T) g) → (n : ℕ∞) ≤ T.encard) := by
  refine ⟨fun _ _ hI hIT => MarkSchanuel.encard_le_of_isAlgebraic hI hIT, ?_⟩
  intro n z hz T hT
  exact MarkSchanuel.le_encard Conjectures.Goldbach.OaiDec12B19Schanuel n z hz T hT
