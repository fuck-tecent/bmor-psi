import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
import Conjectures.EmberEdisonNumberTheory.OeisWeakHall.WeakHall

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/WeakHall.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisWeakHall : (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → (|y ^ 2 - x ^ 3| : ℝ) > C * (|x| : ℝ) ^ (2⁻¹ - ε)) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := WeakHallFromAlpoge.weak_hall_of_weak OpenAIAbcBridge.platformWeakStatement ε hε
  refine ⟨C, hC, fun x y hxy => ?_⟩
  have h' := h x y hxy
  push_cast at h'
  exact h'
