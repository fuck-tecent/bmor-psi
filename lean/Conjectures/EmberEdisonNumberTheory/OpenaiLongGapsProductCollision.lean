import Mathlib
import Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsProductCollision.ProductMass

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of OpenAI.
https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L779
-/

theorem Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsProductCollision : (by
  classical
  exact ∀ (α Ω : Type) [Fintype α] [Fintype Ω] (w : Ω → ℝ),
    (∀ d, 0 ≤ w d) → (∑ d, w d) = 1 → ∀ (mark : α → Ω → Prop) (k : ℕ),
    (∑ r : Fin k → Ω, (∏ i, w (r i)) *
      if ∃ p i j, i ≠ j ∧ mark p (r i) ∧ mark p (r j) then 1 else 0) ≤
        (k : ℝ) ^ 2 * ∑ p, (∑ d, w d * if mark p d then 1 else 0) ^ 2) := by
  classical
  intro α Ω _ _ w hw hsum mark k
  exact LongGapsBetweenPrimes.product_collision_bound w hw hsum mark k
