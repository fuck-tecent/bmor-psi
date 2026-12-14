import Mathlib
import Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsMain.PrimeGaps

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of OpenAI.
https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/Challenge.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsMain : (∃ c X₀ : ℝ, 0 < c ∧ ∀ X : ℝ, X₀ ≤ X → ∃ n : ℕ,
      (Nat.nth Nat.Prime (n + 1) : ℝ) < X ∧
        c * (Real.log X * Real.log (Real.log X) ^ 2 *
          Real.log (Real.log (Real.log (Real.log X))) /
            Real.log (Real.log (Real.log X)) ^ 2) <
          (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n) := by
  exact LongGapsBetweenPrimes.long_prime_gaps
