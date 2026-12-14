import Mathlib
import Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsShortTranslates.Sieve

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of OpenAI.
https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L3672
-/

theorem Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsShortTranslates : (∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ H : ℕ, x < H → (H : ℝ) ≤ x * (Real.log x) ^ 2 →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 H → (S.card : ℝ) ≤ δ * x →
      ∀ b : ℕ, b < primorial ⌊x⌋₊ →
      ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp x ∧
        ∀ s ∈ S, ¬Nat.Prime (b + primorial ⌊x⌋₊ * t + s)) := by
  exact LongGapsBetweenPrimes.short_translates
