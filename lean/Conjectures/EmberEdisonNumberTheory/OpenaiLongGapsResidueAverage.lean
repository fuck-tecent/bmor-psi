import Mathlib
import Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsResidueAverage.Counting

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of OpenAI.
https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L712
-/

theorem Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsResidueAverage : (by
  classical
  exact
    (∀ m a T : ℕ, a < m →
      |(∑ n ∈ Finset.range T, if n % m = a then (1 : ℝ) else 0) - (T : ℝ) / m| ≤ 1) ∧
    (∀ (m T : ℕ) (hm : 0 < m), 0 < T → ∀ (g : Fin m → ℝ), (∀ a, |g a| ≤ 1) →
      |(∑ n ∈ Finset.range T, g ⟨n % m, Nat.mod_lt n hm⟩) / (T : ℝ) -
        Finset.expect Finset.univ g| ≤ (m : ℝ) / T)) := by
  classical
  constructor
  · intro m a T ha
    exact LongGapsBetweenPrimes.residue_count_error_le_one ha T
  · intro m T hm hT g hg
    exact LongGapsBetweenPrimes.residue_average_bounded_error hm hT g hg
