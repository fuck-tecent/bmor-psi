import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.QuadraticMargin

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface :
    (∀ IH JH B U : ℝ,
      (23685317816 : ℝ) / (10 : ℝ) ^ 24 ≤ IH →
      IH ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 →
      (90248755123 : ℝ) / (10 : ℝ) ^ 24 ≤ JH →
      B ≤ ((696075110 : ℝ) / (10 : ℝ) ^ 12) * IH →
      ((2624989 : ℝ) / (10 : ℝ) ^ 7) * JH - IH -
        ((2624989 : ℝ) / (10 : ℝ) ^ 7) * B ≤ U →
      0 < IH ∧ (230382667 : ℝ) / (10 : ℝ) ^ 13 < U / IH ∧ 0 < U) := by
  exact PrimeGap186.sourceQuadraticMarginOfCappedBounds
