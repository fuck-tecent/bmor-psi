import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.RoundingBudget

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

theorem sourceQuadraticMarginOfCappedBounds :
    (∀ IH JH B U : ℝ,
      (23685317816 : ℝ) / (10 : ℝ) ^ 24 ≤ IH →
      IH ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 →
      (90248755123 : ℝ) / (10 : ℝ) ^ 24 ≤ JH →
      B ≤ ((696075110 : ℝ) / (10 : ℝ) ^ 12) * IH →
      ((2624989 : ℝ) / (10 : ℝ) ^ 7) * JH - IH -
        ((2624989 : ℝ) / (10 : ℝ) ^ 7) * B ≤ U →
      0 < IH ∧ (230382667 : ℝ) / (10 : ℝ) ^ 13 < U / IH ∧ 0 < U) := by
  intro IH JH B U hIlo hIhi hJlo hBudget hU
  have hI : 0 < IH :=
    (by norm_num : (0 : ℝ) < 23685317816 / (10 : ℝ) ^ 24).trans_le hIlo
  have hCap : (500103 / 500000 : ℝ) * IH <
      ((2624989 : ℝ) / (10 : ℝ) ^ 7) * JH := by
    nlinarith only [hIhi, hJlo]
  refine ⟨hI, (lt_div_iff₀ hI).2 ?_, ?_⟩
  · nlinarith only [hCap, hBudget, hU, hI]
  · nlinarith only [hCap, hBudget, hU, hI]

theorem trialPhysicalQuadraticMarginOfBounds
    (h : PhysicalIntegralBounds) (B U : ℝ)
    (hBudget : B ≤ ((696075110 : ℝ) / (10 : ℝ) ^ 12) * trialIH)
    (hU : ((2624989 : ℝ) / (10 : ℝ) ^ 7) * trialJLambdaH - trialIH -
      ((2624989 : ℝ) / (10 : ℝ) ^ 7) * B ≤ U) :
    0 < trialIH ∧ (230382667 : ℝ) / (10 : ℝ) ^ 13 < U / trialIH ∧ 0 < U := by
  obtain ⟨hIlo, hIhi, hJlo⟩ := h.2.2.2.2.2.2
  exact sourceQuadraticMarginOfCappedBounds trialIH trialJLambdaH B U hIlo hIhi hJlo hBudget hU

end PrimeGap186
