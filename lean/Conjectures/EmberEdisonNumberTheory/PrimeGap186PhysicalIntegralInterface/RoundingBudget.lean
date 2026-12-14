import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.Tables

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

def outerBoundRowBudget (r : OuterBoundRow) : ℚ :=
  ((r.1 : ℚ) / 10 ^ 6) * ((r.2.1 : ℚ) / 10 ^ 18) +
    ((r.2.2.1 : ℚ) / 10 ^ 18) / ((r.1 : ℚ) / 10 ^ 6)

def innerBoundRowBudget (k : ℚ) (r : InnerBoundRow) : ℚ := k * ((r.1 : ℚ) / 10 ^ 18)

theorem outerBoundRows_rounding : ∀ r ∈ outerOrderTwoBounds ++ outerOrderFiveHalvesBounds,
    0 < r.1 ∧ ((r.2.2.2 : ℚ) - 1) / 10 ^ 12 < outerBoundRowBudget r ∧
      outerBoundRowBudget r ≤ (r.2.2.2 : ℚ) / 10 ^ 12 := by
  norm_num [outerOrderTwoBounds, outerOrderFiveHalvesBounds, outerBoundRowBudget]

theorem innerBaseBoundRows_rounding :
    ∀ r ∈ innerBaseOrderTwoBounds ++ innerBaseOrderFiveHalvesBounds,
    ((r.2 : ℚ) - 1) / 10 ^ 12 < innerBoundRowBudget (44415113 / 5000000000) r ∧
      innerBoundRowBudget (44415113 / 5000000000) r ≤ (r.2 : ℚ) / 10 ^ 12 := by
  norm_num [innerBaseOrderTwoBounds, innerBaseOrderFiveHalvesBounds, innerBoundRowBudget]

theorem innerEnlargedBoundRows_rounding :
    ∀ r ∈ innerEnlargedOrderTwoBounds ++ innerEnlargedOrderFiveHalvesBounds,
    ((r.2 : ℚ) - 1) / 10 ^ 12 < innerBoundRowBudget (1000843183 / 1000000000) r ∧
      innerBoundRowBudget (1000843183 / 1000000000) r ≤ (r.2 : ℚ) / 10 ^ 12 := by
  norm_num [innerEnlargedOrderTwoBounds, innerEnlargedOrderFiveHalvesBounds, innerBoundRowBudget]

def sourceErrorGroupTotals : List ℕ :=
  [(outerOrderTwoBounds.map fun r => r.2.2.2).sum,
   (outerOrderFiveHalvesBounds.map fun r => r.2.2.2).sum,
   (innerBaseOrderTwoBounds.map Prod.snd).sum,
   (innerBaseOrderFiveHalvesBounds.map Prod.snd).sum,
   (innerEnlargedOrderTwoBounds.map Prod.snd).sum,
   (innerEnlargedOrderFiveHalvesBounds.map Prod.snd).sum]

theorem sourceErrorGroupTotals_eq :
    sourceErrorGroupTotals = [38927522, 622829241, 55254, 435544, 1405159, 32422390] := by
  decide

theorem sourceBoundRows_lengths :
    [outerOrderTwoBounds.length, outerOrderFiveHalvesBounds.length, innerBaseOrderTwoBounds.length,
      innerBaseOrderFiveHalvesBounds.length, innerEnlargedOrderTwoBounds.length,
      innerEnlargedOrderFiveHalvesBounds.length] =
      [17, 35, 7, 10, 11, 17] ∧
    outerOrderTwoBounds.length + outerOrderFiveHalvesBounds.length +
      innerBaseOrderTwoBounds.length +
      innerBaseOrderFiveHalvesBounds.length + innerEnlargedOrderTwoBounds.length +
        innerEnlargedOrderFiveHalvesBounds.length = 97 := by
  decide

theorem sourceErrorGroupTotals_sum : sourceErrorGroupTotals.sum = 696075110 := by decide

theorem source_error_budget_lt_697_div_million :
    (sourceErrorGroupTotals.sum : ℚ) / 10 ^ 12 < 697 / 10 ^ 6 := by
  rw [sourceErrorGroupTotals_sum]
  norm_num

theorem source_error_budget_margin :
    (697 : ℚ) / 10 ^ 6 - (sourceErrorGroupTotals.sum : ℚ) / 10 ^ 12 = 924890 / 10 ^ 12 := by
  rw [sourceErrorGroupTotals_sum]
  norm_num

end PrimeGap186
