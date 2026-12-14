import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of subfish-zhou.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/Wu04BypassTargetBudget.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuRefinementLogBudget : ((8 * Real.log (5000 / 4469) : ℝ) < 4491 / 5000 ∧
      (∀ B g : ℝ, 8 * Real.log (5000 / 4469) < (B + g) / 4 ↔
        32 * Real.log (5000 / 4469) - B < g)) := by
  constructor
  · have h := Real.log_div_le_sum_range_add (x := (531 / 9469 : ℝ)) (by norm_num) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  · intro B g
    constructor <;> intro h <;> linarith only [h]
