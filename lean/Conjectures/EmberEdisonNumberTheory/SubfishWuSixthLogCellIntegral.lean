import Mathlib
import Main

/-
SPDX-License-Identifier: Apache-2.0
Adapted from subfish-zhou and contributors.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthLogCell.lean#L10-L30
-/

open Real MeasureTheory
open scoped Classical Interval

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthLogCellIntegral :
    (∀ {a b c R q : ℝ}, 0 < a → b ≤ R → c ≤ R →
  (∫ t in c..R, (Set.Ioc a b).indicator (fun t => q / t) t) =
    if max a c ≤ b then q * Real.log (b / max a c) else 0) := by
  intro a b c R q ha hb hc
  have hs : Set.Ioc a b ∩ Set.Ioc c R = Set.Ioc (max a c) b := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Ioc,max_lt_iff]
    constructor
    · rintro ⟨⟨ht1,ht2⟩,ht3,ht4⟩
      exact ⟨⟨ht1,ht3⟩,ht2⟩
    · rintro ⟨⟨ht1,ht2⟩,ht3⟩
      exact ⟨⟨ht1,ht3⟩,ht2,ht3.trans hb⟩
  rw [intervalIntegral.integral_of_le hc,MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,hs]
  split_ifs with hab
  · rw [← intervalIntegral.integral_of_le hab]
    have hm : 0 < max a c := ha.trans_le (le_max_left _ _)
    have he : (fun t : ℝ => q/t) = fun t => q*(1/t) := by funext t; ring
    rw [he,intervalIntegral.integral_const_mul, integral_one_div_of_pos hm (hm.trans_le hab)]
  · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hab)]
    simp
