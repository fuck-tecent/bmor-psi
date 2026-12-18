import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseCorrection

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

lemma lgA : 66397/100000 ≤ Real.log (777/400) := by
  have h := Real.sum_range_le_log_div (x := 377/1177) (by norm_num) (by norm_num) 5
  norm_num [sum_range_succ] at h
  linarith

lemma lgB : Real.log (11/5) ≤ 78846/100000 := by
  have h := Real.log_div_le_sum_range_add (x := 3/8) (by norm_num) (by norm_num) 7
  norm_num [sum_range_succ] at h
  linarith

lemma lgC : Real.log (7/5) ≤ 33648/100000 := by
  have h := Real.log_div_le_sum_range_add (x := 1/6) (by norm_num) (by norm_num) 4
  norm_num [sum_range_succ] at h
  linarith

lemma lgD : 47/100 ≤ Real.log (8/5) := by
  have h := Real.sum_range_le_log_div (x := 3/13) (by norm_num) (by norm_num) 4
  norm_num [sum_range_succ] at h
  linarith

lemma core_bound : 61169/100000 ≤
    2*Real.log (74/45) - ∫ t in (74/45 : ℝ)..(21/5), core t := by
  have hA := lgA
  have hC := lgC
  have hD := lgD
  rw [show (777/400 : ℝ) = (74/45)*(21/5)/(32/9) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at hA
  rw [show (7/5 : ℝ) = (21/5)/3 by norm_num, Real.log_div (by norm_num) (by norm_num)] at hC
  rw [show (8/5 : ℝ) = (16/5)/2 by norm_num, Real.log_div (by norm_num) (by norm_num)] at hD
  have h := upper_core
  unfold ant adj at h
  rw [show (26/5 : ℝ)-21/5 = 1 by norm_num, Real.log_one,
      show (26/5 : ℝ)-74/45 = 32/9 by norm_num, show (26/5 : ℝ)-3 = 11/5 by norm_num,
      show (21/5 : ℝ)-1 = 16/5 by norm_num, show (3 : ℝ)-1 = 2 by norm_num] at h
  linarith only [h,hA,lgB,hC,hD]
end
end OriginSieve
