import Mathlib
open Finset MeasureTheory
open scoped ComplexConjugate
namespace ConcentratedPairedLoss
noncomputable section

lemma tent_integral : (∫ x:ℝ in Set.Icc (-1:ℝ) 1, (1-|x|)) = 1 := by
  have cont : Continuous (fun x:ℝ => 1-|x|) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b:=0)
      (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)]
  have left : (∫ x:ℝ in (-1:ℝ)..0, (1-|x|)) = ∫ x:ℝ in (-1:ℝ)..0, (1+x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    change 1-|x| = 1+x
    rw [abs_of_nonpos hx.2]; ring
  have right : (∫ x:ℝ in (0:ℝ)..1, (1-|x|)) = ∫ x:ℝ in (0:ℝ)..1, (1-x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    change 1-|x| = 1-x
    rw [abs_of_nonneg hx.1]
  rw [left,right,intervalIntegral.integral_add (f:=fun _:ℝ => (1:ℝ)) (g:=fun x:ℝ => x) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_sub (f:=fun _:ℝ => (1:ℝ)) (g:=fun x:ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
  norm_num [integral_id,intervalIntegral.integral_const]

lemma integrate_loss (f : ℝ → ℝ) (c L : ℝ) (hL : 0 ≤ L)
    (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, (-4*L)*(1-|x|) ≤ c*f x) :
    0 ≤ 4*L + c*(∫ x in Set.Icc (-1:ℝ) 1, f x) := by
  by_cases hf : IntegrableOn f (Set.Icc (-1:ℝ) 1)
  · have hcont : Continuous (fun x:ℝ => (-4*L)*(1-|x|)) := by fun_prop
    have hh := setIntegral_mono_on (hcont.integrableOn_Icc) (hf.const_mul c) measurableSet_Icc h
    simp only [integral_const_mul, tent_integral, mul_one] at hh
    linarith
  · rw [integral_undef hf, mul_zero, add_zero]; positivity

end
end ConcentratedPairedLoss

