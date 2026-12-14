import Conjectures.Tfc.Tf022Part01.RealBetaPrime
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Set Real
namespace CriticalScale
theorem radial_beta_unit {α n : ℝ} (ha : 0<α) (hn : 0<n) :
    (∫ x in Ioi (0:ℝ), x^(α-1)*(1+x^2)^(-((n+α)/2))) =
    ProbabilityTheory.beta (α/2) (n/2)/2 := by
  let g := fun y : ℝ => y^(α/2-1)*(1+y)^(-(α/2+n/2))
  have hb : (∫ y in Ioi 0, g y)=ProbabilityTheory.beta (α/2) (n/2) := beta_prime (by linarith) (by linarith)
  have H := integral_comp_rpow_Ioi_of_pos (g:=g) (show (0:ℝ)<2 by norm_num)
  rw [←hb,←H,eq_div_iff (by norm_num : (2:ℝ)≠0),←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change x^(α-1)*(1+x^2)^(-((n+α)/2))*2 = (2*x^((2:ℝ)-1))*( (x^(2:ℝ))^(α/2-1)*(1+x^(2:ℝ))^(-(α/2+n/2)))
  rw [←Real.rpow_mul (le_of_lt hx),Real.rpow_two,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,
    show -(α/2+n/2) = -((n+α)/2) by ring]
  have he : x*x^(2*(α/2-1))=x^(α-1) := by
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx]; congr 1; ring
  linear_combination -2*(1+x^2)^(-((n+α)/2))*he

theorem radial_beta {α n A : ℝ} (ha : 0<α) (hn : 0<n) (hA : 0<A) :
    (∫ x in Ioi (0:ℝ), x^(α-1)*(1+x^2/A^2)^(-((n+α)/2))) =
    A^α * (ProbabilityTheory.beta (α/2) (n/2)/2) := by
  let g := fun x : ℝ => x^(α-1)*(1+x^2/A^2)^(-((n+α)/2))
  have H := integral_comp_mul_left_Ioi' g 0 hA
  rw [mul_zero,smul_eq_mul] at H
  rw [←H,←radial_beta_unit ha hn]
  have he : (∫ x in Ioi 0, g (A*x)) = A^(α-1)*(∫ x in Ioi (0:ℝ), x^(α-1)*(1+x^2)^(-((n+α)/2))) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only [g]
    rw [Real.mul_rpow hA.le (le_of_lt hx),mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 hA.ne')]
    ring
  have hAexp : A*A^(α-1)=A^α := by rw [mul_comm,←Real.rpow_add_one hA.ne']; ring_nf
  rw [he,←mul_assoc,hAexp]
end CriticalScale
