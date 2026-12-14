import Mathlib
open MeasureTheory Set Real
namespace TF081
theorem kernelInt : (∫ u in (0:ℝ)..1, (u^(-(1/2:ℝ))-1)*(1-u)⁻¹ - u^(-(1/2:ℝ))*(1+u)⁻¹) =
    2*Real.log 2-Real.pi/2 := by
  let g := fun u : ℝ => (u^(-(1/2:ℝ))-1)*(1-u)⁻¹ - u^(-(1/2:ℝ))*(1+u)⁻¹
  have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=(0:ℝ)) (b:=1)
    (f:=fun x : ℝ => x^2) (f':=fun x => 2*x) (g:=g) (by fun_prop)
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (fun x hx => by simp at hx; linarith [hx.1])
  simp only [zero_pow (by decide : 2 ≠ 0),one_pow] at sub
  change (∫ u in (0:ℝ)..1, g u) = _
  rw [←sub]
  let D := fun x : ℝ => 2*(1+x)⁻¹ - 2*(1+x^2)⁻¹
  have eq : (∫ x in (0:ℝ)..1, (g ∘ (fun x => x^2)) x * (2*x)) = ∫ x in (0:ℝ)..1, D x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 1 from by simp [ae_iff]] with x hx h
    rw [uIoc_of_le zero_le_one] at h
    have hx' := h.1
    have hl := lt_of_le_of_ne h.2 hx
    have hh : (x^2)^(-(1/2:ℝ)) = x⁻¹ := by
      rw [Real.rpow_neg (sq_nonneg x),← Real.sqrt_eq_rpow,Real.sqrt_sq hx'.le]
    simp only [Function.comp_apply,g,D,hh]
    have h1 : 0 < 1-x^2 := by nlinarith
    field_simp
    ring
  rw [eq]
  let F := fun x : ℝ => 2*Real.log (1+x)-2*Real.arctan x
  have der : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt F (D x) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have h := hx.1
    simpa [D,F,one_div] using! ((((hasDerivAt_id' x).const_add 1).log
      (by linarith : (1:ℝ)+x ≠ 0)).const_mul 2).sub ((Real.hasDerivAt_arctan x).const_mul 2)
  have hi : IntervalIntegrable D volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have h := hx.1
    unfold D
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:=positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der hi]
  norm_num [F, Real.arctan_one]
  ring
end TF081
