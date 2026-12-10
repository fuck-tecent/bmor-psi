import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityFoldedL1.Scalar
open Complex MeasureTheory Set
namespace FoldedIntegral
noncomputable section
def g (h : ℂ) (u : ℝ) := (u:ℂ)^h / (Real.sqrt ((1+u)^3*(1-u)):ℂ) *
    (1+((1/2:ℂ)-3*(u:ℂ)/(2*(1+(u:ℂ))))/h)
def weight (u : ℝ) := (1-u)^(-(1/2):ℝ)
lemma weight_integral : IntegrableOn weight (Ioo 0 1) ∧ (∫ u in Ioo 0 1,weight u) = 2 := by
  have hi : IntervalIntegrable (fun u : ℝ => u^(-(1/2):ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hj := (hi.comp_sub_left 1).symm
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
    change IntervalIntegrable (fun x : ℝ => (1-x)^(-(1/2):ℝ)) volume 0 1
    simpa using hj
  · rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    unfold weight
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-(1/2):ℝ)) 1]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num

theorem g_bound (h : ℂ) (hh : 1 ≤ h.re) (u : ℝ) (hu : u ∈ Ioo 0 1) :
    ‖g h u‖ ≤ (7/16)*weight u := by
  have hu0 := hu.1
  have hu1 := hu.2
  have hs : 0 ≤ 1+u := by linarith
  have ht : 0 ≤ 1-u := by linarith
  have hd : Real.sqrt ((1+u)^3*(1-u)) =
      (1+u)*Real.sqrt (1+u)*Real.sqrt (1-u) := by
    rw [Real.sqrt_mul (by positivity),show (1+u)^3=(1+u)^2*(1+u) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]
  have hw : weight u = (Real.sqrt (1-u))⁻¹ := by
    unfold weight; rw [Real.rpow_neg ht,Real.sqrt_eq_rpow]
  have he : ‖(u:ℂ)^h‖ ≤ u := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    simpa using Real.rpow_le_rpow_of_exponent_ge_of_imp hu0.le hu1.le hh (by aesop)
  have hb := bracket_bound u h hu0.le hu1.le hh
  push_cast at hb
  unfold g
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),hd,hw]
  apply (mul_le_mul (div_le_div_of_nonneg_right he (by positivity)) hb (norm_nonneg _)
    (by positivity)).trans
  have hh' := mul_le_mul_of_nonneg_right (scalar_bound u hu0.le hu1.le) (inv_nonneg.mpr (Real.sqrt_nonneg (1-u)))
  convert hh' using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem beta_integral_bound (h : ℂ) (hh : 1 ≤ h.re) :
    ‖∫ u in Ioo 0 1, g h u‖ ≤ 7/8 := by
  obtain ⟨hi,he⟩ := weight_integral
  calc
    _ ≤ ∫ u in Ioo 0 1, (7/16)*weight u := by
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.const_mul _)
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun u hu => g_bound h hh u hu)
    _ = _ := by rw [integral_const_mul,he]; norm_num
end
end FoldedIntegral
