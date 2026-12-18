import Mathlib
noncomputable section
namespace TwP
open Complex MeasureTheory Set Filter
open scoped Topology

lemma left_half (f : ℝ → ℂ) (T A : ℝ) (hT : 0<T)
    (hf : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ A/(1+x)) :
    ‖∫ x in (0:ℝ)..T, f x‖ ≤ A * Real.log (1+T) := by
  have hc : ContinuousOn (fun x : ℝ => A * (1+x)⁻¹) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.inv₀
      (fun x hx => by change 1+x ≠ 0; linarith [hx.1]))
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f) hT.le
    (Eventually.of_forall fun x hx => (hf x (Ioc_subset_Icc_self hx)).trans_eq
      (div_eq_mul_inv _ _)) hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at h
  have hz : 0 ∉ uIcc 1 (1+T) := by
    rw [uIcc_of_le (by linarith)]
    exact fun hx => (by linarith [hx.1])
  have he : (∫ x in (0:ℝ)..T, (1+x)⁻¹) = Real.log (1+T) := by
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) 1, add_zero,integral_inv hz,div_one]
  rwa [he] at h

lemma left_full (f : ℝ → ℂ) (T A : ℝ) (hT : 0<T) (hc : Continuous f)
    (hf : ∀ x : ℝ, |x| ≤ T → ‖f x‖ ≤ A/(1+|x|)) :
    ‖∫ x in -T..T, f x‖ ≤ 2 * (A * Real.log (1+T)) := by
  have h₁ := left_half (fun x => f (-x)) T A hT (by
    intro x hx
    have ha := hf (-x) (by rw [abs_neg,abs_of_nonneg hx.1]; exact hx.2)
    rwa [abs_neg,abs_of_nonneg hx.1] at ha)
  rw [intervalIntegral.integral_comp_neg,neg_zero] at h₁
  have h₂ := left_half f T A hT (by
    intro x hx
    have ha := hf x (by rw [abs_of_nonneg hx.1]; exact hx.2)
    rwa [abs_of_nonneg hx.1] at ha)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-T) 0) (hc.intervalIntegrable 0 T), two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

lemma tail_half (f : ℝ → ℂ) (T S D : ℝ) (hT : 0<T) (hS : T≤S) (hD : 0≤D)
    (hf : ∀ x ∈ Icc T S, ‖f x‖ ≤ D*T/x^2) : ‖∫ x in T..S, f x‖ ≤ D := by
  have hc : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc T S) := by
    rw [uIcc_of_le hS]
    exact (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => by
      have h := hT.trans_le hx.1; exact pow_ne_zero _ h.ne')
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f) hS
    (Eventually.of_forall fun x hx => (hf x (Ioc_subset_Icc_self hx)).trans_eq
      (div_eq_mul_inv _ _)) (hc.intervalIntegrable.const_mul (D*T))
  have he : (∫ x in T..S, (x^2)⁻¹) = -S⁻¹ - -T⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -x⁻¹) ?_ hc.intervalIntegrable
    intro x hx
    rw [uIcc_of_le hS] at hx
    simpa only [neg_neg,Pi.neg_def] using (hasDerivAt_inv (hT.trans_le hx.1).ne').neg
  rw [intervalIntegral.integral_const_mul,he] at h
  have hs := hT.trans_le hS
  refine h.trans ?_
  rw [sub_neg_eq_add, mul_add, mul_inv_cancel_right₀ hT.ne']
  exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp [hs.le]))

lemma bound_full (f : ℝ → ℂ) (T D A : ℝ) (hT : 0<T) (hD : 0≤D) (hf : Integrable f)
    (hc : ‖∫ x in -T..T, f x‖ ≤ A)
    (ht : ∀ x : ℝ, T ≤ |x| → ‖f x‖ ≤ D*T/x^2) :
    ‖∫ x, f x‖ ≤ A + 2 * D := by
  have hn : Tendsto (fun x : ℝ => -x) atTop atBot := by
    apply tendsto_atBot.2
    intro a
    filter_upwards [eventually_ge_atTop (-a)] with x hx
    exact neg_le.mpr hx
  apply le_of_tendsto (intervalIntegral_tendsto_integral hf hn tendsto_id).norm
  filter_upwards [eventually_ge_atTop T] with S hS
  have hn' := tail_half (fun x => f (-x)) T S D hT hS hD (by
    intro x hx
    have h := ht (-x) (by rw [abs_neg,abs_of_pos (hT.trans_le hx.1)]; exact hx.1)
    rwa [neg_sq] at h)
  rw [intervalIntegral.integral_comp_neg] at hn'
  have hp := tail_half f T S D hT hS hD (fun x hx => ht x (hx.1.trans (le_abs_self x)))
  change ‖∫ x in -S..S, f x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (b:=T)) hf.intervalIntegrable,
    ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (b:=-T)) hf.intervalIntegrable]
  have h := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hn' hc)) hp)
  exact h.trans (by linarith)

lemma rectangle (f : ℂ → ℂ) (a b T A B D : ℝ)
    (hab : a≤b) (hT : 0<T) (hD : 0≤D)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
    (hf : Integrable (fun y : ℝ => f (b + y * I)))
    (hl : ∀ y : ℝ, |y| ≤ T → ‖f (a + y * I)‖ ≤ A / (1+|y|))
    (hh : ∀ x y : ℝ, a ≤ x → x ≤ b → |y| = T → ‖f (x + y * I)‖ ≤ B)
    (hr : ∀ y : ℝ, T ≤ |y| → ‖f (b + y * I)‖ ≤ D*T/y^2) :
    ‖∫ y : ℝ, f (b + y * I)‖ ≤ 2 * (A * Real.log (1+T)) + 2 * (B*(b-a)) + 2 * D := by
  let V (x : ℝ) := ∫ y in -T..T, f (x + y * I)
  let U (y : ℝ) := ∫ x in a..b, f (x + y * I)
  have hv : ‖V a‖ ≤ 2 * (A * Real.log (1+T)) := by
    apply left_full _ _ _ hT _ hl
    apply continuous_iff_continuousAt.mpr
    intro y
    have hx : ContinuousAt (fun y : ℝ => (a:ℂ)+y*I) y := by fun_prop
    have hy := hd (a + y * I) (by simp) (by simpa using hab)
    exact hy.continuousAt.comp (f := fun v : ℝ => (a:ℂ)+v*I) hx
  have hu (y : ℝ) (hy : |y|=T) : ‖U y‖ ≤ B*(b-a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hab]
    exact fun x hx => hh x y hx.1.le hx.2 hy
  have hz : U (-T) - U T + I • V b - I • V a = 0 := by
    apply Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-T⟩ ⟨b,T⟩
    intro z hz
    have hx : z.re ∈ uIcc a b := (Complex.mem_reProdIm.mp hz).1
    rw [uIcc_of_le hab] at hx
    exact (hd z hx.1 hx.2).differentiableWithinAt
  have he : I • V b = I • V a - (U (-T) - U T) := by linear_combination hz
  apply bound_full _ _ _ _ hT hD hf _ hr
  change ‖V b‖ ≤ _
  have h := (norm_sub_le (I • V a) (U (-T) - U T)).trans
    (add_le_add le_rfl (norm_sub_le _ _))
  rw [← he, norm_smul, norm_smul, norm_I, one_mul, one_mul] at h
  linarith only [h,hv,hu (-T) (by rw [abs_neg,abs_of_pos hT]),hu T (abs_of_pos hT)]

end TwP
end
