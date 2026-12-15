import Conjectures.Goldbach.Anon16Fermat5p19.StripHecke

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real

noncomputable def fejer (L t : ℝ) := (1-cos (L*t))/t^2
noncomputable def mass (L : ℝ) := ∫ t in Ioi (0:ℝ), fejer L t
noncomputable def tent (L x : ℝ) := max (1-x/L) 0

variable {L x : ℝ}

theorem fejer_nonneg (L t : ℝ) : 0 ≤ fejer L t :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

theorem fejer_meas (L : ℝ) : Measurable (fejer L) := by unfold fejer; fun_prop

theorem fejer_int (L : ℝ) : IntegrableOn (fejer L) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · have hh : Integrable (fun _ => L^2/2) (volume.restrict (Ioc (0:ℝ) 1)) := integrable_const _
    refine hh.mono' (fejer_meas L).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (fejer_nonneg _ _),fejer,div_le_iff₀ (sq_pos_of_pos ht.1)]
    rw [←show 2*(L*t/2)=L*t by ring,cos_two_mul']
    nlinarith [sin_sq_le_sq (x:=L*t/2),sin_sq_add_cos_sq (L*t/2)]
  · have hh : Integrable (fun t : ℝ => t^(-2:ℝ)) (volume.restrict (Ioi (1:ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine (hh.const_mul 2).mono' (fejer_meas L).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs,abs_of_nonneg (fejer_nonneg _ _),fejer,Real.rpow_neg ht0.le,
      Real.rpow_two,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos (L*t)]) (sq_nonneg _)

theorem mass_one : 0 < mass 1 := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall (fejer_nonneg _)) (fejer_int 1)).mpr
  apply lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) π) by simp [Real.volume_Ioo,pi_pos])
  apply measure_mono
  intro t ht
  refine ⟨?_,ht.1⟩
  have h : cos t < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  exact (show 0 < fejer 1 t by rw [fejer,one_mul];exact div_pos (sub_pos.mpr h) (sq_pos_of_pos ht.1)).ne'

private theorem mass_pos_mul (hL : 0 < L) : mass L = L * mass 1 := by
  have he : fejer L = fun t => L^2 * fejer 1 (L*t) := by
    ext t
    rw [fejer,fejer,one_mul,mul_pow]
    field_simp
  rw [mass,he,integral_const_mul,integral_comp_mul_left_Ioi _ _ hL,mul_zero,smul_eq_mul,mass]
  field_simp

theorem mass_abs (L : ℝ) : mass L = |L| * mass 1 := by
  rcases lt_trichotomy L 0 with h|h|h
  · have he : fejer L = fejer (-L) := by ext t;simp [fejer]
    rw [show mass L=mass (-L) by rw [mass,mass,he],mass_pos_mul (by linarith),abs_of_neg h]
  · rw [h,abs_zero,zero_mul];simp [mass,fejer]
  · rw [mass_pos_mul h,abs_of_pos h]

theorem mass_pos (hL : 0 < L) : 0 < mass L :=
  (mass_pos_mul hL).symm ▸ mul_pos hL mass_one

theorem fejer_cos_int (L x : ℝ) :
    IntegrableOn (fun t => fejer L t * cos (t*x)) (Ioi 0) := by
  refine (fejer_int L).norm.mono' ?_ (.of_forall fun t => ?_)
  · exact ((fejer_meas L).mul (Real.continuous_cos.measurable.comp
      (measurable_id'.mul measurable_const))).aestronglyMeasurable
  · rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

theorem fejer_cos (hL : 0 < L) (hx : 0 ≤ x) :
    (∫ t in Ioi (0:ℝ), fejer L t * cos (t*x)) = mass L * tent L x := by
  have he : (∫ t in Ioi (0:ℝ), fejer L t * cos (t*x)) =
      (mass (L+x)+mass (L-x))/2 - mass x := by
    have hi : Integrable (fun t => (fejer (L+x) t + fejer (L-x) t)/2) (volume.restrict (Ioi (0:ℝ))) :=
      ((fejer_int (L+x)).add (fejer_int (L-x))).div_const 2
    rw [mass,mass,mass,←integral_add (fejer_int _) (fejer_int _),←integral_div,
      ←integral_sub hi (fejer_int _)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [fejer,add_mul,sub_mul,cos_add,cos_sub,mul_comm x t]
    ring
  rw [he,mass_abs (L+x),mass_abs (L-x),mass_abs x,mass_pos_mul hL,
    abs_of_pos (by linarith : 0 < L+x),abs_of_nonneg hx,tent]
  rcases le_total x L with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr ((div_le_one hL).mpr h))]
    field_simp;ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr ((one_le_div hL).mpr h))]
    ring

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real
open scoped Topology

noncomputable abbrev posMeasure := volume.restrict (Ioi (0:ℝ))

noncomputable def bulk (b x : ℝ) := exp (-(b*x)) * archKernel x

variable {L a b x : ℝ}

theorem bulk_pos (b : ℝ) (hx : 0 < x) : 0 < bulk b x := mul_pos (exp_pos _) (archKernel_pos hx)
theorem bulk_meas (b : ℝ) : Measurable (bulk b) :=
  (show Measurable (fun x : ℝ => exp (-(b*x))) by fun_prop).mul archKernel_meas
theorem tanh_meas : Measurable Real.tanh := by
  simp_rw [show Real.tanh = (fun x : ℝ => (exp x-exp (-x))/(exp x+exp (-x))) from
    funext Real.tanh_eq]
  fun_prop

theorem tanh_pos_bound (hx : 0 ≤ x) : 0 ≤ tanh x ∧ tanh x ≤ 2*x := by
  rw [tanh_eq]
  refine ⟨div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hh : exp x * exp (-(2*x)) = exp (-x) := by rw [←exp_add];congr 1; ring
  have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*x))) (exp_pos x).le
  nlinarith [mul_nonneg hx (exp_pos (-x)).le]

theorem tent_bounds (hL : 0 < L) (hx : 0 ≤ x) : 0 ≤ 1-tent L x ∧ 1-tent L x ≤ x/L := by
  rw [tent]
  exact ⟨sub_nonneg.mpr (max_le (sub_le_self _ (div_nonneg hx hL.le)) zero_le_one),
    sub_le_comm.mp (le_max_left _ _)⟩

theorem bulk_x_int (hb : 0 < b) : Integrable (fun x => bulk b x * x) posMeasure := by
  have hh := (arch_moment (half_pos hb) (half_lt_self hb)).integrable
  have hm := bulk_meas b
  apply hh.mono'
  · exact (hm.mul measurable_id').aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have hp := bulk_pos b hx
  have ht : archWeight b x = bulk b x/x := rfl
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos hp hx),ht,abs_of_pos (div_pos hp hx)]
  have h1 := Real.one_le_exp (mul_nonneg (half_pos hb).le hx.le)
  simp only [id_eq]
  field_simp
  rw [show x*b/2=b/2*x by ring]; linarith

theorem bulk_tanh_int (hb : 0 < b) (ha : 0 ≤ a) :
    Integrable (fun x => bulk b x * tanh (a*x)) posMeasure := by
  have hh := (bulk_x_int hb).mul_const (2*a)
  apply hh.mono'
  · exact ((bulk_meas b).mul (tanh_meas.comp (measurable_const.mul measurable_id'))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have ht := tanh_pos_bound (mul_nonneg ha hx.le)
  have hp := bulk_pos b hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le ht.1)]
  nlinarith [mul_le_mul_of_nonneg_left ht.2 hp.le]

theorem bulk_tent_int (hb : 0 < b) (ha : 0 ≤ a) (hL : 0 < L) :
    Integrable (fun x => bulk b x * (1+tanh (a*x)) * (1-tent L x)) posMeasure := by
  have hh := (bulk_x_int hb).mul_const (2/L)
  apply hh.mono'
  · have hm := bulk_meas b
    have ht := tanh_meas
    apply Measurable.aestronglyMeasurable
    unfold tent
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have ht := tanh_pos_bound (mul_nonneg ha hx.le)
  have hp := bulk_pos b hx
  have hh := tent_bounds hL hx.le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hp.le
    (add_nonneg zero_le_one ht.1)) hh.1)]
  calc
    _ ≤ bulk b x * 2 * (x/L) := by
      have h1 : 1+tanh (a*x) ≤ 2 := by linarith [tanh_lt_one (a*x)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hp.le) hh.2 hh.1 (by positivity)
    _ = _ := by ring

theorem fejer_center (hL : 0 < L) (hx : 0 ≤ x) :
    Integrable (fun t => fejer L t * (1-cos (t*x))) posMeasure ∧
    (∫ t, fejer L t * (1-cos (t*x)) ∂posMeasure) = mass L * (1-tent L x) := by
  simp only [mul_sub,mul_one]
  exact ⟨(fejer_int L).sub (fejer_cos_int L x),by
    rw [integral_sub (fejer_int L) (fejer_cos_int L x),fejer_cos hL hx];rfl⟩

noncomputable def centered (b a L t x : ℝ) :=
  bulk b x * (1+tanh (a*x)) * (fejer L t * (1-cos (t*x)))

theorem centered_prod (hb : 0 < b) (ha : 0 ≤ a) (hL : 0 < L) :
    Integrable (Function.uncurry (centered b a L)) (posMeasure.prod posMeasure) := by
  have hm : Measurable (Function.uncurry (centered b a L)) := by
    have hm := bulk_meas b
    have ht := tanh_meas
    have hf := fejer_meas L
    unfold Function.uncurry centered
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (fejer_center hL (le_of_lt hx)).1.const_mul (bulk b x * (1+tanh (a*x)))
  · apply ((bulk_tent_int hb ha hL).const_mul (mass L)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    have he (t : ℝ) : ‖centered b a L t x‖ = centered b a L t x := by
      have ht := (tanh_pos_bound (mul_nonneg ha hx.le)).1
      rw [Real.norm_eq_abs,abs_of_nonneg]
      exact mul_nonneg (mul_nonneg (bulk_pos b hx).le (by linarith))
        (mul_nonneg (fejer_nonneg _ _) (sub_nonneg.mpr (cos_le_one _)))
    simp only [Function.uncurry_apply_pair,he]
    unfold centered
    rw [integral_const_mul]
    rw [(fejer_center hL hx.le).2]
    ring

end Fermat519.Strip
end
