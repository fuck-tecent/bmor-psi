import Mathlib

/-!
# A uniform estimate for the continuous Mellin factor

For the dyadic integral of Wang, Hexagon §5.3, differentiate the
product of the phase with y / log y. This keeps the spectral factor
on the left and leaves an error with a second power of log y in the
denominator. The same argument works at frequency zero.
-/

open MeasureTheory intervalIntegral

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxContinuousMellinDecay : (by
  classical
  exact
    let phase := fun (t y : ℝ) => Complex.exp (((-t*Real.log y : ℝ) : ℂ)*Complex.I)
    ∀ (Y l u t : ℝ), 2 ≤ Y → Y ≤ l → l ≤ u → u ≤ 2*Y →
      ‖∫ y in Set.Ioc l u, phase t y / (Real.log y : ℂ)‖ ≤
        12*Y/((1+|t|)*Real.log Y)) := by

  intro phase Y l u t hY hl hlu hu
  have y0 : 0 < Y := by linarith
  have L : 1/2 ≤ Real.log Y :=
    le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) hY)
  have L0 : 0 < Real.log Y := by linarith
  let w : ℂ := 1 - (t:ℂ)*Complex.I
  let f := fun y => phase t y / (Real.log y : ℂ)
  let r := fun y => phase t y / (Real.log y : ℂ)^2
  let G := fun y : ℝ => (y : ℂ) * phase t y / (Real.log y : ℂ)
  have nz (y : ℝ) (hy : Y ≤ y) : (Real.log y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (L0.trans_le (Real.log_le_log y0 hy)).ne'
  have dphase (y : ℝ) (hy : Y ≤ y) :
      HasDerivAt (phase t) (phase t y * (↑(-t*y⁻¹) * Complex.I)) y := by
    exact ((((Real.hasDerivAt_log (y0.trans_le hy).ne').const_mul (-t)).ofReal_comp).mul_const
      Complex.I).cexp
  have dd (y : ℝ) (hy : y ∈ Set.uIcc l u) :
      HasDerivAt G (w * f y - r y) y := by
    rw [Set.uIcc_of_le hlu] at hy
    have h := hl.trans hy.1
    have hy' := (y0.trans_le h).ne'
    have hyC := Complex.ofReal_ne_zero.mpr hy'
    have hL := nz y h
    refine (((hasDerivAt_id' y).ofReal_comp.fun_mul (dphase y h)).fun_div
      (Real.hasDerivAt_log hy').ofReal_comp hL).congr_deriv ?_
    dsimp only [w,f,r]
    push_cast
    field_simp
    ring
  have fint : IntervalIntegrable f volume l u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlu
    intro y hy
    have h := hl.trans hy.1
    exact ((dphase y h).continuousAt.div
      (Real.hasDerivAt_log (y0.trans_le h).ne').ofReal_comp.continuousAt
      (nz y h)).continuousWithinAt
  have rint : IntervalIntegrable r volume l u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlu
    intro y hy
    have h := hl.trans hy.1
    exact ((dphase y h).continuousAt.div
      ((Real.hasDerivAt_log (y0.trans_le h).ne').ofReal_comp.continuousAt.pow 2)
      (pow_ne_zero _ (nz y h))).continuousWithinAt
  have he := integral_eq_sub_of_hasDerivAt (f' := fun y => w * f y - r y)
    dd ((fint.const_mul w).sub rint)
  rw [integral_sub (fint.const_mul w) rint, intervalIntegral.integral_const_mul, sub_eq_iff_eq_add] at he
  have ph (y : ℝ) : ‖phase t y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have gbound (y : ℝ) (hy : Y ≤ y) (hy' : y ≤ 2*Y) :
      ‖G y‖ ≤ 2*Y / Real.log Y := by
    have hlog := Real.log_le_log y0 hy
    unfold G
    rw [norm_div, norm_mul, ph, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (y0.trans_le hy),
      abs_of_pos (L0.trans_le hlog)]
    exact div_le_div₀ (by positivity) hy' L0 hlog
  have rbound : ‖∫ y in l..u, r y‖ ≤ 2 / Real.log Y * Y := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / Real.log Y) ?_).trans ?_
    · intro y hy
      rw [Set.uIoc_of_le hlu] at hy
      have hlog := Real.log_le_log y0 (hl.trans hy.1.le)
      unfold r
      rw [norm_div, ph, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have lp := L0.trans_le hlog
      apply (div_le_div_iff₀ (by positivity) L0).mpr
      nlinarith [mul_nonneg lp.le (show 0 ≤ 2*Real.log y - 1 by linarith)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hlu)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have bnd : ‖w‖ * ‖∫ y in l..u, f y‖ ≤ 6*Y / Real.log Y := by
    rw [← norm_mul, he]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add (gbound u (hl.trans hlu) hu)
        (gbound l hl (hlu.trans hu)))) rbound).trans_eq ?_)
    ring
  have re : 1 ≤ ‖w‖ := by simpa [w] using Complex.abs_re_le_norm w
  have im : |t| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
  rw [← integral_of_le hlu]
  change ‖∫ y in l..u, f y‖ ≤ _
  apply (le_div_iff₀ (by positivity)).mpr
  have h := (le_div_iff₀ L0).mp bnd
  have he' := mul_le_mul_of_nonneg_right (add_le_add re im)
    (mul_nonneg (norm_nonneg (∫ y in l..u, f y)) L0.le)
  linarith only [h, he']
