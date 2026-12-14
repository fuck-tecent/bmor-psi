import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.Projection

open MeasureTheory Filter Topology
open IsolatedGoldbachFourier
open scoped ComplexConjugate

namespace IsolatedGoldbach.TernaryMajor

noncomputable def normalizedKernel (t : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..2, (Real.sqrt x : ℂ) * phase (t * x)

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

theorem norm_normalizedKernel_le (t : ℝ) : ‖normalizedKernel t‖ ≤ 2 * Real.sqrt 2 := by
  unfold normalizedKernel
  have h : ∀ x ∈ Set.uIoc (0 : ℝ) 2,
      ‖(Real.sqrt x : ℂ) * phase (t * x)‖ ≤ Real.sqrt 2 := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    simpa only [norm_mul, norm_phase, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg x)]
      using Real.sqrt_le_sqrt hx.2
  simpa only [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

theorem continuous_normalizedKernel : Continuous normalizedKernel := by
  unfold normalizedKernel
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => Real.sqrt 2)
  · exact Filter.Eventually.of_forall fun s =>
      (Complex.continuous_ofReal.comp Real.continuous_sqrt |>.mul
        (continuous_phase.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s => ?_
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    simpa only [norm_mul, norm_phase, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg x)]
      using Real.sqrt_le_sqrt hx.2
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun x _ =>
      (continuous_const.mul (continuous_phase.comp (continuous_id.mul continuous_const))).continuousAt



theorem abs_mul_norm_normalizedKernel_le (t : ℝ) :
    |t| * ‖normalizedKernel t‖ ≤ Real.sqrt 2 / Real.pi := by
  let R := Real.sqrt (2 : ℝ)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let f : ℝ → ℂ := fun y => phase (t * y ^ 2)
  let c : ℂ := (2 * Real.pi * t : ℝ) * Complex.I
  have hf : Continuous f := continuous_phase.comp (by fun_prop)
  have hcv : normalizedKernel t = ∫ y in (0 : ℝ)..R, (2 * (y : ℂ) ^ 2) * f y := by
    have h := intervalIntegral.integral_deriv_smul_comp
      (a := (0 : ℝ)) (b := R) (f := fun y : ℝ => y ^ 2) (f' := fun y => 2 * y)
      (g := fun x => (Real.sqrt x : ℂ) * phase (t * x))
      (fun y _ => by simpa [pow_one, mul_comm] using hasDerivAt_pow 2 y)
      (by fun_prop) ((Complex.continuous_ofReal.comp Real.continuous_sqrt).mul
        (continuous_phase.comp (by fun_prop)))
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), hR2] at h
    rw [normalizedKernel, ← h]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hR] at hy
    simp only [Function.comp_apply]
    rw [Real.sqrt_sq hy.1, Complex.real_smul]
    push_cast
    unfold f
    ring
  have hderiv (y : ℝ) : HasDerivAt f (c * (2 * (y : ℂ)) * f y) y := by
    have hy : HasDerivAt (fun x : ℝ => (x ^ 2 : ℝ)) (2 * y) y := by
      simpa [pow_one, mul_comm] using hasDerivAt_pow 2 y
    have h := (hy.ofReal_comp.const_mul c).cexp
    have he : f = fun x : ℝ => Complex.exp (c * (x : ℂ) ^ 2) := by
      funext x
      unfold f c phase
      push_cast
      congr 1
      ring
    rw [he]
    convert h using 1 <;> push_cast <;> ring
  have hc : c * normalizedKernel t = (R : ℂ) * f R - ∫ y in (0 : ℝ)..R, f y := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := R) (u := fun y : ℝ => (y : ℂ)) (u' := fun _ => (1 : ℂ))
      (v := f) (v' := fun y => c * (2 * (y : ℂ)) * f y)
      Complex.continuous_ofReal.continuousOn hf.continuousOn
      (fun y _ => by simpa using (hasDerivAt_id y).ofReal_comp)
      (fun y _ => hderiv y) intervalIntegrable_const
      ((((continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).mul hf).intervalIntegrable _ _)
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, one_mul] at h
    rw [hcv, ← intervalIntegral.integral_const_mul, ← h]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hFn (y : ℝ) : ‖f y‖ = 1 := norm_phase _
  have hB : ‖∫ y in (0 : ℝ)..R, f y‖ ≤ R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R)
      (f := f) (C := 1) (fun y _ => (hFn y).le)
    simpa only [sub_zero, abs_of_nonneg hR, one_mul] using h
  have hnorm : ‖c‖ = 2 * Real.pi * |t| := by
    unfold c
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have h := (norm_sub_le ((R : ℂ) * f R) (∫ y in (0 : ℝ)..R, f y)).trans
    (add_le_add_right hB _)
  rw [← hc, norm_mul, hnorm, norm_mul, hFn, Complex.norm_of_nonneg hR, mul_one] at h
  change |t| * ‖normalizedKernel t‖ ≤ R / Real.pi
  rw [le_div_iff₀ Real.pi_pos]
  linarith only [h]

noncomputable def singularIntegrand (t : ℝ) : ℂ := normalizedKernel t ^ 3 * phase (-t)

noncomputable def singularIntegral (B : ℝ) : ℂ := ∫ t in -B..B, singularIntegrand t

theorem integrable_singularIntegrand : Integrable singularIntegrand := by
  have hcontinuous : Continuous singularIntegrand :=
    (continuous_normalizedKernel.pow 3).mul (continuous_phase.comp continuous_neg)
  refine (integrable_inv_one_add_sq.const_mul (30 : ℝ)).mono' hcontinuous.aestronglyMeasurable ?_
  filter_upwards with t
  have hV₀ : 0 ≤ ‖normalizedKernel t‖ := norm_nonneg _
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hV₃ : ‖normalizedKernel t‖ ≤ 3 := by linarith [norm_normalizedKernel_le t]
  have hV₁ : |t| * ‖normalizedKernel t‖ ≤ 1 := (abs_mul_norm_normalizedKernel_le t).trans
    ((div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  have hsq : (|t| * ‖normalizedKernel t‖) ^ 2 ≤ 1 ^ 2 := by
    gcongr
  have hthird : ‖normalizedKernel t‖ ^ 3 ≤ (3 : ℝ) ^ 3 := by gcongr
  have h := mul_le_mul hV₃ hsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  rw [mul_pow, sq_abs] at h
  simp only [singularIntegrand, norm_mul, norm_pow, norm_phase, mul_one]
  change ‖normalizedKernel t‖ ^ 3 ≤ 30 * (1 + t ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith only [hthird, h]

theorem tendsto_singularIntegral :
    Filter.Tendsto singularIntegral Filter.atTop (𝓝 (∫ t : ℝ, singularIntegrand t)) :=
  intervalIntegral_tendsto_integral integrable_singularIntegrand tendsto_neg_atTop_atBot
    Filter.tendsto_id

private theorem phase_neg_eq_conj (t : ℝ) : phase (-t) = conj (phase t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem normalizedKernel_neg (t : ℝ) : normalizedKernel (-t) = conj (normalizedKernel t) := by
  simp only [normalizedKernel, neg_mul, phase_neg_eq_conj]
  have ht : (0 : ℝ) ≤ 2 := by norm_num
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht, ← integral_conj]
  congr 1
  funext x
  rw [map_mul, Complex.conj_ofReal]

theorem singularIntegral_im (B : ℝ) (hB : 0 ≤ B) : (singularIntegral B).im = 0 := by
  have hB' : -B ≤ B := by linarith
  have hsym (t : ℝ) : singularIntegrand (-t) = conj (singularIntegrand t) := by
    rw [singularIntegrand, normalizedKernel_neg, neg_neg, singularIntegrand, map_mul, map_pow,
      phase_neg_eq_conj]
    simp
  have h := intervalIntegral.integral_comp_neg (f := singularIntegrand) (a := -B) (b := B)
  rw [neg_neg] at h
  simp_rw [hsym] at h
  rw [intervalIntegral.integral_of_le hB', intervalIntegral.integral_of_le hB', integral_conj] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  unfold singularIntegral
  rw [intervalIntegral.integral_of_le hB']
  linarith only [hi]

theorem singularIntegral_scale {N : ℕ} (hN : 0 < N) (B : ℝ) :
    (∫ β in (-B / (N : ℝ))..(B / (N : ℝ)), kernel N β ^ 3 * phase (-(N : ℝ) * β)) =
      (N : ℂ) ^ 2 * singularIntegral B := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnorm (β : ℝ) : kernel N β = (N : ℂ) * normalizedKernel ((N : ℝ) * β) := rfl
  simp_rw [hnorm, mul_pow, mul_assoc ((N : ℂ) ^ 3), neg_mul]
  rw [intervalIntegral.integral_const_mul]
  change _ * (∫ β in (-B / (N : ℝ))..(B / (N : ℝ)), singularIntegrand ((N : ℝ) * β)) = _
  rw [intervalIntegral.integral_comp_mul_left _ hNr, mul_div_cancel₀ _ hNr, mul_div_cancel₀ _ hNr,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, singularIntegral]
  field_simp

end IsolatedGoldbach.TernaryMajor
