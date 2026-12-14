import Mathlib

-- Portions adapted from Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.BorelCaratheodoryPerron.
namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped BigOperators Classical Topology
open Complex MeasureTheory Metric Set
noncomputable section

/-- Truncated vertical Perron integral `(1 / (2 π)) ∫_{-T}^T y^{σ + i t} / (σ + i t) dt`. -/
def perronIntegral (y σ T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)

/-- Elementary arctan integral: `∫_{-T}^T 1 / (σ + i t) dt = 2 * arctan (T / σ)` for `σ > 0`. -/
theorem integral_inv_sigma_add_I_mul (σ T : ℝ) (hσ : 0 < σ) :
    (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) = ((2 * Real.arctan (T / σ) : ℝ) : ℂ) := by
  have hd_ne : ∀ t : ℝ, (σ ^ 2 + t ^ 2 : ℝ) ≠ 0 := fun t =>
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (sq_nonneg t))
  have hsplit : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹ =
      ((σ / (σ ^ 2 + t ^ 2) : ℝ) : ℂ) + Complex.I * (((-t / (σ ^ 2 + t ^ 2) : ℝ) : ℂ)) := fun t => by
    have hd : (σ ^ 2 + t ^ 2 : ℝ) ≠ 0 := hd_ne t
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_pow]
    have hdC : (σ : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd
    field_simp [hdC]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun t : ℝ => ((σ / (σ ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    have : Continuous (fun t : ℝ => σ / (σ ^ 2 + t ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) hd_ne
    exact Complex.continuous_ofReal.comp this
  have hc2 : Continuous (fun t : ℝ => Complex.I * (((-t / (σ ^ 2 + t ^ 2) : ℝ) : ℂ))) := by
    have : Continuous (fun t : ℝ => -t / (σ ^ 2 + t ^ 2)) :=
      continuous_neg.div (continuous_const.add (continuous_pow 2)) hd_ne
    exact continuous_const.mul (Complex.continuous_ofReal.comp this)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hodd : (∫ t in (-T)..T, Complex.I * (((-t / (σ ^ 2 + t ^ 2) : ℝ) : ℂ))) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hre : (∫ t in (-T)..T, ((-t / (σ ^ 2 + t ^ 2) : ℝ) : ℂ)) =
        (((∫ t in (-T)..T, -t / (σ ^ 2 + t ^ 2)) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    rw [hre]
    have h0 : (∫ t in (-T)..T, -t / (σ ^ 2 + t ^ 2)) = 0 := by
      have hsym := intervalIntegral.integral_comp_neg (f := fun t : ℝ => -t / (σ ^ 2 + t ^ 2)) (a := -T) (b := T)
      have hneg : (fun t : ℝ => -(-t) / (σ ^ 2 + (-t) ^ 2)) = fun t : ℝ => -(-t / (σ ^ 2 + t ^ 2)) := by
        ext t; ring
      rw [neg_neg, hneg, intervalIntegral.integral_neg] at hsym
      linarith
    rw [h0, Complex.ofReal_zero, mul_zero]
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  -- FTC for arctan(t / σ)
  have hder : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.arctan (u / σ)) (σ / (σ ^ 2 + t ^ 2)) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => Real.arctan (u / σ)) (1 / (1 + (t / σ) ^ 2) * (1 / σ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (t / σ)).comp t ((hasDerivAt_id t).div_const σ)
    have heq : 1 / (1 + (t / σ) ^ 2) * (1 / σ) = σ / (σ ^ 2 + t ^ 2) := by
      have hσ0 : σ ≠ 0 := hσ.ne'
      have hd : σ ^ 2 + t ^ 2 ≠ 0 := hd_ne t
      have hden1 : 1 + (t / σ) ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
      field_simp [hσ0, hd, hden1]
    rwa [heq] at h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t)
    ((continuous_const.div (continuous_const.add (continuous_pow 2)) hd_ne).intervalIntegrable (-T) T)
  rw [hftc, neg_div, Real.arctan_neg]
  ring

/-- Elementary arctan integral: `∫_{-U}^σ (2 * T) / (x^2 + T^2) dx = 2 * (arctan(σ / T) + arctan(U / T))`. -/
theorem integral_two_T_div_sq_add_sq (σ U T : ℝ) (hT : 0 < T) :
    (∫ x in (-U)..σ, (2 * T) / (x ^ 2 + T ^ 2)) = 2 * (Real.arctan (σ / T) + Real.arctan (U / T)) := by
  have hd_ne : ∀ x : ℝ, (x ^ 2 + T ^ 2 : ℝ) ≠ 0 := fun x =>
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hT))
  have hder : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 2 * Real.arctan (u / T)) ((2 * T) / (x ^ 2 + T ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => 2 * Real.arctan (u / T)) (2 * (1 / (1 + (x / T) ^ 2) * (1 / T))) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_arctan (x / T)).comp x ((hasDerivAt_id x).div_const T)).const_mul 2
    have heq : 2 * (1 / (1 + (x / T) ^ 2) * (1 / T)) = (2 * T) / (x ^ 2 + T ^ 2) := by
      have hT0 : T ≠ 0 := hT.ne'
      have hd : x ^ 2 + T ^ 2 ≠ 0 := hd_ne x
      have hden1 : 1 + (x / T) ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
      field_simp [hT0, hd, hden1]
      ring
    rwa [heq] at h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hder x)
    ((continuous_const.div ((continuous_pow 2).add continuous_const) hd_ne).intervalIntegrable (-U) σ)
  rw [hftc, neg_div, Real.arctan_neg]
  ring

/-- Effective truncated Perron bound for `0 < y < 1`:
`‖perronIntegral y σ T‖ ≤ y ^ σ / (Real.pi * T * |Real.log y|)`. -/
theorem norm_perronIntegral_lt_one {y σ T : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral y σ T‖ ≤ y ^ σ / (Real.pi * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  -- For any U > σ, shift vertical line from σ to U using rectangle [σ, U] × [-T, T]
  let f : ℂ → ℂ := fun s => ((y : ℂ) ^ s) / s
  have hf_diff : ∀ U : ℝ, σ ≤ U →
      DifferentiableOn ℂ f (Set.uIcc σ U ×ℂ Set.uIcc (-T) T) := by
    intro U hU s hs
    have hs_re : σ ≤ s.re := by
      have := hs.1
      rw [Set.uIcc_of_le hU] at this; exact this.1
    have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re; linarith
    have hyC_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    exact (((hasDerivAt_id s).const_cpow (Or.inl hyC_ne)).differentiableAt.div
      differentiableAt_id hs_ne0).differentiableWithinAt
  have hbound_U : ∀ U : ℝ, σ + 1 ≤ U →
      ‖perronIntegral y σ T‖ ≤ y ^ σ / (Real.pi * T * |Real.log y|) + (T / (Real.pi * U)) * y ^ U := by
    intro U hU
    have hσU : σ ≤ U := by linarith
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((U : ℂ) + (T : ℂ) * Complex.I) (by
        have hz : ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re = σ := by simp
        have hw : ((U : ℂ) + (T : ℂ) * Complex.I).re = U := by simp
        have hzi : ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im = -T := by simp
        have hwi : ((U : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
        rw [hz, hw, hzi, hwi]
        exact hf_diff U hσU)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hrect
    -- Express ∫_{-T}^T f(σ + it) dt from hrect
    have hI_eq : Complex.I * (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ x in σ..U, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ..U, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I)) := by
      linear_combination -hrect
    -- Bound horizontal integrals at ±T
    have hhoriz : ∀ sgn : ℝ, |sgn| = T →
        ‖∫ x in σ..U, f ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤ y ^ σ / (T * (-Real.log y)) := by
      intro sgn hsgn
      have hbd : ∀ x ∈ Set.Ioc σ U, ‖f ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤ (1 / T) * y ^ x := by
        intro x _
        dsimp [f]
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        have hre : ((x : ℂ) + (sgn : ℂ) * Complex.I).re = x := by simp
        have hden : T ≤ ‖(x : ℂ) + (sgn : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * Complex.I)
          simpa [hsgn] using this
        rw [hre, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le x) hT hden
      have hint_rpow : IntervalIntegrable (fun x : ℝ => (1 / T) * y ^ x) volume σ U :=
        (continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne')).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le hσU (ae_of_all _ hbd) hint_rpow
      -- Compute ∫_σ^U y^x dx = (y^U - y^σ) / log y ≤ y^σ / (-log y)
      have hftc : (∫ x in σ..U, y ^ x) = (y ^ U - y ^ σ) / Real.log y := by
        have hder : ∀ x : ℝ, HasDerivAt (fun u : ℝ => y ^ u / Real.log y) (y ^ x) x := fun x => by
          have h2 : HasDerivAt (fun u : ℝ => y ^ u) (y ^ x * Real.log y) x :=
            (Real.hasStrictDerivAt_const_rpow hy0 x).hasDerivAt
          convert h2.div_const (Real.log y) using 1
          rw [mul_div_cancel_right₀ _ hlog_neg.ne]
        rw [sub_div]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
          ((continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne').intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul, hftc] at h1
      have hyU_nn : 0 ≤ y ^ U := Real.rpow_nonneg hy0.le U
      have hle : (y ^ U - y ^ σ) / Real.log y ≤ y ^ σ / (-Real.log y) := by
        rw [show (y ^ U - y ^ σ) / Real.log y = (y ^ σ - y ^ U) / (-Real.log y) by
          field_simp [hlog_neg.ne]; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      calc ‖∫ x in σ..U, f ((x : ℂ) + (sgn : ℂ) * Complex.I)‖
          ≤ (1 / T) * ((y ^ U - y ^ σ) / Real.log y) := h1
        _ ≤ (1 / T) * (y ^ σ / (-Real.log y)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = y ^ σ / (T * (-Real.log y)) := by ring
    -- Bound vertical integral at U
    have hvert_U : ‖∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (2 * T / U) * y ^ U := by
      have hU_pos : 0 < U := by linarith
      have hbd : ∀ t ∈ Set.uIoc (-T) T, ‖f ((U : ℂ) + (t : ℂ) * Complex.I)‖ ≤ y ^ U / U := by
        intro t _
        dsimp [f]
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        have hre : ((U : ℂ) + (t : ℂ) * Complex.I).re = U := by simp
        have hden : U ≤ ‖(U : ℂ) + (t : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((U : ℂ) + (t : ℂ) * Complex.I)
          simpa [abs_of_pos hU_pos] using this
        rw [hre]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le U) hU_pos hden
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (by
        intro t ht; exact hbd t ht)
      rw [sub_neg_eq_add, abs_of_pos (by linarith)] at h1
      calc _ ≤ y ^ U / U * (T + T) := h1
        _ = (2 * T / U) * y ^ U := by ring
    -- Combine bounds via hI_eq
    have hnorm_I : ‖∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * (y ^ σ / (T * (-Real.log y))) + (2 * T / U) * y ^ U := by
      have h1 : ‖Complex.I * (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I))‖ =
          ‖∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [norm_mul, norm_I, one_mul]
      rw [← h1, hI_eq]
      calc ‖(∫ x in σ..U, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
              (∫ x in σ..U, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
              Complex.I * (∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖(∫ x in σ..U, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
              (∫ x in σ..U, f ((x : ℂ) + (T : ℂ) * Complex.I))‖ +
            ‖Complex.I * (∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I))‖ := norm_add_le _ _
        _ ≤ (‖∫ x in σ..U, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
              ‖∫ x in σ..U, f ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
            ‖∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I)‖ := by
              rw [norm_mul, norm_I, one_mul]
              exact add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (y ^ σ / (T * (-Real.log y)) + y ^ σ / (T * (-Real.log y))) + (2 * T / U) * y ^ U := by
            exact add_le_add (add_le_add (hhoriz (-T) (by rw [abs_neg, abs_of_pos hT]))
              (hhoriz T (abs_of_pos hT))) hvert_U
        _ = _ := by ring
    unfold perronIntegral
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * (y ^ σ / (T * (-Real.log y))) + (2 * T / U) * y ^ U) :=
          mul_le_mul_of_nonneg_left hnorm_I (by positivity)
      _ = y ^ σ / (Real.pi * T * |Real.log y|) + (T / (Real.pi * U)) * y ^ U := by
          rw [habs_log]; field_simp [Real.pi_ne_zero, hT.ne', hlog_neg.ne]
  -- Take U → +∞: (T / (π * U)) * y^U → 0 since 0 < y < 1!
  have htend : Filter.Tendsto (fun U : ℝ => y ^ σ / (Real.pi * T * |Real.log y|) + (T / (Real.pi * U)) * y ^ U)
      Filter.atTop (nhds (y ^ σ / (Real.pi * T * |Real.log y|) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have hinv : Filter.Tendsto (fun U : ℝ => T / (Real.pi * U)) Filter.atTop (nhds 0) := by
      have : (fun U : ℝ => T / (Real.pi * U)) = fun U => (T / Real.pi) * U⁻¹ := by ext U; ring
      rw [this]
      simpa using tendsto_inv_atTop_zero.const_mul (T / Real.pi)
    have hy_tend : Filter.Tendsto (fun U : ℝ => y ^ U) Filter.atTop (nhds 0) := by
      have : (fun U : ℝ => y ^ U) = fun U => Real.exp (Real.log y * U) := by
        ext U; rw [Real.rpow_def_of_pos hy0]
      rw [this]
      exact Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hlog_neg Filter.tendsto_id)
    simpa using hinv.mul hy_tend
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨σ + 1, hbound_U⟩)

/-- Effective truncated Perron bound for `1 < y`:
`‖perronIntegral y σ T - 1‖ ≤ y ^ σ / (Real.pi * T * Real.log y)`. -/
theorem norm_perronIntegral_gt_one {y σ T : ℝ} (hy1 : 1 < y) (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral y σ T - 1‖ ≤ y ^ σ / (Real.pi * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos hy1
  -- Define entire function h(s) = (y^s - 1) / s (with h(0) = log y)
  let h : ℂ → ℂ := fun s => if s = 0 then (Real.log y : ℂ) else ((y : ℂ) ^ s - 1) / s
  have hh_diff : Differentiable ℂ h := by
    intro s
    by_cases hs : s = 0
    · subst hs
      -- Differentiable at 0 via Complex.differentiableOn_dslope!
      have hφ : Differentiable ℂ (fun w : ℂ => (y : ℂ) ^ w) := fun w =>
        ((hasDerivAt_id w).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))).differentiableAt
      have hφ_der0 : deriv (fun w : ℂ => (y : ℂ) ^ w) 0 = (Real.log y : ℂ) := by
        have hd : HasDerivAt (fun w : ℂ => (y : ℂ) ^ w) ((y : ℂ) ^ (0 : ℂ) * Complex.log (y : ℂ) * 1) 0 :=
          (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))
        rw [hd.deriv]; simp [Complex.ofReal_log hy0.le]
      have hdsl : DifferentiableOn ℂ (dslope (fun w : ℂ => (y : ℂ) ^ w) 0) Set.univ :=
        (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ 0))).mpr hφ.differentiableOn
      have hEq : h = dslope (fun w : ℂ => (y : ℂ) ^ w) 0 := by
        ext w
        by_cases hw : w = 0
        · subst hw; simp [h, dslope_same, hφ_der0]
        · simp [h, hw, dslope_of_ne, slope_def_field]
      rw [hEq]
      exact (hdsl.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ 0)))
    · have hev : h =ᶠ[𝓝 s] fun w => ((y : ℂ) ^ w - 1) / w := by
        filter_upwards [isOpen_ne.mem_nhds hs] with w hw
        simp [h, hw]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact (((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))).differentiableAt.sub
        (differentiableAt_const 1)).div differentiableAt_id hs
  -- For any U ≥ 1, apply Cauchy's theorem to h on [-U, σ] × [-T, T]
  have hbound_U : ∀ U : ℝ, 1 ≤ U →
      ‖perronIntegral y σ T - 1‖ ≤
        y ^ σ / (Real.pi * T * Real.log y) +
        (2 * T / (Real.pi * U)) + |Real.arctan (U / T) - Real.pi / 2| / Real.pi := by
    intro U hU
    have hU_pos : 0 < U := by linarith
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
      (((-U : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((σ : ℂ) + (T : ℂ) * Complex.I) hh_diff.differentiableOn
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hrect
    -- Express ∫_{-T}^T h(σ + it) dt from hrect
    have hI_h : Complex.I * (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.I * (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ x in (-U)..σ, h ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (-U)..σ, h ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      linear_combination hrect
    -- Note on Re = σ: y^s / s = h(s) + 1/s
    have hsplit_σ : (∫ t in (-T)..T, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) := by
      have hpw : ∀ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I) =
          h ((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹ := fun t => by
        have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        simp only [h, hne, ↓reduceIte]
        field_simp [hne]; ring
      simp_rw [hpw]
      have hc1 : Continuous (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
        hh_diff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      have hc2 : Continuous (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun t => by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
      exact intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
    -- Split h(x + iT) - h(x - iT) into (y^{x+iT}/(x+iT) - y^{x-iT}/(x-iT)) + (2 i T)/(x^2 + T^2)
    have hhoriz_diff : (∫ x in (-U)..σ, h ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (-U)..σ, h ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) =
        (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (((2 * (Real.arctan (σ / T) + Real.arctan (U / T)) : ℝ) : ℂ)) := by
      have hcont_h : ∀ sgn : ℝ, Continuous (fun x : ℝ => h ((x : ℂ) + (sgn : ℂ) * Complex.I)) := fun sgn =>
        hh_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
      have hcont_y : ∀ sgn : ℝ, sgn ≠ 0 →
          Continuous (fun x : ℝ => ((y : ℂ) ^ ((x : ℂ) + (sgn : ℂ) * Complex.I)) / ((x : ℂ) + (sgn : ℂ) * Complex.I)) := fun sgn hsgn => by
        have hnum : Continuous (fun x : ℝ => (y : ℂ) ^ ((x : ℂ) + (sgn : ℂ) * Complex.I)) :=
          (Differentiable.continuous (fun w => ((hasDerivAt_id w).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))).differentiableAt)).comp
            (Complex.continuous_ofReal.add continuous_const)
        have hden : Continuous (fun x : ℝ => (x : ℂ) + (sgn : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.add continuous_const
        exact hnum.div hden fun x h0 => by have := congrArg Complex.im h0; simp at this; exact hsgn this
      have hcont_2T : Continuous (fun x : ℝ => Complex.I * (((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ))) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.div ((continuous_pow 2).add continuous_const)
            (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hT)))))
      rw [← intervalIntegral.integral_sub ((hcont_h T).intervalIntegrable _ _) ((hcont_h (-T)).intervalIntegrable _ _)]
      have hpw : ∀ x : ℝ, h ((x : ℂ) + (T : ℂ) * Complex.I) - h ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) =
          (((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I) -
           ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
          Complex.I * (((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) := fun x => by
        have hne1 : (x : ℂ) + (T : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have hne2 : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have hd : (x ^ 2 + T ^ 2 : ℝ) ≠ 0 :=
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hT))
        simp only [h, hne1, hne2, ↓reduceIte]
        have hinv_diff : -((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ + ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹ =
            Complex.I * (((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
            Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
          have hdC : (x : ℂ) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd
          have hne2' : (x : ℂ) - (T : ℂ) * Complex.I ≠ 0 := by
            simpa [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hne2
          field_simp [hne1, hne2', hdC]
          ring_nf
          rw [Complex.I_pow_three]
          ring
        linear_combination hinv_diff
      simp_rw [hpw]
      rw [intervalIntegral.integral_add
        (((hcont_y T hT.ne').intervalIntegrable _ _).sub ((hcont_y (-T) (by linarith)).intervalIntegrable _ _))
        (hcont_2T.intervalIntegrable _ _),
        intervalIntegral.integral_sub ((hcont_y T hT.ne').intervalIntegrable _ _)
          ((hcont_y (-T) (by linarith)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_two_T_div_sq_add_sq σ U T hT]
    -- Combine into exact formula for perronIntegral y σ T - 1!
    have harctan_sum : Real.arctan (T / σ) + Real.arctan (σ / T) = Real.pi / 2 := by
      have h := Real.arctan_inv_of_pos (div_pos hT hσ)
      rw [inv_div] at h; linarith
    have hdiff_exact : perronIntegral y σ T - 1 =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I)⁻¹ *
          ((∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
           (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) +
        (((Real.arctan (U / T) - Real.pi / 2) / Real.pi : ℝ) : ℂ) := by
      unfold perronIntegral
      rw [hsplit_σ, integral_inv_sigma_add_I_mul σ T hσ]
      have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h1 : Complex.I * (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          Complex.I * (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
          ((∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
           (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) +
          Complex.I * (((2 * (Real.arctan (σ / T) + Real.arctan (U / T)) : ℝ) : ℂ)) := by
        linear_combination hI_h + hhoriz_diff
      have hdiv : (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
          Complex.I⁻¹ *
            ((∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
             (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) +
          (((2 * (Real.arctan (σ / T) + Real.arctan (U / T)) : ℝ) : ℂ)) := by
        apply mul_left_cancel₀ hI0
        rw [h1]
        field_simp [hI0]
      rw [hdiv]
      set A : ℂ := ∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      set B : ℂ := (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      have harcC : (Real.arctan (T / σ) : ℂ) + (Real.arctan (σ / T) : ℂ) = (Real.pi : ℂ) / 2 := by
        exact_mod_cast harctan_sum
      field_simp [hI0, hpi0]
      linear_combination 2 * Complex.I * harcC
    -- Bound the 3 terms in hdiff_exact!
    -- Term 1: left vertical at -U (‖h(-U + it)‖ ≤ 2 / U since y^{-U} ≤ 1!)
    have ht1 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        2 * T / (Real.pi * U) := by
      have hbd : ∀ t ∈ Set.uIoc (-T) T, ‖h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 / U := by
        intro t _
        have hne : ((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        simp only [h, hne, ↓reduceIte, norm_div]
        have hyU_le1 : ‖(y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          have hre : (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = -U := by simp
          rw [hre]
          exact Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
        have hnum : ‖(y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖ ≤ 2 := by
          calc _ ≤ ‖(y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith
            _ = 2 := by norm_num
        have hden : U ≤ ‖((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          simpa [abs_of_pos hU_pos] using this
        exact div_le_div₀ (by norm_num) hnum hU_pos hden
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_neg_eq_add, abs_of_pos (by linarith)] at hint
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (2 * Real.pi)⁻¹ * (2 / U * (T + T)) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 2 * T / (Real.pi * U) := by field_simp [Real.pi_ne_zero, hU_pos.ne']; ring
    -- Term 2: horizontal integrals of y^s / s on [-U, σ] ± iT
    have hhoriz_y : ∀ sgn : ℝ, |sgn| = T →
        ‖∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (sgn : ℂ) * Complex.I)) / ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
          y ^ σ / (T * Real.log y) := by
      intro sgn hsgn
      have hUσ : -U ≤ σ := by linarith
      have hbd : ∀ x ∈ Set.Ioc (-U) σ,
          ‖((y : ℂ) ^ ((x : ℂ) + (sgn : ℂ) * Complex.I)) / ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤ (1 / T) * y ^ x := by
        intro x _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        have hre : ((x : ℂ) + (sgn : ℂ) * Complex.I).re = x := by simp
        have hden : T ≤ ‖(x : ℂ) + (sgn : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * Complex.I)
          simpa [hsgn] using this
        rw [hre, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le x) hT hden
      have hint_rpow : IntervalIntegrable (fun x : ℝ => (1 / T) * y ^ x) volume (-U) σ :=
        (continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne')).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le hUσ (ae_of_all _ hbd) hint_rpow
      have hftc : (∫ x in (-U)..σ, y ^ x) = (y ^ σ - y ^ (-U)) / Real.log y := by
        have hder : ∀ x : ℝ, HasDerivAt (fun u : ℝ => y ^ u / Real.log y) (y ^ x) x := fun x => by
          have h2 : HasDerivAt (fun u : ℝ => y ^ u) (y ^ x * Real.log y) x :=
            (Real.hasStrictDerivAt_const_rpow hy0 x).hasDerivAt
          convert h2.div_const (Real.log y) using 1
          rw [mul_div_cancel_right₀ _ hlog_pos.ne']
        rw [sub_div]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
          ((continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne').intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul, hftc] at h1
      have hle : (y ^ σ - y ^ (-U)) / Real.log y ≤ y ^ σ / Real.log y :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hy0.le (-U)]) hlog_pos.le
      calc _ ≤ (1 / T) * ((y ^ σ - y ^ (-U)) / Real.log y) := h1
        _ ≤ (1 / T) * (y ^ σ / Real.log y) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = y ^ σ / (T * Real.log y) := by ring
    have ht2 : ‖(((2 * Real.pi : ℝ) : ℂ) * Complex.I)⁻¹ *
          ((∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
           (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))‖ ≤
        y ^ σ / (Real.pi * T * Real.log y) := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_I, mul_one]
      have hsub := (norm_sub_le _ _).trans (add_le_add (hhoriz_y T (abs_of_pos hT))
        (hhoriz_y (-T) (by rw [abs_neg, abs_of_pos hT])))
      calc (2 * Real.pi)⁻¹ * _
          ≤ (2 * Real.pi)⁻¹ * (y ^ σ / (T * Real.log y) + y ^ σ / (T * Real.log y)) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = y ^ σ / (Real.pi * T * Real.log y) := by field_simp [Real.pi_ne_zero, hT.ne', hlog_pos.ne']; ring
    -- Term 3: arctan(U/T) - π/2
    have ht3 : ‖(((Real.arctan (U / T) - Real.pi / 2) / Real.pi : ℝ) : ℂ)‖ =
        |Real.arctan (U / T) - Real.pi / 2| / Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
    rw [hdiff_exact]
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 * T / (Real.pi * U) + y ^ σ / (Real.pi * T * Real.log y)) +
          |Real.arctan (U / T) - Real.pi / 2| / Real.pi := by
            rw [ht3]; linarith
      _ = _ := by ring
  -- Take U → +∞
  have htend : Filter.Tendsto (fun U : ℝ =>
      y ^ σ / (Real.pi * T * Real.log y) + (2 * T / (Real.pi * U)) +
        |Real.arctan (U / T) - Real.pi / 2| / Real.pi)
      Filter.atTop (nhds (y ^ σ / (Real.pi * T * Real.log y) + 0 + 0)) := by
    refine (tendsto_const_nhds.add ?_).add ?_
    · have : (fun U : ℝ => 2 * T / (Real.pi * U)) = fun U => (2 * T / Real.pi) * U⁻¹ := by ext U; ring
      rw [this]
      simpa using tendsto_inv_atTop_zero.const_mul (2 * T / Real.pi)
    · have harc : Filter.Tendsto (fun U : ℝ => Real.arctan (U / T)) Filter.atTop (nhds (Real.pi / 2)) :=
        (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp
          (Filter.Tendsto.atTop_div_const hT Filter.tendsto_id)
      have hsub := harc.sub (tendsto_const_nhds (x := Real.pi / 2))
      rw [sub_self] at hsub
      simpa using (hsub.abs.div_const Real.pi)
  rw [add_zero, add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hbound_U⟩)

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
