import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.QuadLargeSieveHBLiWeight

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 1: Odd Fresnel identity and unified Jacobi Poisson summation -/

/-- Odd real-valued combination `i * (wSixHat ξ - wSixHat (-ξ)) = -2 * Im(wSixHat ξ)`. -/
noncomputable def wSixHat_odd (ξ : ℝ) : ℝ :=
  (Complex.I * (wSixHat ξ - wSixHat (-ξ))).re

lemma wSixHat_odd_ofReal (ξ : ℝ) :
    (wSixHat_odd ξ : ℂ) = Complex.I * (wSixHat ξ - wSixHat (-ξ)) := by
  unfold wSixHat_odd
  rw [wSixHat_neg, Complex.sub_conj]
  have h1 : Complex.I * ((2 * (wSixHat ξ).im : ℝ) * Complex.I) =
      ((-(2 * (wSixHat ξ).im) : ℝ) : ℂ) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; linear_combination (2 * ((wSixHat ξ).im : ℂ)) * hI2
  rw [h1, Complex.ofReal_re]

lemma abs_wSixHat_odd_le (ξ : ℝ) : |wSixHat_odd ξ| ≤ 2 / (1 + ξ ^ 2) ^ 3 := by
  have h1 : |wSixHat_odd ξ| = ‖(wSixHat_odd ξ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, wSixHat_odd_ofReal, norm_mul, Complex.norm_I, one_mul]
  calc ‖wSixHat ξ - wSixHat (-ξ)‖ ≤ ‖wSixHat ξ‖ + ‖wSixHat (-ξ)‖ := norm_sub_le _ _
    _ ≤ 1 / (1 + ξ ^ 2) ^ 3 + 1 / (1 + (-ξ) ^ 2) ^ 3 :=
        by exact add_le_add (norm_wSixHat_le_inv_cube ξ) (norm_wSixHat_le_inv_cube (-ξ))
    _ = 2 / (1 + ξ ^ 2) ^ 3 := by ring

/-- Unified real-valued dual weight for `jacobiDirichletChar u`:
`wSixHat_even` when `u % 4 = 1`, `wSixHat_odd` when `u % 4 = 3`. -/
noncomputable def wSixHat_jac (u : ℕ) (ξ : ℝ) : ℝ :=
  if u % 4 = 1 then wSixHat_even ξ else wSixHat_odd ξ

lemma abs_wSixHat_jac_le (u : ℕ) (ξ : ℝ) : |wSixHat_jac u ξ| ≤ 2 / (1 + ξ ^ 2) ^ 3 := by
  unfold wSixHat_jac
  split_ifs
  · exact abs_wSixHat_even_le ξ
  · exact abs_wSixHat_odd_le ξ

/-- For `x > 0`, `I * ((π / (2π i x))^(1/2)/2 - (π / (-2π i x))^(1/2)/2) = 1 / (2 √x)`. -/
private lemma cpow_two_pi_I_sub_conj {x : ℝ} (hx : 0 < x) :
    Complex.I * (((Real.pi : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2 -
      ((Real.pi : ℂ) / (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) / 2) =
      ((1 / (2 * Real.sqrt x) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : (Real.pi : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      (((1 / (2 * x) : ℝ) : ℂ)) * (-Complex.I) := by
    push_cast; field_simp [hpi, hxC, Complex.I_ne_zero]; linear_combination Complex.I_sq
  have h2 : (Real.pi : ℂ) / (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) =
      (((1 / (2 * x) : ℝ) : ℂ)) * Complex.I := by
    push_cast; field_simp [hpi, hxC, Complex.I_ne_zero]; linear_combination -Complex.I_sq
  have hcp_mul : ∀ w : ℂ, w ≠ 0 →
      ((((1 / (2 * x) : ℝ) : ℂ)) * w) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (1 / (2 * x)) : ℝ) : ℂ) * w ^ (1 / 2 : ℂ) := by
    intro w hw
    have hr_pos : 0 < 1 / (2 * x) := by positivity
    have hr_ne : (((1 / (2 * x) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hr_pos.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hw),
      Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul hr_pos hw, add_mul, Complex.exp_add]
    congr 1
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr_pos]
  have hcp_I : Complex.I ^ (1 / 2 : ℂ) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]
    have hlogI : Complex.log Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.log, Complex.norm_I, Real.log_one, Complex.arg_I]; simp
    rw [hlogI, show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I * (1 / 2 : ℂ) =
      (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four, ← Complex.ofReal_sin, Real.sin_pi_div_four]
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have h2eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast; field_simp [hsq2]; linear_combination (1 + Complex.I) * h2eq
  have hcp_negI : (-Complex.I) ^ (1 / 2 : ℂ) = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)]
    have hlog : Complex.log (-Complex.I) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.log, norm_neg, Complex.norm_I, Real.log_one, Complex.arg_neg_I]; simp
    rw [hlog, show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I * (1 / 2 : ℂ) =
      (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four, ← Complex.ofReal_sin,
      Real.sin_neg, Real.sin_pi_div_four]
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have h2eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast; field_simp [hsq2]; linear_combination (1 - Complex.I) * h2eq
  rw [h1, h2, hcp_mul (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero),
    hcp_mul Complex.I Complex.I_ne_zero, hcp_negI, hcp_I]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_mul (by norm_num)]
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqx : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  have h2eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast; field_simp [hsq2, hsqx]
  linear_combination -h2eq - 2 * Complex.I_sq

/-- **Exact odd Fresnel identity**:
`∫_{t > 0} wSixHat_odd (t^2) dt = ∫_{t > 0} wSix (t^2) dt`. -/
theorem fresnel_wSix_odd :
    (∫ t in Set.Ioi (0 : ℝ), wSixHat_odd (t ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), wSix (t ^ 2) := by
  have hint_wSix_sq : IntegrableOn (fun t : ℝ => (wSix (t ^ 2) : ℂ)) (Set.Ioi 0) := by
    have hcont : Continuous (fun t : ℝ => (wSix (t ^ 2) : ℂ)) :=
      Complex.continuous_ofReal.comp (wSix_continuous.comp (continuous_pow 2))
    have hdom : IntegrableOn (fun t : ℝ => (2 : ℝ) / (1 + t ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
        simp [div_eq_mul_inv]))).integrableOn
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _)]
    have hle : 1 + t ^ 2 ≤ 2 * (1 + (t ^ 2) ^ 2) := by nlinarith [sq_nonneg (t ^ 2 - 1)]
    calc wSix (t ^ 2) ≤ 1 / (1 + (t ^ 2) ^ 2) := wSix_le_inv_one_add_sq (t ^ 2)
      _ = 2 / (2 * (1 + (t ^ 2) ^ 2)) := by field_simp
      _ ≤ 2 / (1 + t ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
  have hint_hat : IntegrableOn (fun t : ℝ => (wSixHat_odd (t ^ 2) : ℂ)) (Set.Ioi 0) := by
    have hcont : Continuous (fun t : ℝ => (wSixHat_odd (t ^ 2) : ℂ)) := by
      have h1 : (fun t : ℝ => (wSixHat_odd (t ^ 2) : ℂ)) =
          fun t => Complex.I * (wSixHat (t ^ 2) - wSixHat (-(t ^ 2))) := by
        ext t; exact wSixHat_odd_ofReal _
      rw [h1]
      exact (continuous_const (y := Complex.I)).mul ((wSixHat_continuous.comp (continuous_pow 2)).sub
        (wSixHat_continuous.comp ((continuous_pow 2).neg)))
    have hdom : IntegrableOn (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul 4).congr (Eventually.of_forall (fun t => by
        simp [div_eq_mul_inv]))).integrableOn
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ 1 + (t ^ 2) ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
    have hle1 : 1 + t ^ 2 ≤ 2 * (1 + (t ^ 2) ^ 2) := by nlinarith [sq_nonneg (t ^ 2 - 1)]
    have hle3 : 1 + (t ^ 2) ^ 2 ≤ (1 + (t ^ 2) ^ 2) ^ 3 := by
      calc 1 + (t ^ 2) ^ 2 = (1 + (t ^ 2) ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (1 + (t ^ 2) ^ 2) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
    calc |wSixHat_odd (t ^ 2)| ≤ 2 / (1 + (t ^ 2) ^ 2) ^ 3 := abs_wSixHat_odd_le (t ^ 2)
      _ = 4 / (2 * (1 + (t ^ 2) ^ 2) ^ 3) := by field_simp; norm_num
      _ ≤ 4 / (1 + t ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  suffices hC : (∫ t in Set.Ioi (0 : ℝ), (wSixHat_odd (t ^ 2) : ℂ)) =
      ∫ t in Set.Ioi (0 : ℝ), (wSix (t ^ 2) : ℂ) by
    have h1 := congr_arg Complex.reCLM hC
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_hat,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_wSix_sq] at h1
    simpa using h1
  let I : ℝ → ℂ := fun δ =>
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2) * (wSixHat_odd (t ^ 2) : ℂ)
  have hI_lim1 : Tendsto I (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), (wSixHat_odd (t ^ 2) : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖(wSixHat_odd (t ^ 2) : ℂ)‖) ?_ ?_ hint_hat.norm ?_
    · refine eventually_nhdsWithin_of_forall (fun δ _ => ?_)
      have hcont_w : Continuous (fun t : ℝ => (wSixHat_odd (t ^ 2) : ℂ)) := by
        have h1 : (fun t : ℝ => (wSixHat_odd (t ^ 2) : ℂ)) =
            fun t => Complex.I * (wSixHat (t ^ 2) - wSixHat (-(t ^ 2))) := by
          ext t; exact wSixHat_odd_ofReal _
        rw [h1]
        exact (continuous_const (y := Complex.I)).mul ((wSixHat_continuous.comp (continuous_pow 2)).sub
          (wSixHat_continuous.comp ((continuous_pow 2).neg)))
      exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))).mul
        hcont_w).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) => ?_)
      filter_upwards with t
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(δ : ℂ) * (t : ℂ) ^ 2).re = -(δ * t ^ 2) := by
        rw [show -(δ : ℂ) * (t : ℂ) ^ 2 = (((-(δ * t ^ 2) : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_re]
      rw [hre]
      have hexp1 : Real.exp (-(δ * t ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Set.mem_Ioi.mp hδ).le (sq_nonneg t)))
      calc Real.exp (-(δ * t ^ 2)) * ‖(wSixHat_odd (t ^ 2) : ℂ)‖
          ≤ 1 * ‖(wSixHat_odd (t ^ 2) : ℂ)‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
        _ = ‖(wSixHat_odd (t ^ 2) : ℂ)‖ := one_mul _
    · filter_upwards with t
      have h0 : (wSixHat_odd (t ^ 2) : ℂ) = Complex.exp (-(0 : ℂ) * (t : ℂ) ^ 2) * (wSixHat_odd (t ^ 2) : ℂ) := by simp
      conv_rhs => rw [h0]
      exact tendsto_nhdsWithin_of_tendsto_nhds
        (((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)).mul
          continuous_const).continuousAt)
  let G : ℝ → ℝ → ℂ := fun δ x =>
    (wSix x : ℂ) * (Complex.I *
      (((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2 -
       ((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2))
  have hI_eq : ∀ δ : ℝ, 0 < δ → I δ = ∫ x in Set.Ioi (0 : ℝ), G δ x := by
    intro δ hδ
    have hw_rep : ∀ t : ℝ, (wSixHat_odd (t ^ 2) : ℂ) =
        ∫ x in Set.Ioi (0 : ℝ), (wSix x : ℂ) * (Complex.I *
          (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2)) -
           Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2))) := by
      intro t
      rw [wSixHat_odd_ofReal, ← fourier_wSix (t ^ 2), ← fourier_wSix (-(t ^ 2)),
        Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have hcut : ∀ ξ : ℝ, (∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ)) =
          ∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (wSix x : ℂ) := by
        intro ξ
        have hEq : (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ)) =
            Set.indicator (Set.Ioi 0) (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (wSix x : ℂ)) := by
          ext x
          by_cases hx : 0 < x
          · simp [Set.indicator, hx, smul_eq_mul]
          · simp [Set.indicator, hx, wSix_of_nonpos (not_lt.mp hx)]
        conv_lhs => rw [hEq]
        exact MeasureTheory.integral_indicator measurableSet_Ioi
      have hint_xi : ∀ ξ : ℝ, IntegrableOn
          (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (wSix x : ℂ)) (Set.Ioi 0) := by
        intro ξ
        have hdom : IntegrableOn (fun x : ℝ => (1 : ℝ) / (1 + x ^ 2)) (Set.Ioi 0) :=
          (integrable_inv_one_add_sq.congr (Eventually.of_forall (fun x => by simp [div_eq_mul_inv]))).integrableOn
        have hcont : Continuous (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (wSix x : ℂ)) :=
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id |>.mul continuous_const)).mul continuous_const)).mul
            (Complex.continuous_ofReal.comp wSix_continuous)
        refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
        filter_upwards with x
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (wSix_nonneg x)]
        exact wSix_le_inv_one_add_sq x
      rw [hcut (t ^ 2), hcut (-(t ^ 2)), ← integral_sub (hint_xi (t ^ 2)) (hint_xi (-(t ^ 2))),
        ← integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      have h1 : (((-2 * Real.pi * x * t ^ 2 : ℝ) : ℂ) * Complex.I) =
          -(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2) := by push_cast; ring
      have h2 : (((-2 * Real.pi * x * -(t ^ 2) : ℝ) : ℂ) * Complex.I) =
          2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2 := by push_cast; ring
      rw [h1, h2]; ring
    dsimp only [I]
    have hrewrite : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2) * (wSixHat_odd (t ^ 2) : ℂ)) =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ),
          ((wSix x : ℂ) * Complex.I) *
            (Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2) -
             Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      rw [hw_rep t, ← integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      have hrearr : Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2) * ((wSix x : ℂ) * (Complex.I *
          (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2)) -
           Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2)))) =
          ((wSix x : ℂ) * Complex.I) *
            (Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2) * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2)) -
             Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2)) := by
        ring
      rw [hrearr, ← Complex.exp_add, ← Complex.exp_add]
      refine congrArg (((wSix x : ℂ) * Complex.I) * ·) (congrArg₂ (· - ·)
        (congrArg Complex.exp (by ring)) (congrArg Complex.exp (by ring)))
    rw [hrewrite]
    have hprod_int : Integrable (Function.uncurry (fun t x : ℝ =>
        ((wSix x : ℂ) * Complex.I) *
          (Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2) -
           Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2))))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hc1 : Continuous (fun p : ℝ × ℝ => (wSix p.2 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp (wSix_continuous.comp continuous_snd)).mul continuous_const
      have hc2 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ) ^ 2)) :=
        Complex.continuous_exp.comp
          (((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg).mul
            ((Complex.continuous_ofReal.comp continuous_fst).pow 2))
      have hc3 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ) ^ 2)) :=
        Complex.continuous_exp.comp
          (((continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg).mul
            ((Complex.continuous_ofReal.comp continuous_fst).pow 2))
      have hcont_f : Continuous (Function.uncurry (fun t x : ℝ =>
          ((wSix x : ℂ) * Complex.I) *
            (Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2) -
             Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)))) :=
        hc1.mul (hc2.sub hc3)
      have hint_t : IntegrableOn (fun t : ℝ => 2 * Real.exp (-δ * t ^ 2)) (Set.Ioi 0) :=
        ((integrable_exp_neg_mul_sq hδ).const_mul 2).integrableOn
      have hint_x : IntegrableOn (fun x : ℝ => wSix x) (Set.Ioi 0) := by
        have hdom : IntegrableOn (fun x : ℝ => (1 : ℝ) / (1 + x ^ 2)) (Set.Ioi 0) :=
          (integrable_inv_one_add_sq.congr (Eventually.of_forall (fun x => by simp [div_eq_mul_inv]))).integrableOn
        exact Integrable.mono' hdom wSix_continuous.aestronglyMeasurable
          (Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (wSix_nonneg x)]; exact wSix_le_inv_one_add_sq x))
      refine Integrable.mono' (hint_t.mul_prod hint_x) hcont_f.aestronglyMeasurable ?_
      filter_upwards with ⟨t, x⟩
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (wSix_nonneg x)]
      have hre1 : (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2).re = -(δ * t ^ 2) := by
        have harg : -((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2 =
            (((-(δ * t ^ 2) : ℝ) : ℂ)) + (((-(2 * Real.pi * x * t ^ 2) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hre2 : (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2).re = -(δ * t ^ 2) := by
        have harg : -((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2 =
            (((-(δ * t ^ 2) : ℝ) : ℂ)) + (((2 * Real.pi * x * t ^ 2 : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hnorm_sum : ‖Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2) -
          Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)‖ ≤
          2 * Real.exp (-δ * t ^ 2) := by
        calc _ ≤ ‖Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)‖ +
              ‖Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)‖ := norm_sub_le _ _
          _ = Real.exp (-(δ * t ^ 2)) + Real.exp (-(δ * t ^ 2)) := by rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2]
          _ = 2 * Real.exp (-δ * t ^ 2) := by ring_nf
      calc wSix x * ‖Complex.exp _ - Complex.exp _‖
          ≤ wSix x * (2 * Real.exp (-δ * t ^ 2)) := mul_le_mul_of_nonneg_left hnorm_sum (wSix_nonneg x)
        _ = 2 * Real.exp (-δ * t ^ 2) * wSix x := mul_comm _ _
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    dsimp only [G]
    rw [integral_const_mul, mul_assoc]
    congr 1; congr 1
    have hb1 : 0 < ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re := by
      have : ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = δ := by simp [Complex.mul_re]
      rw [this]; exact hδ
    have hb2 : 0 < ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re := by
      have : ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = δ := by simp [Complex.mul_re]
      rw [this]; exact hδ
    have hint_g : ∀ b : ℂ, 0 < b.re → IntegrableOn (fun t : ℝ => Complex.exp (-b * (t : ℂ) ^ 2)) (Set.Ioi 0) := by
      intro b hb
      refine Integrable.mono' (integrable_exp_neg_mul_sq hb).integrableOn
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Complex.norm_exp]
      have : (-b * (t : ℂ) ^ 2).re = -b.re * t ^ 2 := by
        rw [show (t : ℂ) ^ 2 = (((t ^ 2 : ℝ) : ℂ)) by push_cast; rfl, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re]; ring
      rw [this]
    rw [integral_sub (hint_g _ hb1) (hint_g _ hb2), integral_gaussian_complex_Ioi hb1,
      integral_gaussian_complex_Ioi hb2]
  have hI_lim2 : Tendsto I (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), (wSix x : ℂ) * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ))) := by
    have hdom_x : IntegrableOn (fun x : ℝ => wSix x / Real.sqrt (2 * x)) (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun x : ℝ => (2 : ℝ) / (1 + x ^ 2)) (Set.Ioi 0) :=
        ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun x => by
          simp [div_eq_mul_inv]))).integrableOn
      have hmeas : AEStronglyMeasurable (fun x : ℝ => wSix x / Real.sqrt (2 * x))
          (volume.restrict (Set.Ioi 0)) :=
        (wSix_continuous.continuousOn.div
          (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
          (fun x hx => (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) (Set.mem_Ioi.mp hx))).ne')).aestronglyMeasurable
          measurableSet_Ioi
      refine Integrable.mono' hdom hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      rw [Real.norm_of_nonneg (div_nonneg (wSix_nonneg x) (Real.sqrt_nonneg _))]
      by_cases hx1 : x ≤ 1
      · rw [wSix_pos_eq hx_pos]
        have h1 : x ^ 6 * Real.exp (-2 * Real.pi * x) ≤ x ^ 6 := by
          have : Real.exp (-2 * Real.pi * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
          nlinarith [pow_nonneg hx_pos.le 6]
        have hsq : x ≤ Real.sqrt (2 * x) := by
          conv_lhs => rw [← Real.sqrt_sq hx_pos.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hx6 : x ^ 6 / Real.sqrt (2 * x) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          have hx5 : x ^ 5 ≤ 1 := pow_le_one₀ hx_pos.le hx1
          calc x ^ 6 = x ^ 5 * x := by ring
            _ ≤ 1 * Real.sqrt (2 * x) := mul_le_mul hx5 hsq hx_pos.le zero_le_one
            _ = Real.sqrt (2 * x) := one_mul _
        have hle2 : (1 : ℝ) ≤ 2 / (1 + x ^ 2) := by
          rw [le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]; nlinarith
        exact (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans (hx6.trans hle2)
      · push Not at hx1
        have hsq : 1 ≤ Real.sqrt (2 * x) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        calc wSix x / Real.sqrt (2 * x) ≤ wSix x / 1 :=
              div_le_div_of_nonneg_left (wSix_nonneg x) (by norm_num) hsq
          _ = wSix x := div_one _
          _ ≤ 1 / (1 + x ^ 2) := wSix_le_inv_one_add_sq x
          _ ≤ 2 / (1 + x ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hG_lim : Tendsto (fun δ => ∫ x in Set.Ioi (0 : ℝ), G δ x) (𝓝[>] 0)
        (𝓝 (∫ x in Set.Ioi (0 : ℝ), (wSix x : ℂ) * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun x => wSix x / Real.sqrt (2 * x)) ?_ ?_ hdom_x ?_
      · refine eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) => ?_)
        have hδpos : 0 < δ := Set.mem_Ioi.mp hδ
        have hcont : Continuous (G δ) := by
          unfold G
          refine (Complex.continuous_ofReal.comp wSix_continuous).mul ((continuous_const (y := Complex.I)).mul ?_)
          have hc_pos : ∀ s : ℝ, Continuous (fun x : ℝ =>
              ((Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) / 2) := by
            intro s
            refine Continuous.div_const (continuous_iff_continuousAt.mpr (fun x => ?_)) 2
            have hne : (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ≠ 0 := by
              intro h0; have hre := congr_arg Complex.re h0; simp [Complex.mul_re] at hre; linarith
            have hslit : (Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ∈ Complex.slitPlane := by
              rw [Complex.mem_slitPlane_iff]; left
              rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                Complex.inv_re]
              have hre : ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).re = δ := by
                simp [Complex.mul_re]
              rw [hre]; exact mul_pos Real.pi_pos (div_pos hδpos (Complex.normSq_pos.mpr hne))
            have hden_cont : Continuous (fun y : ℝ =>
                (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) :=
              continuous_const.add
                (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
            have hc_div : ContinuousAt (fun y : ℝ =>
                (Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)))) x :=
              (continuousAt_const (y := (Real.pi : ℂ))).div hden_cont.continuousAt hne
            exact ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ))
              (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit) hc_div
          have h1 : Continuous (fun x : ℝ =>
              ((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2) := by
            simpa using hc_pos 1
          have h2 : Continuous (fun x : ℝ =>
              ((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2) := by
            simpa [sub_eq_add_neg] using hc_pos (-1)
          exact h1.sub h2
        exact hcont.aestronglyMeasurable
      · refine eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) => ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx_pos : 0 < x := Set.mem_Ioi.mp hx
        dsimp only [G]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (wSix_nonneg x)]
        have hcp_bd : ∀ s : ℝ, |s| = 1 →
            ‖((Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ)‖ ≤
              1 / Real.sqrt (2 * x) := by
          intro s hs
          set w : ℂ := (Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))
          have hden_ne : (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ≠ 0 := by
            intro h0; have hre := congr_arg Complex.re h0; simp [Complex.mul_re] at hre
            linarith [Set.mem_Ioi.mp hδ]
          have hw_ne : w ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_pos.ne') hden_ne
          have hnorm_half : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
            rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
            have hre_log : (Complex.log w * (1 / 2 : ℂ)).re = Real.log ‖w‖ * (1 / 2) := by
              rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]
            rw [hre_log, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne), ← Real.sqrt_eq_rpow]
          rw [hnorm_half, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          have hden_ge : 2 * Real.pi * x ≤ ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ := by
            have him : ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).im =
                s * (2 * Real.pi * x) := by simp [Complex.mul_im, Complex.mul_re]
            calc 2 * Real.pi * x = |s * (2 * Real.pi * x)| := by
                  rw [abs_mul, hs, one_mul, abs_of_pos (by positivity)]
              _ = |((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).im| := by rw [him]
              _ ≤ ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ := Complex.abs_im_le_norm _
          have hdiv_le : Real.pi / ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ ≤
              1 / (2 * x) := by
            calc Real.pi / ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖
                ≤ Real.pi / (2 * Real.pi * x) :=
                  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden_ge
              _ = 1 / (2 * x) := by field_simp [Real.pi_pos.ne', hx_pos.ne']
          calc Real.sqrt (Real.pi / ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖)
              ≤ Real.sqrt (1 / (2 * x)) := Real.sqrt_le_sqrt hdiv_le
            _ = 1 / Real.sqrt (2 * x) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        have hb1 := hcp_bd 1 (by norm_num)
        have hb2 := hcp_bd (-1) (by norm_num)
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul, ← sub_eq_add_neg] at hb1 hb2
        have hsum_le : ‖((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2 -
            ((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2‖ ≤
            1 / Real.sqrt (2 * x) := by
          calc _ ≤ ‖((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2‖ +
                ‖((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2‖ :=
                norm_sub_le _ _
            _ = ‖((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ)‖ / 2 +
                ‖((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ)‖ / 2 := by
                rw [norm_div, norm_div, Complex.norm_ofNat]
            _ ≤ (1 / Real.sqrt (2 * x)) / 2 + (1 / Real.sqrt (2 * x)) / 2 := by linarith
            _ = 1 / Real.sqrt (2 * x) := by ring
        calc wSix x * ‖_‖ ≤ wSix x * (1 / Real.sqrt (2 * x)) :=
              mul_le_mul_of_nonneg_left hsum_le (wSix_nonneg x)
          _ = wSix x / Real.sqrt (2 * x) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx_pos : 0 < x := Set.mem_Ioi.mp hx
        dsimp only [G]
        rw [← cpow_two_pi_I_sub_conj hx_pos]
        refine Tendsto.const_mul (wSix x : ℂ) (Tendsto.const_mul Complex.I ?_)
        have hlim_pm : ∀ s : ℝ, s ≠ 0 →
            Tendsto (fun δ : ℝ =>
              ((Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) / 2)
              (𝓝[>] 0)
              (𝓝 (((Real.pi : ℂ) / ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) / 2)) := by
          intro s hs
          have hden_ne : (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ≠ 0 := by
            refine mul_ne_zero (by exact_mod_cast hs)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne'))
                Complex.I_ne_zero) (by exact_mod_cast hx_pos.ne'))
          have hslit : (Real.pi : ℂ) / ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ∈ Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff]; right
            have hsimp : (Real.pi : ℂ) / ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) =
                (((-(1 / (2 * s * x)) : ℝ) : ℂ)) * Complex.I := by
              have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
              have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
              have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
              push_cast; field_simp [hpi, hxC, hsC, Complex.I_ne_zero]
              linear_combination Complex.I_sq
            rw [hsimp, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
            simp only [mul_one, zero_mul, add_zero]
            exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) hx_pos.ne'))
          have hden_cont : Continuous (fun δ : ℝ =>
              (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) :=
            Complex.continuous_ofReal.add continuous_const
          have hden_lim : Tendsto (fun δ : ℝ =>
              (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))
              (𝓝[>] 0) (𝓝 ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) := by
            simpa [zero_add] using tendsto_nhdsWithin_of_tendsto_nhds (hden_cont.continuousAt (x := (0 : ℝ))).tendsto
          have hdiv_lim := (tendsto_const_nhds (x := (Real.pi : ℂ))).div hden_lim hden_ne
          exact ((continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).tendsto.comp hdiv_lim).div_const 2
        have hp1 := hlim_pm 1 one_ne_zero
        have hm1 := hlim_pm (-1) (by norm_num)
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul, ← sub_eq_add_neg] at hp1 hm1
        exact hp1.sub hm1
    exact hG_lim.congr' (eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
      (hI_eq δ (Set.mem_Ioi.mp hδ)).symm))
  have hcov : (∫ x in Set.Ioi (0 : ℝ), (wSix x : ℂ) * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ)) =
      ∫ t in Set.Ioi (0 : ℝ), (wSix (t ^ 2) : ℂ) := by
    have himg : (fun t : ℝ => t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; positivity
      · intro hx; exact ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩
    have hinj : Set.InjOn (fun t : ℝ => t ^ 2) (Set.Ioi (0 : ℝ)) := by
      intro t₁ ht₁ t₂ ht₂ h
      have h1 := congr_arg Real.sqrt h
      simpa [Real.sqrt_sq (Set.mem_Ioi.mp ht₁).le, Real.sqrt_sq (Set.mem_Ioi.mp ht₂).le] using h1
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u ^ 2) (2 * t) (Set.Ioi 0) t := by
      intro t _; simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun x : ℝ => (wSix x : ℂ) * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ))
    rw [himg] at hsub
    rw [hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [abs_of_pos (by positivity : 0 < 2 * t), Real.sqrt_sq ht_pos.le, Complex.real_smul]
    push_cast; field_simp [ht_pos.ne']
  rw [← hcov]
  exact tendsto_nhds_unique hI_lim1 hI_lim2

lemma fresnel_wSix_jac (u : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), wSixHat_jac u (t ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), wSix (t ^ 2) := by
  unfold wSixHat_jac
  split_ifs
  · exact fresnel_wSix_even
  · exact fresnel_wSix_odd

/-- Helper: `jacobiDirichletChar u` is real-valued, so `(jacobiDirichletChar u)⁻¹ = jacobiDirichletChar u`. -/
lemma jacobiDirichletChar_inv_eq {u : ℕ} [NeZero u] (a : ZMod u) :
    (jacobiDirichletChar u)⁻¹ a = jacobiDirichletChar u a := by
  have ha : a = (a.val : ZMod u) := (ZMod.natCast_zmod_val a).symm
  rw [ha]
  by_cases hu : IsUnit (a.val : ZMod u)
  · rw [MulChar.inv_apply_eq_inv]
    rw [jacobiDirichletChar_natCast]
    have hcop : Nat.Coprime a.val u := (ZMod.isUnit_iff_coprime a.val u).mp hu
    have hsq : jacobiSym (a.val : ℤ) u ^ 2 = 1 :=
      jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop.gcd_eq_one)
    have h1 : (jacobiSym (a.val : ℤ) u : ℂ) * (jacobiSym (a.val : ℤ) u : ℂ) = 1 := by
      exact_mod_cast (by simpa [sq] using hsq)
    rw [Ring.inverse_eq_inv']
    exact inv_eq_of_mul_eq_one_right h1
  · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]

/-- **Unified twisted Poisson summation for `jacobiDirichletChar u`** (`u ≥ 2` odd squarefree). -/
theorem poisson_wSix_jacobi_oddSqf {u : ℕ} [NeZero u] (hu2 : 2 ≤ u) (hodd : Odd u) (hsqf : Squarefree u)
    {X : ℝ} (hX : 0 < X) :
    (∑' n : ℕ, (jacobiSym (n : ℤ) u : ℂ) * (wSix ((n : ℝ) / X) : ℂ)) =
      ((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
        ∑' k : ℕ, (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (u : ℝ)) : ℂ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hprim : (jacobiDirichletChar u).IsPrimitive := jacobiDirichletChar_isPrimitive hodd hsqf
  have hgs := gaussSum_jacobiDirichletChar_oddSqf u hodd hsqf
  have hlhs : (∑' n : ℕ, (jacobiSym (n : ℤ) u : ℂ) * (wSix ((n : ℝ) / X) : ℂ)) =
      ∑' n : ℕ, jacobiDirichletChar u (n : ZMod u) * (wSix ((n : ℝ) / X) : ℂ) :=
    tsum_congr (fun n => by rw [jacobiDirichletChar_natCast])
  rw [hlhs, poisson_wSix_primitive_char (jacobiDirichletChar u) hprim hX, hgs]
  have hpref : ((X / (u : ℝ) : ℝ) : ℂ) * (eps4 u * (Real.sqrt (u : ℝ) : ℂ)) =
      ((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) * eps4 u := by
    have hsq : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hmul : Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) = (u : ℝ) := Real.mul_self_sqrt hu_pos.le
    rw [mul_left_comm, mul_comm (eps4 u), ← Complex.ofReal_mul]
    refine congrArg (· * eps4 u) (congrArg Complex.ofReal ?_)
    field_simp [hu_pos.ne', hsq]; nlinarith [hmul]
  rw [hpref, mul_assoc]
  refine congrArg (((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) * ·) ?_
  let g : ℤ → ℂ := fun h => (jacobiDirichletChar u)⁻¹ (h : ZMod u) * wSixHat ((h : ℝ) * X / (u : ℝ))
  have hsum_int : Summable g := by
    have hc : 0 < X / (u : ℝ) := div_pos hX hu_pos
    refine Summable.of_norm_bounded (summable_wSixHat_int hc) (fun h => ?_)
    dsimp only [g]
    rw [norm_mul, jacobiDirichletChar_inv_eq]
    have hχ1 : ‖jacobiDirichletChar u (h : ZMod u)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have harg : (h : ℝ) * X / (u : ℝ) = (h : ℝ) * (X / (u : ℝ)) := mul_div_assoc _ _ _
    rw [harg]
    calc ‖jacobiDirichletChar u (h : ZMod u)‖ * ‖wSixHat ((h : ℝ) * (X / (u : ℝ)))‖
        ≤ 1 * ‖wSixHat ((h : ℝ) * (X / (u : ℝ)))‖ := mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
      _ = ‖wSixHat ((h : ℝ) * (X / (u : ℝ)))‖ := one_mul _
  have hpos : Summable (fun n : ℕ => g (n : ℤ)) := hsum_int.comp_injective Int.ofNat_injective
  have hneg : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) :=
    hsum_int.comp_injective (fun a b h => by omega)
  have hpos_succ : Summable (fun n : ℕ => g (((n + 1 : ℕ) : ℤ))) :=
    hsum_int.comp_injective (fun a b h => by omega)
  have hzero : jacobiDirichletChar u (0 : ZMod u) = 0 := by
    have : Nontrivial (ZMod u) := ZMod.nontrivial_iff.mpr (by omega)
    exact MulChar.map_zero _
  have h0_term : g (0 : ℤ) = 0 := by
    dsimp only [g]; rw [jacobiDirichletChar_inv_eq, Int.cast_zero, hzero, zero_mul]
  have hrhs_sum : Summable (fun k : ℕ =>
      (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (u : ℝ)) : ℂ)) := by
    have hc : 0 < X / (u : ℝ) := div_pos hX hu_pos
    refine Summable.of_norm_bounded (((summable_wSixHat_int hc).comp_injective Int.ofNat_injective).mul_left 2)
      (fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← jacobiDirichletChar_natCast]
    have hχ1 : ‖jacobiDirichletChar u (k : ZMod u)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hjac_le : |wSixHat_jac u ((k : ℝ) * X / (u : ℝ))| ≤ 2 * ‖wSixHat ((k : ℝ) * (X / (u : ℝ)))‖ := by
      have harg : (k : ℝ) * X / (u : ℝ) = (k : ℝ) * (X / (u : ℝ)) := mul_div_assoc _ _ _
      rw [harg]
      unfold wSixHat_jac
      split_ifs
      · rw [show |wSixHat_even _| = ‖(wSixHat_even _ : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs],
          wSixHat_even_ofReal, wSixHat_neg]
        calc ‖wSixHat _ + starRingEnd ℂ (wSixHat _)‖ ≤ ‖wSixHat _‖ + ‖starRingEnd ℂ (wSixHat _)‖ := norm_add_le _ _
          _ = 2 * ‖wSixHat _‖ := by rw [RCLike.norm_conj]; ring
      · rw [show |wSixHat_odd _| = ‖(wSixHat_odd _ : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs],
          wSixHat_odd_ofReal, norm_mul, Complex.norm_I, one_mul, wSixHat_neg]
        calc ‖wSixHat _ - starRingEnd ℂ (wSixHat _)‖ ≤ ‖wSixHat _‖ + ‖starRingEnd ℂ (wSixHat _)‖ := norm_sub_le _ _
          _ = 2 * ‖wSixHat _‖ := by rw [RCLike.norm_conj]; ring
    calc ‖jacobiDirichletChar u (k : ZMod u)‖ * |wSixHat_jac u ((k : ℝ) * X / (u : ℝ))|
        ≤ 1 * (2 * ‖wSixHat ((k : ℝ) * (X / (u : ℝ)))‖) := mul_le_mul hχ1 hjac_le (abs_nonneg _) zero_le_one
      _ = 2 * ‖wSixHat ((k : ℝ) * (X / (u : ℝ)))‖ := one_mul _
  have hneg1 : jacobiDirichletChar u (-1 : ZMod u) = if u % 4 = 1 then 1 else -1 := by
    have hcast : (-1 : ZMod u) = ((u - 1 : ℕ) : ZMod u) := by
      rw [Nat.cast_sub (by omega : 1 ≤ u), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hcast, jacobiDirichletChar_natCast]
    have hmod : ((u - 1 : ℕ) : ℤ) % (u : ℤ) = (-1 : ℤ) % (u : ℤ) := by
      have h1 : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
      rw [h1, show (u : ℤ) - 1 = (-1 : ℤ) + (u : ℤ) * 1 by ring, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hodd]
    have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by rcases hodd with ⟨t, rfl⟩; omega
    rcases hu4 with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1]; simp [h1]
    · rw [ZMod.χ₄_nat_three_mod_four h3]; simp [show u % 4 ≠ 1 by omega]
  change eps4 u * ∑' h : ℤ, g h = _
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos.tsum_eq_zero_add, Nat.cast_zero, h0_term, zero_add,
    ← hpos_succ.tsum_add hneg, ← tsum_mul_left, hrhs_sum.tsum_eq_zero_add]
  have h0_rhs : (jacobiSym ((0 : ℕ) : ℤ) u : ℂ) * (wSixHat_jac u (((0 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) = 0 := by
    rw [← jacobiDirichletChar_natCast, Nat.cast_zero, hzero, zero_mul]
  rw [h0_rhs, zero_add]
  refine tsum_congr (fun n => ?_)
  dsimp only [g]
  rw [jacobiDirichletChar_inv_eq, jacobiDirichletChar_inv_eq]
  have hpos_chi : jacobiDirichletChar u ((((n + 1 : ℕ) : ℤ) : ZMod u)) = (jacobiSym ((n + 1 : ℕ) : ℤ) u : ℂ) := by
    rw [Int.cast_natCast, jacobiDirichletChar_natCast]
  have hneg_chi : jacobiDirichletChar u (((-((n : ℤ) + 1) : ℤ) : ZMod u)) =
      (if u % 4 = 1 then 1 else -1) * (jacobiSym ((n + 1 : ℕ) : ℤ) u : ℂ) := by
    rw [show (((-((n : ℤ) + 1) : ℤ) : ZMod u)) = (-1 : ZMod u) * ((n + 1 : ℕ) : ZMod u) by push_cast; ring,
      map_mul, hneg1, jacobiDirichletChar_natCast]
  have hpos_arg : ((((n + 1 : ℕ) : ℤ) : ℝ) * X / (u : ℝ)) = ((n + 1 : ℕ) : ℝ) * X / (u : ℝ) := by simp
  have hneg_arg : (((-((n : ℤ) + 1) : ℤ) : ℝ) * X / (u : ℝ)) = -(((n + 1 : ℕ) : ℝ) * X / (u : ℝ)) := by
    push_cast; ring
  rw [hpos_chi, hneg_chi, hpos_arg, hneg_arg]
  unfold eps4 wSixHat_jac
  split_ifs
  · rw [wSixHat_even_ofReal]; ring
  · rw [wSixHat_odd_ofReal]; ring

/-- Parity decomposition for any summable `f : ℕ → E` over a normed space. -/
private lemma tsum_odd_eq_sub_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℕ → E) (hf : Summable f) :
    (∑' n : ℕ, if Odd n then f n else 0) = (∑' n : ℕ, f n) - ∑' m : ℕ, f (2 * m) := by
  let e : Bool × ℕ ≃ ℕ :=
    { toFun := fun p => if p.1 then 2 * p.2 + 1 else 2 * p.2
      invFun := fun n => (decide (n % 2 = 1), n / 2)
      left_inv := by
        rintro ⟨b, k⟩; cases b
        · simp
        · simp; omega
      right_inv := by
        intro n; by_cases h : n % 2 = 1 <;> simp [h] <;> omega }
  have h1 : (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k + 1)) + (∑' k : ℕ, f (2 * k)) := by
    rw [← Equiv.tsum_eq e]
    have hsp : Summable (fun p : Bool × ℕ => f (e p)) := hf.comp_injective e.injective
    rw [Summable.tsum_prod' hsp (fun b => hsp.comp_injective (fun _ _ h => by simpa using h)),
      tsum_fintype, Fintype.sum_bool]
    simp [e]
  have h2 : (∑' n : ℕ, if Odd n then f n else 0) = ∑' k : ℕ, f (2 * k + 1) := by
    have hodd_sum : Summable (fun n : ℕ => if Odd n then f n else 0) :=
      Summable.of_norm_bounded hf.norm (fun n => by split_ifs <;> simp)
    rw [← Equiv.tsum_eq e]
    have hsp : Summable (fun p : Bool × ℕ => if Odd (e p) then f (e p) else 0) :=
      hodd_sum.comp_injective e.injective
    rw [Summable.tsum_prod' hsp (fun b => hsp.comp_injective (fun _ _ h => by simpa using h)),
      tsum_fintype, Fintype.sum_bool]
    have htrue : (∑' k : ℕ, if Odd (e (true, k)) then f (e (true, k)) else 0) = ∑' k : ℕ, f (2 * k + 1) :=
      tsum_congr (fun k => by simp [e])
    have hfalse : (∑' k : ℕ, if Odd (e (false, k)) then f (e (false, k)) else 0) = 0 := by
      rw [show (fun k : ℕ => if Odd (e (false, k)) then f (e (false, k)) else 0) = fun _ => 0 from
        funext (fun k => by simp [e, Nat.odd_iff]), tsum_zero]
    rw [htrue, hfalse, add_zero]
  rw [h2, h1, add_sub_cancel_right]

/-- Odd-index specialization of `poisson_wSix_jacobi_oddSqf`:
`∑_{m odd} (m/u) W(m/X) = (X/√u) * (1/2 ∑_k (k/u) Ŵ_u(kX/u) - (2/u)/2 ∑_{k odd} (k/u) Ŵ_u(kX/(2u)))`. -/
theorem poisson_wSix_jacobi_oddSqf_odd {u : ℕ} [NeZero u] (hu2 : 2 ≤ u) (hodd : Odd u) (hsqf : Squarefree u)
    {X : ℝ} (hX : 0 < X) :
    (∑' m : ℕ, if Odd m then (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / X) : ℂ) else 0) =
      ((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * (∑' k : ℕ, (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (u : ℝ)) : ℂ)) -
         ((jacobiSym (2 : ℤ) u : ℂ) / 2) *
          (∑' k : ℕ, if Odd k then (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (2 * (u : ℝ))) : ℂ) else 0)) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hsum_w : ∀ Y : ℝ, 0 < Y → Summable (fun n : ℕ => (jacobiSym (n : ℤ) u : ℂ) * (wSix ((n : ℝ) / Y) : ℂ)) := by
    intro Y hY
    refine Summable.of_norm_bounded ((summable_wSix_int hY).comp_injective Int.ofNat_injective) (fun n => ?_)
    rw [norm_mul, ← jacobiDirichletChar_natCast]
    have hχ1 : ‖jacobiDirichletChar u (n : ZMod u)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    calc ‖jacobiDirichletChar u (n : ZMod u)‖ * ‖(wSix ((n : ℝ) / Y) : ℂ)‖
        ≤ 1 * ‖(wSix ((n : ℝ) / Y) : ℂ)‖ := mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
      _ = ‖(wSix (((n : ℤ) : ℝ) / Y) : ℂ)‖ := by simp
  have hsum_hat : ∀ Y : ℝ, 0 < Y → Summable (fun k : ℕ =>
      (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * Y / (u : ℝ)) : ℂ)) := by
    intro Y hY
    have hc : 0 < Y / (u : ℝ) := div_pos hY hu_pos
    refine Summable.of_norm_bounded (((summable_wSixHat_int hc).comp_injective Int.ofNat_injective).mul_left 2) (fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← jacobiDirichletChar_natCast]
    have hχ1 : ‖jacobiDirichletChar u (k : ZMod u)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hjac_le : |wSixHat_jac u ((k : ℝ) * Y / (u : ℝ))| ≤ 2 * ‖wSixHat ((k : ℝ) * (Y / (u : ℝ)))‖ := by
      have harg : (k : ℝ) * Y / (u : ℝ) = (k : ℝ) * (Y / (u : ℝ)) := mul_div_assoc _ _ _
      rw [harg]
      unfold wSixHat_jac
      split_ifs
      · rw [show |wSixHat_even _| = ‖(wSixHat_even _ : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs],
          wSixHat_even_ofReal, wSixHat_neg]
        calc ‖wSixHat _ + starRingEnd ℂ (wSixHat _)‖ ≤ ‖wSixHat _‖ + ‖starRingEnd ℂ (wSixHat _)‖ := norm_add_le _ _
          _ = 2 * ‖wSixHat _‖ := by rw [RCLike.norm_conj]; ring
      · rw [show |wSixHat_odd _| = ‖(wSixHat_odd _ : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs],
          wSixHat_odd_ofReal, norm_mul, Complex.norm_I, one_mul, wSixHat_neg]
        calc ‖wSixHat _ - starRingEnd ℂ (wSixHat _)‖ ≤ ‖wSixHat _‖ + ‖starRingEnd ℂ (wSixHat _)‖ := norm_sub_le _ _
          _ = 2 * ‖wSixHat _‖ := by rw [RCLike.norm_conj]; ring
    calc ‖jacobiDirichletChar u (k : ZMod u)‖ * |wSixHat_jac u ((k : ℝ) * Y / (u : ℝ))|
        ≤ 1 * (2 * ‖wSixHat ((k : ℝ) * (Y / (u : ℝ)))‖) := mul_le_mul hχ1 hjac_le (abs_nonneg _) zero_le_one
      _ = 2 * ‖wSixHat ((k : ℝ) * (Y / (u : ℝ)))‖ := one_mul _
  -- Step 1: Split `∑_{m odd} = ∑_m - (2/u) ∑_m W(m/(X/2))` and apply Poisson to both!
  rw [tsum_odd_eq_sub_even _ (hsum_w X hX)]
  have heven_lhs : (∑' m : ℕ, (jacobiSym ((2 * m : ℕ) : ℤ) u : ℂ) * (wSix (((2 * m : ℕ) : ℝ) / X) : ℂ)) =
      (jacobiSym (2 : ℤ) u : ℂ) * ∑' m : ℕ, (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (X / 2)) : ℂ) := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, Int.cast_mul, mul_assoc]
    refine congrArg (fun z => (jacobiSym (2 : ℤ) u : ℂ) * ((jacobiSym (m : ℤ) u : ℂ) * z))
      (congrArg Complex.ofReal (congrArg wSix (by push_cast; ring)))
  rw [heven_lhs, poisson_wSix_jacobi_oddSqf hu2 hodd hsqf hX,
    poisson_wSix_jacobi_oddSqf hu2 hodd hsqf (half_pos hX)]
  -- Step 2: Split the `(X/2)` dual sum into odd and even `k = 2m`; the even `k` cancels half of the `X` sum!
  have h2sq : (jacobiSym (2 : ℤ) u : ℂ) * (jacobiSym (2 : ℤ) u : ℂ) = 1 := by
    have hcop2 : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2; rcases h2 with ⟨k, rfl⟩; rcases hodd with ⟨t, ht⟩; omega)
    have hsq := jacobiSym.sq_one (a := (2 : ℤ)) (b := u)
      (by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]; exact hcop2.gcd_eq_one)
    exact_mod_cast (by simpa [sq] using hsq)
  have hdual_split := tsum_odd_eq_sub_even
    (fun k : ℕ => (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * (X / 2) / (u : ℝ)) : ℂ))
    (hsum_hat (X / 2) (half_pos hX))
  have hdual_even : (∑' m : ℕ, (jacobiSym ((2 * m : ℕ) : ℤ) u : ℂ) *
        (wSixHat_jac u (((2 * m : ℕ) : ℝ) * (X / 2) / (u : ℝ)) : ℂ)) =
      (jacobiSym (2 : ℤ) u : ℂ) *
        ∑' m : ℕ, (jacobiSym (m : ℤ) u : ℂ) * (wSixHat_jac u ((m : ℝ) * X / (u : ℝ)) : ℂ) := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, Int.cast_mul, mul_assoc]
    refine congrArg (fun z => (jacobiSym (2 : ℤ) u : ℂ) * ((jacobiSym (m : ℤ) u : ℂ) * z))
      (congrArg Complex.ofReal (congrArg (wSixHat_jac u) (by push_cast; ring)))
  have hdual_odd : (∑' k : ℕ, if Odd k then (jacobiSym (k : ℤ) u : ℂ) *
        (wSixHat_jac u ((k : ℝ) * (X / 2) / (u : ℝ)) : ℂ) else 0) =
      ∑' k : ℕ, if Odd k then (jacobiSym (k : ℤ) u : ℂ) *
        (wSixHat_jac u ((k : ℝ) * X / (2 * (u : ℝ))) : ℂ) else 0 :=
    tsum_congr (fun k => by
      by_cases hk : Odd k
      · simp only [hk, ↓reduceIte]
        refine congrArg (fun z => (jacobiSym (k : ℤ) u : ℂ) * z)
          (congrArg Complex.ofReal (congrArg (wSixHat_jac u) (by ring)))
      · simp [hk])
  rw [hdual_even, hdual_odd] at hdual_split
  set P : ℂ := ((X / Real.sqrt (u : ℝ) : ℝ) : ℂ)
  set S_all : ℂ := ∑' k : ℕ, (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (u : ℝ)) : ℂ)
  set S_odd : ℂ := ∑' k : ℕ, if Odd k then (jacobiSym (k : ℤ) u : ℂ) *
      (wSixHat_jac u ((k : ℝ) * X / (2 * (u : ℝ))) : ℂ) else 0
  set S_half : ℂ := ∑' k : ℕ, (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * (X / 2) / (u : ℝ)) : ℂ)
  have hdual_eq : S_half = S_odd + (jacobiSym (2 : ℤ) u : ℂ) * S_all := eq_add_of_sub_eq hdual_split.symm
  have hhalf_pref : (((X / 2) / Real.sqrt (u : ℝ) : ℝ) : ℂ) = P / 2 := by
    dsimp only [P]; push_cast; ring
  rw [hhalf_pref, hdual_eq]
  linear_combination -((P * S_all) / 2) * h2sq

/-! ## Section 2: 1-step sum-to-integral remainder and `wSix` odd-square remainder -/

/-- Elementary 1-step sum-to-integral remainder bound on `(0, ∞)`:
`|∑_{n ≥ 1} f(n) - ∫_0^∞ f(x) dx| ≤ ∫_0^∞ |f'(x)| dx`. -/
theorem sum_sub_integral_le_integral_abs_deriv {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf'_int : IntegrableOn (fun x => |f' x|) (Set.Ioi 0))
    (hf_sum : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℝ))) :
    |(∑' n : ℕ, f ((n + 1 : ℕ) : ℝ)) - ∫ x in Set.Ioi (0 : ℝ), f x| ≤
      ∫ x in Set.Ioi (0 : ℝ), |f' x| := by
  have hunion : (⋃ n : ℕ, Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hn, _⟩; exact lt_of_le_of_lt (Nat.cast_nonneg n) hn
    · intro hx
      refine ⟨Nat.ceil x - 1, ?_, ?_⟩
      · have hpos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.le_ceil x; rw [h0, Nat.cast_zero] at this; linarith)
        have hlt : ((Nat.ceil x - 1 : ℕ) : ℝ) < x := by
          by_contra hle; push Not at hle
          have hc : Nat.ceil x ≤ Nat.ceil x - 1 := Nat.ceil_le.mpr hle
          omega
        exact hlt
      · have hpos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.le_ceil x; rw [h0, Nat.cast_zero] at this; linarith)
        have hEq : Nat.ceil x - 1 + 1 = Nat.ceil x := by omega
        rw [hEq]; exact Nat.le_ceil x
  have hdisj : Pairwise (Function.onFun Disjoint (fun n : ℕ => Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    simp only [Set.mem_Ioc] at hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith
    · have : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith
  have hmeas : ∀ n : ℕ, MeasurableSet (Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun _ => measurableSet_Ioc
  have hint_split : (∫ x in Set.Ioi (0 : ℝ), f x) =
      ∑' n : ℕ, ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x := by
    rw [← hunion]
    exact MeasureTheory.integral_iUnion hmeas hdisj (hunion.symm ▸ hf_int)
  have hint'_split : (∫ x in Set.Ioi (0 : ℝ), |f' x|) =
      ∑' n : ℕ, ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), |f' x| := by
    rw [← hunion]
    exact MeasureTheory.integral_iUnion hmeas hdisj (hunion.symm ▸ hf'_int)
  -- Each interval `[n, n+1]` contributes at most `∫_{Ioc n (n+1)} |f'|`.
  have hpiece : ∀ n : ℕ, |f ((n + 1 : ℕ) : ℝ) - ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x| ≤
      ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), |f' x| := by
    intro n
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hsub_Ici : Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le hn_le]
      intro x hx; exact le_trans (Nat.cast_nonneg n) hx.1
    have hcont_f : ContinuousOn f (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx => (hf_deriv x (le_trans (Nat.cast_nonneg n) hx.1)).continuousAt.continuousWithinAt
    have hcont_f' : ContinuousOn f' (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      hf'_cont.mono (fun x hx => le_trans (Nat.cast_nonneg n) hx.1)
    have hint_f_n : IntervalIntegrable f volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      hcont_f.intervalIntegrable_of_Icc hn_le
    have hconst : f ((n + 1 : ℕ) : ℝ) = ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), f ((n + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const]; push_cast; simp
    have hioc_eq : (∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x) =
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x :=
      (intervalIntegral.integral_of_le hn_le).symm
    have hioc'_eq : (∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), |f' x|) =
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), |f' x| :=
      (intervalIntegral.integral_of_le hn_le).symm
    rw [hioc_eq, hioc'_eq]
    have hdiff : f ((n + 1 : ℕ) : ℝ) - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x =
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (f ((n + 1 : ℕ) : ℝ) - f x) := by
      conv_lhs => rw [hconst]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_f_n]
    rw [hdiff]
    have hbound_pt : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        |f ((n + 1 : ℕ) : ℝ) - f x| ≤ ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), |f' y| := by
      intro x hx
      have hftc : (∫ y in x..((n + 1 : ℕ) : ℝ), f' y) = f ((n + 1 : ℕ) : ℝ) - f x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y hy => hf_deriv y (by
            rw [Set.uIcc_of_le hx.2] at hy; exact le_trans (Nat.cast_nonneg n) (le_trans hx.1 hy.1)))
          ((hf'_cont.mono (fun y (hy : y ∈ Set.Icc x ((n + 1 : ℕ) : ℝ)) =>
            le_trans (Nat.cast_nonneg n) (le_trans hx.1 hy.1))).intervalIntegrable_of_Icc hx.2)
      rw [← hftc]
      have h1 : |∫ y in x..((n + 1 : ℕ) : ℝ), f' y| ≤ ∫ y in x..((n + 1 : ℕ) : ℝ), |f' y| :=
        intervalIntegral.abs_integral_le_integral_abs hx.2
      have h2 : (∫ y in x..((n + 1 : ℕ) : ℝ), |f' y|) ≤ ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), |f' y| := by
        rw [intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hn_le]
        exact MeasureTheory.setIntegral_mono_set
          (hf'_int.mono_set (fun y hy => lt_of_le_of_lt (Nat.cast_nonneg n) hy.1))
          (Eventually.of_forall (fun y => abs_nonneg _))
          (Eventually.of_forall (fun y hy => ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩))
      exact h1.trans h2
    calc |∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (f ((n + 1 : ℕ) : ℝ) - f x)|
        ≤ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), |f ((n + 1 : ℕ) : ℝ) - f x| :=
          intervalIntegral.abs_integral_le_integral_abs hn_le
      _ ≤ ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), (∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), |f' y|) := by
          apply intervalIntegral.integral_mono_on hn_le
          · exact ((continuousOn_const.sub hcont_f).abs).intervalIntegrable_of_Icc hn_le
          · exact intervalIntegrable_const
          · exact hbound_pt
      _ = ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), |f' y| := by
          rw [intervalIntegral.integral_const]; push_cast; simp
  have hsum_int_piece : Summable (fun n : ℕ => ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x) :=
    (MeasureTheory.hasSum_integral_iUnion hmeas hdisj (hunion.symm ▸ hf_int)).summable
  have hsum_abs_piece : Summable (fun n : ℕ => ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), |f' x|) :=
    (MeasureTheory.hasSum_integral_iUnion hmeas hdisj (hunion.symm ▸ hf'_int)).summable
  rw [hint_split, hint'_split, ← hf_sum.tsum_sub hsum_int_piece]
  have hsum_diff : Summable (fun n : ℕ => |f ((n + 1 : ℕ) : ℝ) - ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpiece hsum_abs_piece
  calc |∑' n : ℕ, (f ((n + 1 : ℕ) : ℝ) - ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x)|
      = ‖∑' n : ℕ, (f ((n + 1 : ℕ) : ℝ) - ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖f ((n + 1 : ℕ) : ℝ) - ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), f x‖ :=
        norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hsum_diff)
    _ ≤ ∑' n : ℕ, ∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), |f' x| :=
        hsum_diff.tsum_le_tsum hpiece hsum_abs_piece

/-- Scaling of `∫_{x > 0} g(β x^2) dx = (Real.sqrt β)⁻¹ * ∫_{u > 0} g(u^2) du` for `β > 0`. -/
lemma integral_Ioi_comp_mul_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {β : ℝ} (hβ : 0 < β) :
    (∫ x in Set.Ioi (0 : ℝ), g (β * x ^ 2)) =
      (Real.sqrt β)⁻¹ • ∫ u in Set.Ioi (0 : ℝ), g (u ^ 2) := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have himg : (fun x : ℝ => Real.sqrt β * x) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact mul_pos hs_pos hx
    · intro hu; exact ⟨u / Real.sqrt β, div_pos hu hs_pos, mul_div_cancel₀ u hs_pos.ne'⟩
  have hinj : Set.InjOn (fun x : ℝ => Real.sqrt β * x) (Set.Ioi (0 : ℝ)) :=
    fun x₁ _ x₂ _ h => mul_left_cancel₀ hs_pos.ne' h
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => Real.sqrt β * t) (Real.sqrt β) (Set.Ioi 0) x := by
    intro x _; simpa using ((hasDerivAt_id x).const_mul (Real.sqrt β)).hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => g (u ^ 2))
  rw [himg, abs_of_pos hs_pos] at hsub
  have hmul_eq : (∫ x in Set.Ioi (0 : ℝ), Real.sqrt β • g ((Real.sqrt β * x) ^ 2)) =
      Real.sqrt β • ∫ x in Set.Ioi (0 : ℝ), g (β * x ^ 2) := by
    rw [integral_smul]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [mul_pow, Real.sq_sqrt hβ.le]
  rw [hmul_eq] at hsub
  rw [hsub, inv_smul_smul₀ hs_pos.ne']

/-- Helper: `∑' n : ℕ, 1 / ((n + 1 : ℝ)^2) ≤ 2` (since `∑_{n ≥ 1} 1/n^2 = π^2/6 < 2`). -/
lemma tsum_inv_succ_sq_le_two : (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  have htel : ∀ N : ℕ, (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
    intro N
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']
      have h0 : (1 : ℝ) / (((0 : ℕ) + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      rw [h0]
      have hsum_tel : ∀ K : ℕ, ∑ k ∈ Finset.range K, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
          1 - 1 / ((K + 1 : ℕ) : ℝ) := by
        intro K
        induction K with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      have hbound : ∑ k ∈ Finset.range M, (1 : ℝ) / (((k + 1) + 1 : ℕ) : ℝ) ^ 2 ≤
          ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum; intro k _
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hdiff : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
            1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
          field_simp [hk1.ne', hk2.ne']; push_cast; ring
        rw [hdiff]
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
        nlinarith
      have hle1 : 1 - 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
        linarith
      linarith [hbound.trans_eq (hsum_tel M)]
  exact Real.tsum_le_of_sum_range_le (fun _ => by positivity) htel

/-- Real integral `∫_{v > 0} v^k * exp(-2π v) dv = k! / (2π)^{k+1}`. -/
private lemma integral_Ioi_pow_mul_exp_neg_two_pi (k : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-2 * Real.pi * v)) =
      (k.factorial : ℝ) / (2 * Real.pi) ^ (k + 1) := by
  have hc : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hC := integral_Ioi_pow_mul_cexp_neg hc k
  set Ck : ℝ := (k.factorial : ℝ) / (2 * Real.pi) ^ k + ((k + 2).factorial : ℝ) / (2 * Real.pi) ^ (k + 2)
  have hint_real : IntegrableOn (fun v : ℝ => (v : ℂ) ^ k * Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (v : ℂ))) (Set.Ioi 0) := by
    have hinv : IntegrableOn (fun v : ℝ => Ck / (1 + v ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul Ck).congr (Eventually.of_forall (fun v => by
        simp [div_eq_mul_inv]))).integrableOn
    have hcont : Continuous (fun v : ℝ => (v : ℂ) ^ k * Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (v : ℂ))) :=
      (Complex.continuous_ofReal.pow k).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    refine Integrable.mono' hinv hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := Set.mem_Ioi.mp hv
    have hn : ‖(v : ℂ) ^ k * Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (v : ℂ))‖ =
        v ^ k * Real.exp (-2 * Real.pi * v) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, Complex.norm_exp]
      congr 2; simp [Complex.mul_re]
    rw [hn, le_div_iff₀ (by positivity)]
    have hmul : v ^ k * Real.exp (-2 * Real.pi * v) * (1 + v ^ 2) =
        v ^ k * Real.exp (-2 * Real.pi * v) + v ^ (k + 2) * Real.exp (-2 * Real.pi * v) := by ring
    rw [hmul]
    exact add_le_add (pow_mul_exp_neg_two_pi_le hv_pos k) (pow_mul_exp_neg_two_pi_le hv_pos (k + 2))
  have hre_comm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_real
  have hcast_eq : (fun v : ℝ => ((v : ℂ) ^ k * Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (v : ℂ))).re) =
      fun v : ℝ => v ^ k * Real.exp (-2 * Real.pi * v) := by
    ext v
    rw [show (v : ℂ) ^ k * Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (v : ℂ)) =
      (((v ^ k * Real.exp (-2 * Real.pi * v) : ℝ) : ℂ)) by
        conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
        congr 1; congr 1; push_cast; ring, Complex.ofReal_re]
  rw [← hcast_eq]
  change (∫ x in Set.Ioi (0 : ℝ), Complex.reCLM ((x : ℂ) ^ k * Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (x : ℂ)))) = _
  rw [hre_comm, hC]
  rw [show ((k.factorial : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ (k + 1)) =
    (((k.factorial : ℝ) / (2 * Real.pi) ^ (k + 1) : ℝ) : ℂ) by push_cast; rfl]
  rfl

set_option maxHeartbeats 800000 in
/-- **Uniform remainder bound for `wSix (β * r^2)` over odd `r`** (used for `M₄`). -/
theorem wSix_odd_sq_err_bound {β : ℝ} (hβ : 0 < β) :
    |(∑' r : ℕ, if Odd r then wSix (β * (r : ℝ) ^ 2) else 0) -
      (1 / (2 * Real.sqrt β)) * ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2)| ≤
      16 * min 1 (Real.sqrt β)⁻¹ := by
  -- First prove the unrestricted remainder `|∑_{r ≥ 1} wSix (γ r^2) - (√γ)⁻¹ ∫_0^∞ wSix(u^2) du| ≤ 8 min(1, (√γ)⁻¹)`.
  have hall : ∀ γ : ℝ, 0 < γ →
      |(∑' r : ℕ, wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2)) -
        (Real.sqrt γ)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2)| ≤
        8 * min 1 (Real.sqrt γ)⁻¹ := by
    intro γ hγ
    have hint_w : IntegrableOn (fun u : ℝ => wSix (u ^ 2)) (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) (Set.Ioi 0) :=
        ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
          simp [div_eq_mul_inv]))).integrableOn
      refine Integrable.mono' hdom (wSix_continuous.comp (continuous_pow 2)).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (wSix_nonneg _)]
      have hle : 1 + u ^ 2 ≤ 2 * (1 + (u ^ 2) ^ 2) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
      calc wSix (u ^ 2) ≤ 1 / (1 + (u ^ 2) ^ 2) := wSix_le_inv_one_add_sq (u ^ 2)
        _ = 2 / (2 * (1 + (u ^ 2) ^ 2)) := by field_simp
        _ ≤ 2 / (1 + u ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
    have hint_val_le : ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2) ≤ 4 := by
      have hdom : IntegrableOn (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) (Set.Ioi 0) :=
        ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
          simp [div_eq_mul_inv]))).integrableOn
      have hle : (∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2)) ≤ ∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2) := by
        refine MeasureTheory.setIntegral_mono_on hint_w hdom measurableSet_Ioi (fun u _ => ?_)
        have hle' : 1 + u ^ 2 ≤ 2 * (1 + (u ^ 2) ^ 2) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
        calc wSix (u ^ 2) ≤ 1 / (1 + (u ^ 2) ^ 2) := wSix_le_inv_one_add_sq (u ^ 2)
          _ = 2 / (2 * (1 + (u ^ 2) ^ 2)) := by field_simp
          _ ≤ 2 / (1 + u ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle'
      have hpi_int : (∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2)) ≤ 2 * Real.pi := by
        have h1 : (∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2)) ≤ ∫ u : ℝ, (2 : ℝ) / (1 + u ^ 2) :=
          MeasureTheory.setIntegral_le_integral
            ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
              simp [div_eq_mul_inv])))
            (Eventually.of_forall (fun u => by positivity))
        have h2 : (∫ u : ℝ, (2 : ℝ) / (1 + u ^ 2)) = 2 * Real.pi := by
          have : (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) = fun u => 2 * (1 + u ^ 2)⁻¹ := by
            ext u; simp [div_eq_mul_inv]
          rw [this, integral_const_mul, integral_univ_inv_one_add_sq]
        linarith
      -- Wait: `2 * π ≈ 6.28 > 4`! Actually `∫_{Ioi 0} 2/(1+u^2) = π < 4` because it's half of `ℝ`!
      have hsymm : (∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2)) = Real.pi := by
        have hfull : (∫ u : ℝ, (2 : ℝ) / (1 + u ^ 2)) = 2 * Real.pi := by
          have : (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) = fun u => 2 * (1 + u ^ 2)⁻¹ := by
            ext u; simp [div_eq_mul_inv]
          rw [this, integral_const_mul, integral_univ_inv_one_add_sq]
        have hsplit : (∫ u : ℝ, (2 : ℝ) / (1 + u ^ 2)) =
            (∫ u in Set.Iic (0 : ℝ), (2 : ℝ) / (1 + u ^ 2)) + ∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2) := by
          have hint_all : Integrable (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) :=
            (integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by simp [div_eq_mul_inv]))
          rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
        have hneg : (∫ u in Set.Iic (0 : ℝ), (2 : ℝ) / (1 + u ^ 2)) =
            ∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2) := by
          have hio : (∫ u in Set.Iic (0 : ℝ), (2 : ℝ) / (1 + u ^ 2)) =
              ∫ u in Set.Iio (0 : ℝ), (2 : ℝ) / (1 + u ^ 2) :=
            MeasureTheory.integral_Iic_eq_integral_Iio
          rw [hio]
          have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
            ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
            constructor
            · rintro ⟨x, hx, rfl⟩; linarith
            · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
          have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
            (fun x (_ : x ∈ Set.Ioi (0 : ℝ)) => (hasDerivAt_neg x).hasDerivWithinAt)
            (fun _ _ _ _ h => neg_injective h) (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2))
          rw [himg] at hsub
          rw [hsub]; simp
        linarith
      linarith [Real.pi_lt_four]
    have hsum_w : Summable (fun r : ℕ => wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => wSix_nonneg _) (fun r => ?_)
        ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective |>.mul_left (γ ^ 2)⁻¹)
      have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      have hr2 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hr
      have hr4 : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 4 := by nlinarith
      calc wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2)
          ≤ 1 / (1 + (γ * ((r + 1 : ℕ) : ℝ) ^ 2) ^ 2) := wSix_le_inv_one_add_sq _
        _ ≤ 1 / (γ ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 4) := by
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            nlinarith [sq_nonneg (γ * ((r + 1 : ℕ) : ℝ) ^ 2)]
        _ ≤ (γ ^ 2)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [show (γ ^ 2)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 / (γ ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2) by ring]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hr4 (sq_nonneg γ))
    by_cases hγ1 : 1 ≤ γ
    · -- Case `γ ≥ 1`: bound sum and integral separately!
      have hmin : min 1 (Real.sqrt γ)⁻¹ = (Real.sqrt γ)⁻¹ := by
        apply min_eq_right
        rw [inv_le_one₀ (Real.sqrt_pos.mpr hγ), Real.one_le_sqrt]; exact hγ1
      rw [hmin]
      have hsum_le : (∑' r : ℕ, wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2)) ≤ 2 * (Real.sqrt γ)⁻¹ := by
        have hbd : ∀ r : ℕ, wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2) ≤ (Real.sqrt γ)⁻¹ * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) := by
          intro r
          have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
          have hsq : Real.sqrt γ ≤ γ ^ 2 := by
            have h1 : Real.sqrt γ ≤ γ := by
              rw [Real.sqrt_le_left (by linarith)]; nlinarith
            nlinarith
          calc wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2)
              ≤ 1 / (1 + (γ * ((r + 1 : ℕ) : ℝ) ^ 2) ^ 2) := wSix_le_inv_one_add_sq _
            _ ≤ 1 / (γ ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 4) := by
                apply div_le_div_of_nonneg_left zero_le_one (by positivity)
                nlinarith
            _ ≤ 1 / (Real.sqrt γ * ((r + 1 : ℕ) : ℝ) ^ 2) := by
                apply div_le_div_of_nonneg_left zero_le_one (by positivity)
                have hr2 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hr
                have hr4 : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 4 := by nlinarith
                exact mul_le_mul hsq hr4 (sq_nonneg _) (sq_nonneg γ)
            _ = (Real.sqrt γ)⁻¹ * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) := by ring
        have hsum_rhs : Summable (fun r : ℕ => (Real.sqrt γ)⁻¹ * ((1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2)) :=
          ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
            (fun r => by simp [one_div]) |>.mul_left _
        calc ∑' r : ℕ, wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2)
            ≤ ∑' r : ℕ, (Real.sqrt γ)⁻¹ * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) := hsum_w.tsum_le_tsum hbd hsum_rhs
          _ = (Real.sqrt γ)⁻¹ * ∑' r : ℕ, 1 / ((r + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
          _ ≤ (Real.sqrt γ)⁻¹ * 2 := mul_le_mul_of_nonneg_left tsum_inv_succ_sq_le_two (by positivity)
          _ = 2 * (Real.sqrt γ)⁻¹ := mul_comm _ _
      have hint_nonneg : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u _ => wSix_nonneg _)
      have hsum_nonneg : 0 ≤ ∑' r : ℕ, wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2) :=
        tsum_nonneg (fun _ => wSix_nonneg _)
      calc |(∑' r : ℕ, wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2)) - (Real.sqrt γ)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2)|
          ≤ (∑' r : ℕ, wSix (γ * ((r + 1 : ℕ) : ℝ) ^ 2)) + (Real.sqrt γ)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2) := by
            rw [abs_le]; constructor <;> nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg γ)]
        _ ≤ 2 * (Real.sqrt γ)⁻¹ + (Real.sqrt γ)⁻¹ * 4 := by
            nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg γ)]
        _ ≤ 8 * (Real.sqrt γ)⁻¹ := by nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg γ)]
    · -- Case `0 < γ < 1`: use `sum_sub_integral_le_integral_abs_deriv`!
      push Not at hγ1
      have hmin : min 1 (Real.sqrt γ)⁻¹ = 1 := by
        apply min_eq_left
        rw [one_le_inv₀ (Real.sqrt_pos.mpr hγ), Real.sqrt_le_one]; exact hγ1.le
      rw [hmin, mul_one]
      let f : ℝ → ℝ := fun x => (γ * x ^ 2) ^ 6 * Real.exp (-2 * Real.pi * (γ * x ^ 2))
      let f' : ℝ → ℝ := fun x =>
        (2 * γ * x) * ((6 * (γ * x ^ 2) ^ 5 - 2 * Real.pi * (γ * x ^ 2) ^ 6) *
          Real.exp (-2 * Real.pi * (γ * x ^ 2)))
      have hf_eq : ∀ x : ℝ, 0 < x → f x = wSix (γ * x ^ 2) := fun x hx =>
        (wSix_pos_eq (by positivity)).symm
      have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => γ * t ^ 2) (2 * γ * x) x := by
          have := (hasDerivAt_pow 2 x).const_mul γ
          convert this using 1; ring
        have h2 : HasDerivAt (fun v : ℝ => v ^ 6 * Real.exp (-2 * Real.pi * v))
            ((6 * (γ * x ^ 2) ^ 5 - 2 * Real.pi * (γ * x ^ 2) ^ 6) * Real.exp (-2 * Real.pi * (γ * x ^ 2)))
            (γ * x ^ 2) := by
          have ha : HasDerivAt (fun v : ℝ => v ^ 6) (6 * (γ * x ^ 2) ^ 5) (γ * x ^ 2) := by
            simpa using hasDerivAt_pow 6 (γ * x ^ 2)
          have hb : HasDerivAt (fun v : ℝ => Real.exp (-2 * Real.pi * v))
              (Real.exp (-2 * Real.pi * (γ * x ^ 2)) * (-2 * Real.pi)) (γ * x ^ 2) := by
            have hlin : HasDerivAt (fun v : ℝ => -2 * Real.pi * v) (-2 * Real.pi) (γ * x ^ 2) := by
              simpa using (hasDerivAt_id (γ * x ^ 2)).const_mul (-2 * Real.pi)
            exact hlin.exp
          convert ha.mul hb using 1; ring
        have hcomp := HasDerivAt.comp x h2 h1
        have hfun : f = (fun v : ℝ => v ^ 6 * Real.exp (-2 * Real.pi * v)) ∘ fun t : ℝ => γ * t ^ 2 := rfl
        rw [hfun]
        convert hcomp using 1
        dsimp only [f']; ring
      have hf'_cont : ContinuousOn f' (Set.Ici 0) := by
        dsimp only [f']
        have hcont : Continuous f' := by
          dsimp only [f']
          exact (continuous_const.mul continuous_id).mul
            (((continuous_const.mul ((continuous_const.mul (continuous_pow 2)).pow 5)).sub
              (continuous_const.mul ((continuous_const.mul (continuous_pow 2)).pow 6))).mul
              (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul (continuous_pow 2)))))
        exact hcont.continuousOn
      have hf_int : IntegrableOn f (Set.Ioi 0) := by
        have h1 : IntegrableOn (fun x : ℝ => wSix (γ * x ^ 2)) (Set.Ioi 0) := by
          have hdom : IntegrableOn (fun x : ℝ => (1 : ℝ) / (1 + (γ * x ^ 2) ^ 2)) (Set.Ioi 0) := by
            have hdom2 : IntegrableOn (fun x : ℝ => (1 + 1 / γ) / (1 + x ^ 2)) (Set.Ioi 0) :=
              ((integrable_inv_one_add_sq.const_mul (1 + 1 / γ)).congr (Eventually.of_forall (fun t => by
                simp [div_eq_mul_inv]))).integrableOn
            have hc : Continuous (fun x : ℝ => (1 : ℝ) / (1 + (γ * x ^ 2) ^ 2)) :=
              continuous_const.div (continuous_const.add ((continuous_const.mul (continuous_pow 2)).pow 2))
                (fun x => by change (1 : ℝ) + (γ * x ^ 2) ^ 2 ≠ 0; positivity)
            refine Integrable.mono' hdom2 hc.aestronglyMeasurable ?_
            filter_upwards with x
            rw [Real.norm_of_nonneg (by positivity)]
            by_cases hx1 : x ^ 2 ≤ 1 / γ
            · have hden : 1 + x ^ 2 ≤ 1 + 1 / γ := by linarith
              calc (1 : ℝ) / (1 + (γ * x ^ 2) ^ 2) ≤ 1 := by
                    rw [div_le_one (by positivity)]; linarith [sq_nonneg (γ * x ^ 2)]
                _ ≤ (1 + 1 / γ) / (1 + x ^ 2) := by
                    rw [le_div_iff₀ (by positivity)]; linarith
            · push Not at hx1
              have hgx : 1 < γ * x ^ 2 := by
                have := mul_lt_mul_of_pos_left hx1 hγ
                rwa [mul_one_div_cancel hγ.ne'] at this
              have hle : 1 + x ^ 2 ≤ (1 + 1 / γ) * (1 + (γ * x ^ 2) ^ 2) := by
                have h1' : x ^ 2 ≤ (1 / γ) * (γ * x ^ 2) ^ 2 := by
                  have hge1 : γ * x ^ 2 ≤ (γ * x ^ 2) ^ 2 := by nlinarith
                  calc x ^ 2 = (1 / γ) * (γ * x ^ 2) := by field_simp [hγ.ne']
                    _ ≤ (1 / γ) * (γ * x ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hge1 (by positivity)
                nlinarith [sq_nonneg (γ * x ^ 2), div_pos one_pos hγ]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
          exact Integrable.mono' hdom (wSix_continuous.comp (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable
            (Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (wSix_nonneg _)]; exact wSix_le_inv_one_add_sq _))
        exact h1.congr_fun (fun x hx => (hf_eq x (Set.mem_Ioi.mp hx)).symm) measurableSet_Ioi
      -- Compute `∫_{Ioi 0} |f' x| dx = ∫_{Ioi 0} |wSix' v| dv ≤ 1` via change of variables `v = γ x^2`!
      have hint_vk : ∀ k : ℕ, IntegrableOn (fun v : ℝ => v ^ k * Real.exp (-2 * Real.pi * v)) (Set.Ioi 0) := by
        intro k
        set Ck : ℝ := (k.factorial : ℝ) / (2 * Real.pi) ^ k + ((k + 2).factorial : ℝ) / (2 * Real.pi) ^ (k + 2)
        have hinv : IntegrableOn (fun v : ℝ => Ck / (1 + v ^ 2)) (Set.Ioi 0) :=
          ((integrable_inv_one_add_sq.const_mul Ck).congr (Eventually.of_forall (fun v => by
            simp [div_eq_mul_inv]))).integrableOn
        have hcont : Continuous (fun v : ℝ => v ^ k * Real.exp (-2 * Real.pi * v)) :=
          (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        refine Integrable.mono' hinv hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv_pos : 0 < v := Set.mem_Ioi.mp hv
        rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
        have hmul : v ^ k * Real.exp (-2 * Real.pi * v) * (1 + v ^ 2) =
            v ^ k * Real.exp (-2 * Real.pi * v) + v ^ (k + 2) * Real.exp (-2 * Real.pi * v) := by ring
        rw [hmul]
        exact add_le_add (pow_mul_exp_neg_two_pi_le hv_pos k) (pow_mul_exp_neg_two_pi_le hv_pos (k + 2))
      have hdom_sum : IntegrableOn (fun v : ℝ => 6 * (v ^ 5 * Real.exp (-2 * Real.pi * v)) +
          (2 * Real.pi) * (v ^ 6 * Real.exp (-2 * Real.pi * v))) (Set.Ioi 0) :=
        ((hint_vk 5).const_mul 6).add ((hint_vk 6).const_mul (2 * Real.pi))
      have hg_int : IntegrableOn (fun v : ℝ => |(6 * v ^ 5 - 2 * Real.pi * v ^ 6) * Real.exp (-2 * Real.pi * v)|) (Set.Ioi 0) := by
        have hcont : Continuous (fun v : ℝ => |(6 * v ^ 5 - 2 * Real.pi * v ^ 6) * Real.exp (-2 * Real.pi * v)|) :=
          (((continuous_const.mul (continuous_pow 5)).sub (continuous_const.mul (continuous_pow 6))).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).abs
        refine Integrable.mono' hdom_sum hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv_pos : 0 < v := Set.mem_Ioi.mp hv
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_pos (Real.exp_pos _)]
        have htri : |6 * v ^ 5 - 2 * Real.pi * v ^ 6| ≤ 6 * v ^ 5 + 2 * Real.pi * v ^ 6 := by
          calc |6 * v ^ 5 - 2 * Real.pi * v ^ 6| ≤ |6 * v ^ 5| + |2 * Real.pi * v ^ 6| := abs_sub _ _
            _ = 6 * v ^ 5 + 2 * Real.pi * v ^ 6 := by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        calc |6 * v ^ 5 - 2 * Real.pi * v ^ 6| * Real.exp (-2 * Real.pi * v)
            ≤ (6 * v ^ 5 + 2 * Real.pi * v ^ 6) * Real.exp (-2 * Real.pi * v) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = _ := by ring
      have hcov_f' : ∀ (G : ℝ → ℝ),
          (∫ v in Set.Ioi (0 : ℝ), G v) = ∫ x in Set.Ioi (0 : ℝ), (2 * γ * x) * G (γ * x ^ 2) := by
        intro G
        have himg : (fun x : ℝ => γ * x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
          ext v; simp only [Set.mem_image, Set.mem_Ioi]
          constructor
          · rintro ⟨x, hx, rfl⟩; positivity
          · intro hv
            refine ⟨Real.sqrt (v / γ), Real.sqrt_pos.mpr (div_pos hv hγ), ?_⟩
            rw [Real.sq_sqrt (div_nonneg hv.le hγ.le), mul_div_cancel₀ v hγ.ne']
        have hinj : Set.InjOn (fun x : ℝ => γ * x ^ 2) (Set.Ioi (0 : ℝ)) := by
          intro x₁ hx₁ x₂ hx₂ h
          have h1 : x₁ ^ 2 = x₂ ^ 2 := mul_left_cancel₀ hγ.ne' h
          have h2 := congr_arg Real.sqrt h1
          simpa [Real.sqrt_sq (Set.mem_Ioi.mp hx₁).le, Real.sqrt_sq (Set.mem_Ioi.mp hx₂).le] using h2
        have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => γ * t ^ 2) (2 * γ * x) (Set.Ioi 0) x := by
          intro x _; convert ((hasDerivAt_pow 2 x).const_mul γ).hasDerivWithinAt using 1; ring
        have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj G
        rw [himg] at hsub
        rw [hsub]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        rw [abs_of_pos (mul_pos (mul_pos two_pos hγ) (Set.mem_Ioi.mp hx)), smul_eq_mul]
      have hf'_int : IntegrableOn (fun x => |f' x|) (Set.Ioi 0) := by
        have hsub_int : IntegrableOn (fun x : ℝ => (2 * γ * x) *
            |(6 * (γ * x ^ 2) ^ 5 - 2 * Real.pi * (γ * x ^ 2) ^ 6) * Real.exp (-2 * Real.pi * (γ * x ^ 2))|) (Set.Ioi 0) := by
          have himg : (fun x : ℝ => γ * x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
            ext v; simp only [Set.mem_image, Set.mem_Ioi]
            constructor
            · rintro ⟨x, hx, rfl⟩; positivity
            · intro hv; exact ⟨Real.sqrt (v / γ), Real.sqrt_pos.mpr (div_pos hv hγ), by
                rw [Real.sq_sqrt (div_nonneg hv.le hγ.le), mul_div_cancel₀ v hγ.ne']⟩
          have hinj : Set.InjOn (fun x : ℝ => γ * x ^ 2) (Set.Ioi (0 : ℝ)) := by
            intro x₁ hx₁ x₂ hx₂ h
            have h1 := congr_arg Real.sqrt (mul_left_cancel₀ hγ.ne' h)
            simpa [Real.sqrt_sq (Set.mem_Ioi.mp hx₁).le, Real.sqrt_sq (Set.mem_Ioi.mp hx₂).le] using h1
          have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => γ * t ^ 2) (2 * γ * x) (Set.Ioi 0) x := by
            intro x _; convert ((hasDerivAt_pow 2 x).const_mul γ).hasDerivWithinAt using 1; ring
          have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
            measurableSet_Ioi hd hinj (g := fun v : ℝ => |(6 * v ^ 5 - 2 * Real.pi * v ^ 6) * Real.exp (-2 * Real.pi * v)|)
          rw [himg] at hiff
          exact (hiff.mp hg_int).congr_fun (fun x hx => by
            dsimp only
            rw [abs_of_pos (mul_pos (mul_pos two_pos hγ) (Set.mem_Ioi.mp hx)), smul_eq_mul]) measurableSet_Ioi
        refine hsub_int.congr_fun (fun x hx => ?_) measurableSet_Ioi
        dsimp only [f']
        conv_rhs => rw [abs_mul, abs_of_pos (mul_pos (mul_pos two_pos hγ) (Set.mem_Ioi.mp hx))]
      have hderiv_int_le : (∫ x in Set.Ioi (0 : ℝ), |f' x|) ≤ 8 := by
        have heq1 : (∫ x in Set.Ioi (0 : ℝ), |f' x|) =
            ∫ v in Set.Ioi (0 : ℝ), |(6 * v ^ 5 - 2 * Real.pi * v ^ 6) * Real.exp (-2 * Real.pi * v)| := by
          conv_rhs => rw [hcov_f']
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
          dsimp only [f']
          rw [abs_mul, abs_of_pos (mul_pos (mul_pos two_pos hγ) (Set.mem_Ioi.mp hx))]
        rw [heq1]
        have hstep1 : (∫ v in Set.Ioi (0 : ℝ), |(6 * v ^ 5 - 2 * Real.pi * v ^ 6) * Real.exp (-2 * Real.pi * v)|) ≤
            ∫ v in Set.Ioi (0 : ℝ), (6 * (v ^ 5 * Real.exp (-2 * Real.pi * v)) +
              (2 * Real.pi) * (v ^ 6 * Real.exp (-2 * Real.pi * v))) := by
          refine MeasureTheory.setIntegral_mono_on hg_int hdom_sum measurableSet_Ioi (fun v hv => ?_)
          have hv_pos : 0 < v := Set.mem_Ioi.mp hv
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have htri : |6 * v ^ 5 - 2 * Real.pi * v ^ 6| ≤ 6 * v ^ 5 + 2 * Real.pi * v ^ 6 := by
            calc |6 * v ^ 5 - 2 * Real.pi * v ^ 6| ≤ |6 * v ^ 5| + |2 * Real.pi * v ^ 6| := abs_sub _ _
              _ = 6 * v ^ 5 + 2 * Real.pi * v ^ 6 := by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
          calc |6 * v ^ 5 - 2 * Real.pi * v ^ 6| * Real.exp (-2 * Real.pi * v)
              ≤ (6 * v ^ 5 + 2 * Real.pi * v ^ 6) * Real.exp (-2 * Real.pi * v) :=
                mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
            _ = _ := by ring
        rw [integral_add ((hint_vk 5).const_mul 6) ((hint_vk 6).const_mul (2 * Real.pi)),
          integral_const_mul, integral_const_mul,
          integral_Ioi_pow_mul_exp_neg_two_pi 5, integral_Ioi_pow_mul_exp_neg_two_pi 6] at hstep1
        have hpi6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hval_le : 6 * ((Nat.factorial 5 : ℝ) / (2 * Real.pi) ^ 6) +
            2 * Real.pi * ((Nat.factorial 6 : ℝ) / (2 * Real.pi) ^ 7) ≤ 8 := by
          have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
          have hf6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
          rw [hf5, hf6]
          have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hsimp : 6 * (120 / (2 * Real.pi) ^ 6) + 2 * Real.pi * (720 / (2 * Real.pi) ^ 7) =
              1440 / (2 * Real.pi) ^ 6 := by field_simp [h2pi_ne]; ring
          rw [hsimp]
          have h66 : (6 : ℝ) ^ 6 ≤ (2 * Real.pi) ^ 6 := pow_le_pow_left₀ (by norm_num) hpi6 6
          calc 1440 / (2 * Real.pi) ^ 6 ≤ 1440 / 6 ^ 6 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h66
            _ ≤ 8 := by norm_num
        exact hstep1.trans hval_le
      have hmain := sum_sub_integral_le_integral_abs_deriv hf_deriv hf'_cont hf_int hf'_int
        (hsum_w.congr (fun r => (hf_eq ((r + 1 : ℕ) : ℝ) (by positivity)).symm))
      have htsum_eq : (∑' n : ℕ, f ((n + 1 : ℕ) : ℝ)) = ∑' n : ℕ, wSix (γ * ((n + 1 : ℕ) : ℝ) ^ 2) :=
        tsum_congr (fun n => hf_eq ((n + 1 : ℕ) : ℝ) (by positivity))
      have hint_eq : (∫ x in Set.Ioi (0 : ℝ), f x) = (Real.sqrt γ)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2) := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => hf_eq x (Set.mem_Ioi.mp hx)),
          integral_Ioi_comp_mul_sq wSix hγ, smul_eq_mul]
      rw [htsum_eq, hint_eq] at hmain
      exact hmain.trans hderiv_int_le
  -- Now deduce the odd-`r` bound by subtracting `γ = 4 * β` from `γ = β`!
  have hsum_all_b : Summable (fun r : ℕ => wSix (β * (r : ℝ) ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => wSix_nonneg _) (fun r => ?_)
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective |>.mul_left (β ^ 2)⁻¹)
    have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have hr2 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hr
    have hr4 : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 4 := by nlinarith
    calc wSix (β * ((r + 1 : ℕ) : ℝ) ^ 2)
        ≤ 1 / (1 + (β * ((r + 1 : ℕ) : ℝ) ^ 2) ^ 2) := wSix_le_inv_one_add_sq _
      _ ≤ 1 / (β ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 4) := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity); nlinarith
      _ ≤ (β ^ 2)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [show (β ^ 2)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 / (β ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2) by ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hr4 (sq_nonneg β))
  have hodd_split : (∑' r : ℕ, if Odd r then wSix (β * (r : ℝ) ^ 2) else 0) =
      (∑' r : ℕ, wSix (β * ((r + 1 : ℕ) : ℝ) ^ 2)) - ∑' r : ℕ, wSix ((4 * β) * ((r + 1 : ℕ) : ℝ) ^ 2) := by
    rw [tsum_odd_eq_sub_even _ hsum_all_b, hsum_all_b.tsum_eq_zero_add]
    have hsum_2 : Summable (fun m : ℕ => wSix (β * ((2 * m : ℕ) : ℝ) ^ 2)) :=
      hsum_all_b.comp_injective (fun a b h => by omega)
    rw [hsum_2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      wSix_of_nonpos le_rfl, zero_add]
    refine congrArg ((∑' r : ℕ, wSix (β * ((r + 1 : ℕ) : ℝ) ^ 2)) - ·) ?_
    refine tsum_congr (fun r => by congr 1; push_cast; ring)
  have hsqrt4 : (Real.sqrt (4 * β))⁻¹ = (Real.sqrt β)⁻¹ / 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num]
    ring
  have hdiff_id : (∑' r : ℕ, if Odd r then wSix (β * (r : ℝ) ^ 2) else 0) -
      (1 / (2 * Real.sqrt β)) * ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2) =
      ((∑' r : ℕ, wSix (β * ((r + 1 : ℕ) : ℝ) ^ 2)) - (Real.sqrt β)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2)) -
      ((∑' r : ℕ, wSix ((4 * β) * ((r + 1 : ℕ) : ℝ) ^ 2)) -
        (Real.sqrt (4 * β))⁻¹ * ∫ u in Set.Ioi (0 : ℝ), wSix (u ^ 2)) := by
    rw [hodd_split, hsqrt4]; ring
  rw [hdiff_id]
  have hb1 := hall β hβ
  have hb2 := hall (4 * β) (by positivity)
  have hmin_le : min 1 (Real.sqrt (4 * β))⁻¹ ≤ min 1 (Real.sqrt β)⁻¹ :=
    min_le_min le_rfl (inv_anti₀ (Real.sqrt_pos.mpr hβ) (Real.sqrt_le_sqrt (by linarith)))
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ 8 * min 1 (Real.sqrt β)⁻¹ + 8 * min 1 (Real.sqrt (4 * β))⁻¹ := add_le_add hb1 hb2
    _ ≤ 16 * min 1 (Real.sqrt β)⁻¹ := by linarith


end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
