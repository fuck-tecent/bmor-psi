import Mathlib

/-!
Refutation of Smale's mean value conjecture (constant 1 bound).

Independent formalization of the cubic lemniscate counterexample mechanism
from Tom Adamczewski and Matthew J. Colbrook,
From boundary geometry to counterexamples in Smale's mean value problem
(arXiv:2610.36158), streamlined with elementary explicit power-series
approximations and direct algebraic critical-point confinement.
-/

namespace SmaleMeanValueRefute

open Complex Polynomial Filter Topology Metric Finset

/-! ### Part 1: Complex logarithm helpers -/

private lemma re_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 + z).re := by
  have h1 : |z.re| ≤ ‖z‖ := abs_re_le_norm z
  have h2 : -|z.re| ≤ z.re := neg_abs_le z.re
  simp only [add_re, one_re]
  linarith

private lemma abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |z.arg| < Real.pi / 2 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_re] at hz
    exact lt_irrefl 0 hz
  have hcos : 0 < Real.cos z.arg := by
    rw [cos_arg hz0]
    exact div_pos hz (norm_pos_iff.mpr hz0)
  have hlt : -Real.pi < z.arg := neg_pi_lt_arg z
  have hle : z.arg ≤ Real.pi := arg_le_pi z
  rw [abs_lt]
  constructor
  · by_contra h
    push Not at h
    have h1 : Real.cos (-z.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at h1
    linarith
  · by_contra h
    push Not at h
    have h1 : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    linarith

private lemma log_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    log (x * y) = log x + log y := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, zero_re] at hx; exact lt_irrefl 0 hx
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_re] at hy; exact lt_irrefl 0 hy
  rw [log_mul_eq_add_log_iff hx0 hy0]
  have hxa := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos hx)
  have hya := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos hy)
  exact ⟨by linarith, by linarith⟩

/-! ### Part 2: Cubic lemniscate data and explicit conformal coordinates -/

private noncomputable def sqrtC : ℝ := Real.sqrt 1297

private lemma sqrtC_pos : 0 < sqrtC := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrtC_ne_zero : (sqrtC : ℂ) ≠ 0 := by
  exact_mod_cast sqrtC_pos.ne'

private lemma sqrtC_sq : sqrtC ^ 2 = 1297 := Real.sq_sqrt (by norm_num)

private lemma sqrtC_sq_complex : (sqrtC : ℂ) ^ 2 = 1297 := by
  exact_mod_cast sqrtC_sq

private noncomputable def rhoV : ℝ := 36 / sqrtC

private lemma rhoV_pos : 0 < rhoV := div_pos (by norm_num) sqrtC_pos

private lemma rhoV_lt_one : rhoV < 1 := by
  rw [rhoV, div_lt_one sqrtC_pos]
  have h : (36 : ℝ) ^ 2 < sqrtC ^ 2 := by rw [sqrtC_sq]; norm_num
  nlinarith [sqrtC_pos]

private noncomputable def aPt : ℂ := (13 : ℂ) / 12 + 3 * I

private noncomputable def qPoly : ℂ[X] :=
  C ((sqrtC : ℂ)⁻¹) * (X ^ 3 + C (36 * I))

private noncomputable def qVal (z : ℂ) : ℂ := qPoly.eval z

private lemma qVal_eq (z : ℂ) : qVal z = (z ^ 3 + 36 * I) / (sqrtC : ℂ) := by
  simp [qVal, qPoly, div_eq_inv_mul]

private lemma qDeriv_eval (z : ℂ) :
    qPoly.derivative.eval z = 3 * z ^ 2 / (sqrtC : ℂ) := by
  simp only [qPoly, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_add, derivative_pow, derivative_X, mul_one, add_zero, eval_mul, eval_C, eval_pow,
    eval_X]
  ring

private lemma qPoly_natDegree : qPoly.natDegree = 3 := by
  have h1 : (X ^ 3 + C (36 * I) : ℂ[X]).natDegree = 3 := by
    compute_degree!
  have h2 : (X ^ 3 + C (36 * I) : ℂ[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at h1; omega
  have h3 : (C ((sqrtC : ℂ)⁻¹) : ℂ[X]) ≠ 0 :=
    C_ne_zero.mpr (inv_ne_zero sqrtC_ne_zero)
  rw [qPoly, natDegree_mul h3 h2, natDegree_C, zero_add, h1]

private lemma norm_qVal_aPt_lt_one : ‖qVal aPt‖ < 1 := by
  rw [qVal_eq, norm_div, norm_real, Real.norm_of_nonneg sqrtC_pos.le,
    div_lt_one sqrtC_pos]
  have hsq : ‖aPt ^ 3 + 36 * I‖ ^ 2 < sqrtC ^ 2 := by
    rw [sqrtC_sq, Complex.sq_norm]
    norm_num [aPt, normSq_apply, pow_three]
  nlinarith [norm_nonneg (aPt ^ 3 + 36 * I), sqrtC_pos]

private lemma norm_qVal_zero : ‖qVal 0‖ = rhoV := by
  rw [qVal_eq]
  simp [rhoV, norm_real, Real.norm_of_nonneg sqrtC_pos.le]

private noncomputable def vPoly : ℂ[X] :=
  C (36 * I / 1297) * X ^ 3 - C (1296 / 1297)

private noncomputable def vVal (z : ℂ) : ℂ := vPoly.eval z

private lemma vVal_eq (z : ℂ) : vVal z = (36 * I * z ^ 3 - 1296) / 1297 := by
  simp [vVal, vPoly]
  ring

private lemma one_add_vVal (z : ℂ) : 1 + vVal z = (1 + 36 * I * z ^ 3) / 1297 := by
  rw [vVal_eq]
  ring

private lemma vVal_eq_mul_qVal (z : ℂ) :
    vVal z = (36 * I / (sqrtC : ℂ)) * qVal z := by
  rw [vVal_eq, qVal_eq]
  field_simp [sqrtC_ne_zero]
  rw [sqrtC_sq_complex]
  ring_nf
  rw [I_sq]
  ring

private lemma norm_vVal (z : ℂ) : ‖vVal z‖ = rhoV * ‖qVal z‖ := by
  rw [vVal_eq_mul_qVal, norm_mul, norm_div, norm_mul]
  simp [rhoV, norm_real, Real.norm_of_nonneg sqrtC_pos.le]

private lemma one_add_vVal_re_pos {z : ℂ} (hz : ‖qVal z‖ ≤ 1) : 0 < (1 + vVal z).re := by
  apply re_pos_of_norm_lt_one
  rw [norm_vVal]
  calc
    rhoV * ‖qVal z‖ ≤ rhoV * 1 := mul_le_mul_of_nonneg_left hz rhoV_pos.le
    _ < 1 := by linarith [rhoV_lt_one]

private noncomputable def alphaU : ℂ := -(36 * I) / (1 + 36 * I)

private lemma one_add_36I_ne_zero : (1 + 36 * I : ℂ) ≠ 0 := by
  intro h
  have := congr_arg Complex.re h
  norm_num at this

private lemma norm_one_add_36I : ‖(1 + 36 * I : ℂ)‖ = sqrtC := by
  have h1 : ‖(1 + 36 * I : ℂ)‖ ^ 2 = sqrtC ^ 2 := by
    rw [sqrtC_sq, Complex.sq_norm]
    norm_num [normSq_apply]
  nlinarith [norm_nonneg (1 + 36 * I : ℂ), sqrtC_pos]

private lemma norm_alphaU : ‖alphaU‖ = rhoV := by
  rw [alphaU, norm_div, norm_neg, norm_mul, norm_one_add_36I]
  simp [rhoV]

private lemma one_add_alphaU : 1 + alphaU = (1 + 36 * I)⁻¹ := by
  rw [alphaU]
  field_simp [one_add_36I_ne_zero]
  ring

private lemma one_add_alphaU_re_pos : 0 < (1 + alphaU).re := by
  apply re_pos_of_norm_lt_one
  rw [norm_alphaU]
  exact rhoV_lt_one

private lemma one_add_vVal_one : 1 + vVal 1 = (1 + 36 * I) / 1297 := by
  rw [one_add_vVal]; ring

private lemma one_add_vVal_one_re_pos : 0 < (1 + vVal 1).re := by
  rw [one_add_vVal_one]
  norm_num

private lemma base_log_sum :
    log (1 + vVal 1) + log (1 + alphaU) = log ((1297 : ℂ)⁻¹) := by
  rw [← log_mul_of_re_pos one_add_vVal_one_re_pos one_add_alphaU_re_pos]
  congr 1
  rw [one_add_vVal_one, one_add_alphaU]
  field_simp [one_add_36I_ne_zero]

private noncomputable def betaC : ℂ :=
  exp ((1 / 3 : ℂ) * log (1 + vVal 1))

private noncomputable def gammaC : ℂ :=
  exp ((1 / 3 : ℂ) * log (1 + alphaU))

private lemma gammaC_ne_zero : gammaC ≠ 0 := exp_ne_zero _

private noncomputable def Wfn (z : ℂ) : ℂ :=
  betaC * z * exp (-(1 / 3 : ℂ) * log (1 + vVal z))

private noncomputable def Wderiv (z : ℂ) : ℂ :=
  (betaC / 1297) * exp (-(4 / 3 : ℂ) * log (1 + vVal z))

private noncomputable def Phifn (w : ℂ) : ℂ :=
  gammaC * w * exp (-(1 / 3 : ℂ) * log (1 + alphaU * w ^ 3))

private noncomputable def Phideriv (w : ℂ) : ℂ :=
  gammaC * exp (-(4 / 3 : ℂ) * log (1 + alphaU * w ^ 3))

private lemma Phideriv_ne_zero (w : ℂ) : Phideriv w ≠ 0 :=
  mul_ne_zero gammaC_ne_zero (exp_ne_zero _)

private lemma Wfn_pow_three {z : ℂ} (hz : ‖qVal z‖ ≤ 1) :
    Wfn z ^ 3 = (1 + 36 * I) * z ^ 3 / (1 + 36 * I * z ^ 3) := by
  have hv1 : 1 + vVal 1 ≠ 0 := by
    intro h; have := one_add_vVal_one_re_pos; rw [h, zero_re] at this; exact lt_irrefl 0 this
  have hvz : 1 + vVal z ≠ 0 := by
    intro h; have := one_add_vVal_re_pos hz; rw [h, zero_re] at this; exact lt_irrefl 0 this
  have hden : (1 + 36 * I * z ^ 3 : ℂ) ≠ 0 := by
    intro h
    apply hvz
    rw [one_add_vVal, h, zero_div]
  have h1 : betaC ^ 3 = 1 + vVal 1 := by
    rw [betaC, ← exp_nat_mul]
    have hmul : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * log (1 + vVal 1)) = log (1 + vVal 1) := by
      push_cast; ring
    rw [hmul, exp_log hv1]
  have h2 : exp (-(1 / 3 : ℂ) * log (1 + vVal z)) ^ 3 = (1 + vVal z)⁻¹ := by
    rw [← exp_nat_mul]
    have hmul : ((3 : ℕ) : ℂ) * (-(1 / 3 : ℂ) * log (1 + vVal z)) = -log (1 + vVal z) := by
      push_cast; ring
    rw [hmul, exp_neg, exp_log hvz]
  calc
    Wfn z ^ 3 = betaC ^ 3 * z ^ 3 * exp (-(1 / 3 : ℂ) * log (1 + vVal z)) ^ 3 := by
      rw [Wfn]; ring
    _ = (1 + vVal 1) * z ^ 3 * (1 + vVal z)⁻¹ := by rw [h1, h2]
    _ = (1 + 36 * I) * z ^ 3 / (1 + 36 * I * z ^ 3) := by
      rw [one_add_vVal_one, one_add_vVal]
      field_simp [hden]

private lemma normSq_cubic_identity (u : ℂ) :
    1297 * normSq u - normSq (1 + 36 * I * u) =
      normSq (u + 36 * I) - 1297 := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im,
    one_re, one_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

private lemma norm_Wfn_pow_six_sub_one {z : ℂ} (hz : ‖qVal z‖ ≤ 1) :
    ‖Wfn z‖ ^ 6 - 1 =
      1297 * (‖qVal z‖ ^ 2 - 1) / ‖1 + 36 * I * z ^ 3‖ ^ 2 := by
  have hvz : 1 + vVal z ≠ 0 := by
    intro h; have := one_add_vVal_re_pos hz; rw [h, zero_re] at this; exact lt_irrefl 0 this
  have hden : (1 + 36 * I * z ^ 3 : ℂ) ≠ 0 := by
    intro h; apply hvz; rw [one_add_vVal, h, zero_div]
  have hden_pos : (0 : ℝ) < ‖1 + 36 * I * z ^ 3‖ ^ 2 := by positivity
  have hw6 : ‖Wfn z‖ ^ 6 = 1297 * normSq (z ^ 3) / normSq (1 + 36 * I * z ^ 3) := by
    have hpow : ‖Wfn z‖ ^ 6 = ‖Wfn z ^ 3‖ ^ 2 := by rw [norm_pow]; ring
    rw [hpow, Wfn_pow_three hz, norm_div, norm_mul, div_pow, mul_pow,
      norm_one_add_36I, sqrtC_sq, Complex.sq_norm, Complex.sq_norm]
  have hq2 : 1297 * ‖qVal z‖ ^ 2 = normSq (z ^ 3 + 36 * I) := by
    rw [qVal_eq, norm_div, norm_real, Real.norm_of_nonneg sqrtC_pos.le,
      div_pow, sqrtC_sq, Complex.sq_norm]
    field_simp
  have hdn : normSq (1 + 36 * I * z ^ 3) ≠ 0 := by
    rw [← Complex.sq_norm]; exact hden_pos.ne'
  calc
    ‖Wfn z‖ ^ 6 - 1
      = (1297 * normSq (z ^ 3) - normSq (1 + 36 * I * z ^ 3)) /
          normSq (1 + 36 * I * z ^ 3) := by
        rw [hw6, div_sub_one hdn]
    _ = (normSq (z ^ 3 + 36 * I) - 1297) /
          normSq (1 + 36 * I * z ^ 3) := by
        rw [normSq_cubic_identity (z ^ 3)]
    _ = 1297 * (‖qVal z‖ ^ 2 - 1) / ‖1 + 36 * I * z ^ 3‖ ^ 2 := by
        rw [← hq2, ← Complex.sq_norm]; ring

private lemma norm_Wfn_le_one {z : ℂ} (hz : ‖qVal z‖ ≤ 1) : ‖Wfn z‖ ≤ 1 := by
  have h6 := norm_Wfn_pow_six_sub_one hz
  have hle : ‖Wfn z‖ ^ 6 ≤ 1 := by
    have hnum : 1297 * (‖qVal z‖ ^ 2 - 1) ≤ 0 := by nlinarith [norm_nonneg (qVal z)]
    have hdiv : 1297 * (‖qVal z‖ ^ 2 - 1) / ‖1 + 36 * I * z ^ 3‖ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
    linarith
  by_contra h
  push Not at h
  have : 1 < ‖Wfn z‖ ^ 6 := one_lt_pow₀ h (by norm_num)
  linarith

private lemma norm_Wfn_lt_one {z : ℂ} (hz : ‖qVal z‖ < 1) : ‖Wfn z‖ < 1 := by
  have h6 := norm_Wfn_pow_six_sub_one hz.le
  have hvz : 1 + vVal z ≠ 0 := by
    intro h; have := one_add_vVal_re_pos hz.le; rw [h, zero_re] at this; exact lt_irrefl 0 this
  have hden : (1 + 36 * I * z ^ 3 : ℂ) ≠ 0 := by
    intro h; apply hvz; rw [one_add_vVal, h, zero_div]
  have hlt : ‖Wfn z‖ ^ 6 < 1 := by
    have hnum : 1297 * (‖qVal z‖ ^ 2 - 1) < 0 := by nlinarith [norm_nonneg (qVal z)]
    have hdiv : 1297 * (‖qVal z‖ ^ 2 - 1) / ‖1 + 36 * I * z ^ 3‖ ^ 2 < 0 :=
      div_neg_of_neg_of_pos hnum (by positivity)
    linarith
  by_contra h
  push Not at h
  have : 1 ≤ ‖Wfn z‖ ^ 6 := one_le_pow₀ h
  linarith

private lemma norm_Wfn_eq_one {z : ℂ} (hz : ‖qVal z‖ = 1) : ‖Wfn z‖ = 1 := by
  have h6 := norm_Wfn_pow_six_sub_one hz.le
  rw [hz] at h6
  have heq : ‖Wfn z‖ ^ 6 = 1 := by norm_num at h6; linarith
  have hnn : 0 ≤ ‖Wfn z‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖Wfn z‖ ^ 6 < 1 := by
      have : ‖Wfn z‖ ^ 6 < 1 ^ 6 := pow_lt_pow_left₀ hlt hnn (by norm_num)
      simpa using this
    linarith
  · have : 1 < ‖Wfn z‖ ^ 6 := one_lt_pow₀ hgt (by norm_num)
    linarith

private lemma one_add_u_re_pos {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 < (1 + alphaU * w ^ 3).re := by
  apply re_pos_of_norm_lt_one
  rw [norm_mul, norm_alphaU, norm_pow]
  have hw3 : ‖w‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
  calc
    rhoV * ‖w‖ ^ 3 ≤ rhoV * 1 := mul_le_mul_of_nonneg_left hw3 rhoV_pos.le
    _ < 1 := by linarith [rhoV_lt_one]

private lemma log_sum_u_v {z : ℂ} (hz : ‖qVal z‖ ≤ 1) :
    log (1 + alphaU * Wfn z ^ 3) + log (1 + vVal z) =
      log ((1297 : ℂ)⁻¹) := by
  have hu : 0 < (1 + alphaU * Wfn z ^ 3).re := one_add_u_re_pos (norm_Wfn_le_one hz)
  have hv : 0 < (1 + vVal z).re := one_add_vVal_re_pos hz
  rw [← log_mul_of_re_pos hu hv]
  congr 1
  have hvz : 1 + vVal z ≠ 0 := by
    intro h; rw [h, zero_re] at hv; exact lt_irrefl 0 hv
  have hden : (1 + 36 * I * z ^ 3 : ℂ) ≠ 0 := by
    intro h; apply hvz; rw [one_add_vVal, h, zero_div]
  rw [Wfn_pow_three hz, alphaU, one_add_vVal]
  field_simp [one_add_36I_ne_zero, hden]
  ring

private lemma Phifn_Wfn {z : ℂ} (hz : ‖qVal z‖ ≤ 1) : Phifn (Wfn z) = z := by
  rw [Phifn, Wfn, gammaC, betaC]
  have hlog :
      (1 / 3 : ℂ) * log (1 + alphaU) + (1 / 3 : ℂ) * log (1 + vVal 1) +
        -(1 / 3 : ℂ) * log (1 + vVal z) +
        -(1 / 3 : ℂ) * log (1 + alphaU * Wfn z ^ 3) = 0 := by
    have h1 := base_log_sum
    have h2 := log_sum_u_v hz
    linear_combination (1 / 3 : ℂ) * h1 - (1 / 3 : ℂ) * h2
  calc
    exp ((1 / 3 : ℂ) * log (1 + alphaU)) *
        (exp ((1 / 3 : ℂ) * log (1 + vVal 1)) * z *
          exp (-(1 / 3 : ℂ) * log (1 + vVal z))) *
        exp (-(1 / 3 : ℂ) * log (1 + alphaU * Wfn z ^ 3))
      = z * (exp ((1 / 3 : ℂ) * log (1 + alphaU)) *
          exp ((1 / 3 : ℂ) * log (1 + vVal 1)) *
          exp (-(1 / 3 : ℂ) * log (1 + vVal z)) *
          exp (-(1 / 3 : ℂ) * log (1 + alphaU * Wfn z ^ 3))) := by ring
    _ = z * exp ((1 / 3 : ℂ) * log (1 + alphaU) +
          (1 / 3 : ℂ) * log (1 + vVal 1) +
          -(1 / 3 : ℂ) * log (1 + vVal z) +
          -(1 / 3 : ℂ) * log (1 + alphaU * Wfn z ^ 3)) := by
        simp only [exp_add]
    _ = z := by rw [hlog, exp_zero, mul_one]

private lemma Wderiv_mul_Phideriv {z : ℂ} (hz : ‖qVal z‖ ≤ 1) :
    Wderiv z * Phideriv (Wfn z) = 1 := by
  rw [Wderiv, Phideriv, betaC, gammaC]
  have hlog :
      (1 / 3 : ℂ) * log (1 + vVal 1) + -(4 / 3 : ℂ) * log (1 + vVal z) +
        (1 / 3 : ℂ) * log (1 + alphaU) +
        -(4 / 3 : ℂ) * log (1 + alphaU * Wfn z ^ 3) = -log ((1297 : ℂ)⁻¹) := by
    have h1 := base_log_sum
    have h2 := log_sum_u_v hz
    linear_combination (1 / 3 : ℂ) * h1 - (4 / 3 : ℂ) * h2
  calc
    exp ((1 / 3 : ℂ) * log (1 + vVal 1)) / 1297 *
        exp (-(4 / 3 : ℂ) * log (1 + vVal z)) *
        (exp ((1 / 3 : ℂ) * log (1 + alphaU)) *
          exp (-(4 / 3 : ℂ) * log (1 + alphaU * Wfn z ^ 3)))
      = (1297 : ℂ)⁻¹ * (exp ((1 / 3 : ℂ) * log (1 + vVal 1)) *
          exp (-(4 / 3 : ℂ) * log (1 + vVal z)) *
          exp ((1 / 3 : ℂ) * log (1 + alphaU)) *
          exp (-(4 / 3 : ℂ) * log (1 + alphaU * Wfn z ^ 3))) := by ring
    _ = (1297 : ℂ)⁻¹ * exp ((1 / 3 : ℂ) * log (1 + vVal 1) +
          -(4 / 3 : ℂ) * log (1 + vVal z) +
          (1 / 3 : ℂ) * log (1 + alphaU) +
          -(4 / 3 : ℂ) * log (1 + alphaU * Wfn z ^ 3)) := by
        simp only [exp_add]
    _ = (1297 : ℂ)⁻¹ * exp (-log ((1297 : ℂ)⁻¹)) := by rw [hlog]
    _ = 1 := by
        rw [exp_neg, exp_log (by norm_num : (1297 : ℂ)⁻¹ ≠ 0)]
        norm_num

private lemma exp_mul_log_mul_inv {u a : ℂ} (hu : u ≠ 0) :
    exp (a * log u) * u⁻¹ = exp ((a - 1) * log u) := by
  calc
    exp (a * log u) * u⁻¹
      = exp (a * log u) * exp (-log u) := by
        rw [exp_neg, exp_log hu]
    _ = exp ((a - 1) * log u) := by
        rw [← exp_add]; congr 1; ring

private lemma mul_exp_mul_log {u a : ℂ} (hu : u ≠ 0) :
    u * exp (a * log u) = exp ((a + 1) * log u) := by
  calc
    u * exp (a * log u)
      = exp (log u) * exp (a * log u) := by
        rw [exp_log hu]
    _ = exp ((a + 1) * log u) := by
        rw [← exp_add]; congr 1; ring

private lemma hasDerivAt_Wfn {z : ℂ} (hz : ‖qVal z‖ ≤ 1) :
    HasDerivAt Wfn (Wderiv z) z := by
  have hre : 0 < (1 + vVal z).re := one_add_vVal_re_pos hz
  have hvz : 1 + vVal z ≠ 0 := by
    intro h; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hv_deriv : HasDerivAt (fun t : ℂ => 1 + vVal t) (3 * 36 * I * z ^ 2 / 1297) z := by
    have hp : HasDerivAt (fun t : ℂ => t ^ 3) (3 * z ^ 2) z := by
      simpa using (hasDerivAt_pow 3 z)
    have h0 : HasDerivAt (fun t : ℂ => 1 + (36 * I * t ^ 3 - 1296) / 1297)
        (36 * I * (3 * z ^ 2) / 1297) z :=
      (((hp.const_mul (36 * I)).sub_const 1296).div_const 1297).const_add 1
    have hfun : (fun t : ℂ => 1 + vVal t) = (fun t : ℂ => 1 + (36 * I * t ^ 3 - 1296) / 1297) := by
      ext t; rw [vVal_eq]
    rw [hfun]
    have hval : 36 * I * (3 * z ^ 2) / 1297 = 3 * 36 * I * z ^ 2 / 1297 := by ring
    rwa [hval] at h0
  have hlog : HasDerivAt (fun t : ℂ => log (1 + vVal t))
      ((1 + vVal z)⁻¹ * (3 * 36 * I * z ^ 2 / 1297)) z :=
    HasDerivAt.comp z (hasDerivAt_log (Or.inl hre)) hv_deriv
  have hexp : HasDerivAt (fun t : ℂ => exp (-(1 / 3 : ℂ) * log (1 + vVal t)))
      (exp (-(1 / 3 : ℂ) * log (1 + vVal z)) *
        (-(1 / 3 : ℂ) * ((1 + vVal z)⁻¹ * (3 * 36 * I * z ^ 2 / 1297)))) z :=
    HasDerivAt.comp z (hasDerivAt_exp _) (hlog.const_mul (-(1 / 3 : ℂ)))
  have hprod : HasDerivAt (fun t : ℂ => (betaC * t) * exp (-(1 / 3 : ℂ) * log (1 + vVal t)))
      ((betaC * 1) * exp (-(1 / 3 : ℂ) * log (1 + vVal z)) +
        (betaC * z) * (exp (-(1 / 3 : ℂ) * log (1 + vVal z)) *
          (-(1 / 3 : ℂ) * ((1 + vVal z)⁻¹ * (3 * 36 * I * z ^ 2 / 1297))))) z :=
    ((hasDerivAt_id z).const_mul betaC).mul hexp
  have hval : (betaC * 1) * exp (-(1 / 3 : ℂ) * log (1 + vVal z)) +
      (betaC * z) * (exp (-(1 / 3 : ℂ) * log (1 + vVal z)) *
        (-(1 / 3 : ℂ) * ((1 + vVal z)⁻¹ * (3 * 36 * I * z ^ 2 / 1297)))) = Wderiv z := by
    have hexp4 : exp (-(4 / 3 : ℂ) * log (1 + vVal z)) =
        exp (-(1 / 3 : ℂ) * log (1 + vVal z)) * (1 + vVal z)⁻¹ := by
      rw [exp_mul_log_mul_inv hvz]; congr 1; ring
    have h1v : 1 - 36 * I * z ^ 3 / (1297 * (1 + vVal z)) = (1297 * (1 + vVal z))⁻¹ := by
      rw [one_add_vVal]
      have hden : (1 + 36 * I * z ^ 3 : ℂ) ≠ 0 := by
        intro h; apply hvz; rw [one_add_vVal, h, zero_div]
      field_simp [hden]
      ring
    rw [Wderiv, hexp4]
    calc
      betaC * 1 * exp (-(1 / 3 : ℂ) * log (1 + vVal z)) +
          betaC * z * (exp (-(1 / 3 : ℂ) * log (1 + vVal z)) *
            (-(1 / 3 : ℂ) * ((1 + vVal z)⁻¹ * (3 * 36 * I * z ^ 2 / 1297))))
        = betaC * exp (-(1 / 3 : ℂ) * log (1 + vVal z)) *
            (1 - 36 * I * z ^ 3 / (1297 * (1 + vVal z))) := by
          field_simp [hvz]; ring
      _ = betaC * exp (-(1 / 3 : ℂ) * log (1 + vVal z)) * (1297 * (1 + vVal z))⁻¹ := by
          rw [h1v]
      _ = betaC / 1297 * (exp (-(1 / 3 : ℂ) * log (1 + vVal z)) * (1 + vVal z)⁻¹) := by
          rw [mul_inv]; ring
  rw [hval] at hprod
  exact hprod

/-! ### Part 3: Function J and nonvanishing of N_r on the closed unit disk -/

private noncomputable def Jfn (w : ℂ) : ℂ :=
  w * (1 + alphaU * w ^ 3) -
    aPt * gammaC⁻¹ * exp ((4 / 3 : ℂ) * log (1 + alphaU * w ^ 3))

private noncomputable def Jderiv (w : ℂ) : ℂ :=
  1 + 4 * alphaU * w ^ 3 -
    aPt * gammaC⁻¹ * (4 * alphaU * w ^ 2) *
      exp ((1 / 3 : ℂ) * log (1 + alphaU * w ^ 3))

private noncomputable def Jderiv2 (w : ℂ) : ℂ :=
  12 * alphaU * w ^ 2 -
    aPt * gammaC⁻¹ * (8 * alphaU * w *
        exp ((1 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) +
      4 * alphaU ^ 2 * w ^ 4 *
        exp (-(2 / 3 : ℂ) * log (1 + alphaU * w ^ 3)))

private lemma Jfn_eq_div {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Jfn w = (Phifn w - aPt) / Phideriv w := by
  have hre : 0 < (1 + alphaU * w ^ 3).re := one_add_u_re_pos hw
  have hu : 1 + alphaU * w ^ 3 ≠ 0 := by
    intro h; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hterm1 : (1 + alphaU * w ^ 3) *
      exp (-(4 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) =
      exp (-(1 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) := by
    rw [mul_exp_mul_log hu]; congr 1; ring
  have hterm2 : exp ((4 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) *
      exp (-(4 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) = 1 := by
    rw [← exp_add]
    have h0 : (4 / 3 : ℂ) * log (1 + alphaU * w ^ 3) +
        -(4 / 3 : ℂ) * log (1 + alphaU * w ^ 3) = 0 := by ring
    rw [h0, exp_zero]
  rw [eq_div_iff (Phideriv_ne_zero w), Jfn, Phifn, Phideriv]
  calc
    (w * (1 + alphaU * w ^ 3) -
        aPt * gammaC⁻¹ * exp ((4 / 3 : ℂ) * log (1 + alphaU * w ^ 3))) *
        (gammaC * exp (-(4 / 3 : ℂ) * log (1 + alphaU * w ^ 3)))
      = gammaC * w * ((1 + alphaU * w ^ 3) *
          exp (-(4 / 3 : ℂ) * log (1 + alphaU * w ^ 3))) -
        aPt * (gammaC⁻¹ * gammaC) *
          (exp ((4 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) *
            exp (-(4 / 3 : ℂ) * log (1 + alphaU * w ^ 3))) := by ring
    _ = gammaC * w * exp (-(1 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) - aPt := by
        rw [hterm1, hterm2, inv_mul_cancel₀ gammaC_ne_zero, mul_one, mul_one]

private lemma Jfn_one : Jfn 1 = -(1 / 12 : ℂ) := by
  have hu : 1 + alphaU ≠ 0 := by
    intro h; have := one_add_alphaU_re_pos; rw [h, zero_re] at this; exact lt_irrefl 0 this
  have h1 : gammaC⁻¹ * exp ((4 / 3 : ℂ) * log (1 + alphaU)) = 1 + alphaU := by
    rw [gammaC, ← exp_neg, ← exp_add]
    have hs : -((1 / 3 : ℂ) * log (1 + alphaU)) + (4 / 3 : ℂ) * log (1 + alphaU) =
        log (1 + alphaU) := by ring
    rw [hs, exp_log hu]
  rw [Jfn]
  simp only [one_pow, mul_one, one_mul]
  rw [mul_assoc, h1, one_add_alphaU, aPt]
  field_simp [one_add_36I_ne_zero]
  ring

private lemma Jderiv_one : Jderiv 1 = 1 + 12 * I := by
  have h1 : gammaC⁻¹ * exp ((1 / 3 : ℂ) * log (1 + alphaU)) = 1 := by
    rw [gammaC, inv_mul_cancel₀ (exp_ne_zero _)]
  rw [Jderiv]
  simp only [one_pow, mul_one]
  calc
    1 + 4 * alphaU - aPt * gammaC⁻¹ * (4 * alphaU) *
        exp ((1 / 3 : ℂ) * log (1 + alphaU))
      = 1 + 4 * alphaU - aPt * (4 * alphaU) *
          (gammaC⁻¹ * exp ((1 / 3 : ℂ) * log (1 + alphaU))) := by ring
    _ = 1 + 4 * alphaU * (1 - aPt) := by rw [h1]; ring
    _ = 1 + 12 * I := by
        rw [alphaU, aPt]
        field_simp [one_add_36I_ne_zero]
        ring

private noncomputable def delta0 : ℝ := (1 : ℝ) / 10000

private lemma delta0_pos : 0 < delta0 := by norm_num [delta0]

private lemma one_add_u_re_pos_of_ball {w : ℂ} (hw : ‖w - 1‖ ≤ delta0) :
    0 < (1 + alphaU * w ^ 3).re := by
  apply re_pos_of_norm_lt_one
  rw [norm_mul, norm_alphaU, norm_pow]
  have hw1 : ‖w‖ ≤ 1 + delta0 := by
    have htri : ‖w‖ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le (w - 1) 1
    simp only [norm_one] at htri
    linarith
  have hcube : ‖w‖ ^ 3 ≤ (1 + delta0) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg w) hw1 3
  have hbound : rhoV * (1 + delta0) ^ 3 < 1 := by
    rw [rhoV, div_mul_eq_mul_div, div_lt_one sqrtC_pos]
    have hsq : (36 * (1 + delta0) ^ 3) ^ 2 < sqrtC ^ 2 := by
      rw [sqrtC_sq, delta0]; norm_num
    nlinarith [sqrtC_pos, delta0_pos]
  calc
    rhoV * ‖w‖ ^ 3 ≤ rhoV * (1 + delta0) ^ 3 := mul_le_mul_of_nonneg_left hcube rhoV_pos.le
    _ < 1 := hbound

private lemma hasDerivAt_Jfn {w : ℂ} (hw : 0 < (1 + alphaU * w ^ 3).re) :
    HasDerivAt Jfn (Jderiv w) w := by
  have hu : 1 + alphaU * w ^ 3 ≠ 0 := by
    intro h; rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  have hpow : HasDerivAt (fun t : ℂ => 1 + alphaU * t ^ 3) (3 * alphaU * w ^ 2) w := by
    have h1 := ((hasDerivAt_pow 3 w).const_mul alphaU).const_add 1
    have hv : alphaU * (3 * w ^ 2) = 3 * alphaU * w ^ 2 := by ring
    simpa [hv] using h1
  have hlog : HasDerivAt (fun t : ℂ => log (1 + alphaU * t ^ 3))
      ((1 + alphaU * w ^ 3)⁻¹ * (3 * alphaU * w ^ 2)) w :=
    HasDerivAt.comp w (hasDerivAt_log (Or.inl hw)) hpow
  have hexp : HasDerivAt (fun t : ℂ => exp ((4 / 3 : ℂ) * log (1 + alphaU * t ^ 3)))
      (exp ((4 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) *
        ((4 / 3 : ℂ) * ((1 + alphaU * w ^ 3)⁻¹ * (3 * alphaU * w ^ 2)))) w :=
    HasDerivAt.comp w (hasDerivAt_exp _) (hlog.const_mul (4 / 3 : ℂ))
  have hpoly : HasDerivAt (fun t : ℂ => t * (1 + alphaU * t ^ 3))
      (1 * (1 + alphaU * w ^ 3) + w * (3 * alphaU * w ^ 2)) w :=
    (hasDerivAt_id w).mul hpow
  have hall := hpoly.sub (hexp.const_mul (aPt * gammaC⁻¹))
  have hval : 1 * (1 + alphaU * w ^ 3) + w * (3 * alphaU * w ^ 2) -
      aPt * gammaC⁻¹ * (exp ((4 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) *
        ((4 / 3 : ℂ) * ((1 + alphaU * w ^ 3)⁻¹ * (3 * alphaU * w ^ 2)))) = Jderiv w := by
    have hexp_shift : exp ((4 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) *
        (1 + alphaU * w ^ 3)⁻¹ = exp ((1 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) := by
      rw [exp_mul_log_mul_inv hu]; congr 1; ring
    rw [Jderiv, ← hexp_shift]
    ring
  rw [hval] at hall
  exact hall

private lemma hasDerivAt_Jderiv {w : ℂ} (hw : 0 < (1 + alphaU * w ^ 3).re) :
    HasDerivAt Jderiv (Jderiv2 w) w := by
  have hu : 1 + alphaU * w ^ 3 ≠ 0 := by
    intro h; rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  have hpow : HasDerivAt (fun t : ℂ => 1 + alphaU * t ^ 3) (3 * alphaU * w ^ 2) w := by
    have h1 := ((hasDerivAt_pow 3 w).const_mul alphaU).const_add 1
    have hv : alphaU * (3 * w ^ 2) = 3 * alphaU * w ^ 2 := by ring
    simpa [hv] using h1
  have hlog : HasDerivAt (fun t : ℂ => log (1 + alphaU * t ^ 3))
      ((1 + alphaU * w ^ 3)⁻¹ * (3 * alphaU * w ^ 2)) w :=
    HasDerivAt.comp w (hasDerivAt_log (Or.inl hw)) hpow
  have hexp : HasDerivAt (fun t : ℂ => exp ((1 / 3 : ℂ) * log (1 + alphaU * t ^ 3)))
      (exp ((1 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) *
        ((1 / 3 : ℂ) * ((1 + alphaU * w ^ 3)⁻¹ * (3 * alphaU * w ^ 2)))) w :=
    HasDerivAt.comp w (hasDerivAt_exp _) (hlog.const_mul (1 / 3 : ℂ))
  have hfirst : HasDerivAt (fun t : ℂ => 1 + 4 * alphaU * t ^ 3) (12 * alphaU * w ^ 2) w := by
    have h1 := ((hasDerivAt_pow 3 w).const_mul (4 * alphaU)).const_add 1
    have hv : 4 * alphaU * (3 * w ^ 2) = 12 * alphaU * w ^ 2 := by ring
    simpa [hv] using h1
  have hquad : HasDerivAt (fun t : ℂ => aPt * gammaC⁻¹ * (4 * alphaU * t ^ 2))
      (aPt * gammaC⁻¹ * (8 * alphaU * w)) w := by
    have h1 := (((hasDerivAt_pow 2 w).const_mul (4 * alphaU)).const_mul (aPt * gammaC⁻¹))
    have hv : aPt * gammaC⁻¹ * (4 * alphaU * (2 * w)) = aPt * gammaC⁻¹ * (8 * alphaU * w) := by ring
    simpa [hv] using h1
  have hall := hfirst.sub (hquad.mul hexp)
  have hval : 12 * alphaU * w ^ 2 -
      (aPt * gammaC⁻¹ * (8 * alphaU * w) *
          exp ((1 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) +
        aPt * gammaC⁻¹ * (4 * alphaU * w ^ 2) *
          (exp ((1 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) *
            ((1 / 3 : ℂ) * ((1 + alphaU * w ^ 3)⁻¹ * (3 * alphaU * w ^ 2))))) = Jderiv2 w := by
    have hexp_shift : exp ((1 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) *
        (1 + alphaU * w ^ 3)⁻¹ = exp (-(2 / 3 : ℂ) * log (1 + alphaU * w ^ 3)) := by
      rw [exp_mul_log_mul_inv hu]; congr 1; ring
    rw [Jderiv2, ← hexp_shift]
    ring
  rw [hval] at hall
  exact hall

private lemma continuousOn_Jfn_closedBall : ContinuousOn Jfn (closedBall 0 1) := by
  intro w hw
  have hre : 0 < (1 + alphaU * w ^ 3).re := one_add_u_re_pos (by simpa using hw)
  exact (hasDerivAt_Jfn hre).continuousAt.continuousWithinAt

private lemma continuousOn_Jderiv2_ball : ContinuousOn Jderiv2 (closedBall 1 delta0) := by
  have hlog : ContinuousOn (fun w : ℂ => log (1 + alphaU * w ^ 3)) (closedBall 1 delta0) := by
    intro w hw
    have hre : 0 < (1 + alphaU * w ^ 3).re :=
      one_add_u_re_pos_of_ball (by simpa [mem_closedBall, dist_eq_norm] using hw)
    have hcont : ContinuousAt (fun t : ℂ => 1 + alphaU * t ^ 3) w := by fun_prop
    exact (ContinuousAt.comp (g := log) (f := fun t : ℂ => 1 + alphaU * t ^ 3)
      (hasDerivAt_log (Or.inl hre)).continuousAt hcont).continuousWithinAt
  unfold Jderiv2
  fun_prop (disch := assumption)

private lemma Jfn_taylor_bound :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ x : ℂ, ‖x‖ ≤ delta0 →
      ‖Jfn (1 + x) - (-(1 / 12 : ℂ)) - (1 + 12 * I) * x‖ ≤ M2 * ‖x‖ ^ 2 := by
  obtain ⟨M2, hM2⟩ :=
    (isCompact_closedBall (1 : ℂ) delta0).exists_bound_of_continuousOn continuousOn_Jderiv2_ball
  refine ⟨max M2 0, le_max_right _ _, fun x hx => ?_⟩
  have hM2' : ∀ w ∈ closedBall (1 : ℂ) delta0, ‖Jderiv2 w‖ ≤ max M2 0 :=
    fun w hw => (hM2 w hw).trans (le_max_left _ _)
  have hJ1 : ∀ w ∈ closedBall (1 : ℂ) ‖x‖, ‖Jderiv w - Jderiv 1‖ ≤ max M2 0 * ‖x‖ := by
    intro w hw
    have hsub : closedBall (1 : ℂ) ‖x‖ ⊆ closedBall 1 delta0 := closedBall_subset_closedBall hx
    have hbd : ‖Jderiv w - Jderiv 1‖ ≤ max M2 0 * ‖w - 1‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hasDerivAt_Jderiv (one_add_u_re_pos_of_ball
          (by simpa [mem_closedBall, dist_eq_norm] using ht))).hasDerivWithinAt)
        hM2' (convex_closedBall 1 delta0) (mem_closedBall_self delta0_pos.le) (hsub hw)
    have hw1 : ‖w - 1‖ ≤ ‖x‖ := by simpa [mem_closedBall, dist_eq_norm] using hw
    calc
      ‖Jderiv w - Jderiv 1‖ ≤ max M2 0 * ‖w - 1‖ := hbd
      _ ≤ max M2 0 * ‖x‖ := mul_le_mul_of_nonneg_left hw1 (le_max_right _ _)
  let g : ℂ → ℂ := fun w => Jfn w - Jfn 1 - Jderiv 1 * (w - 1)
  have hg_deriv : ∀ w ∈ closedBall (1 : ℂ) ‖x‖, HasDerivWithinAt g (Jderiv w - Jderiv 1) (closedBall 1 ‖x‖) w := by
    intro w hw
    have hw' : ‖w - 1‖ ≤ delta0 :=
      (by simpa [mem_closedBall, dist_eq_norm] using hw : ‖w - 1‖ ≤ ‖x‖).trans hx
    have h1 := hasDerivAt_Jfn (one_add_u_re_pos_of_ball hw')
    have h2 : HasDerivAt (fun t : ℂ => Jderiv 1 * (t - 1)) (Jderiv 1) w := by
      simpa using ((hasDerivAt_id w).sub_const (1 : ℂ)).const_mul (Jderiv 1)
    have h3 : HasDerivAt g (Jderiv w - Jderiv 1) w := (h1.sub_const (Jfn 1)).sub h2
    exact h3.hasDerivWithinAt
  have h1x : (1 + x) ∈ closedBall (1 : ℂ) ‖x‖ := by
    simp [mem_closedBall, dist_eq_norm]
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hJ1 (convex_closedBall 1 ‖x‖) (mem_closedBall_self (norm_nonneg x)) h1x
  have hg1 : g 1 = 0 := by simp [g]
  have hgx : g (1 + x) = Jfn (1 + x) - (-(1 / 12 : ℂ)) - (1 + 12 * I) * x := by
    simp only [g, Jfn_one, Jderiv_one, add_sub_cancel_left]
  rw [hgx, hg1, sub_zero, add_sub_cancel_left] at hbound
  calc
    ‖Jfn (1 + x) - -(1 / 12 : ℂ) - (1 + 12 * I) * x‖
      ≤ max M2 0 * ‖x‖ * ‖x‖ := hbound
    _ = max M2 0 * ‖x‖ ^ 2 := by ring

private lemma norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have := norm_add_le (a + b + c) d; have := norm_add_le (a + b) c; have := norm_add_le a b; linarith

private lemma norm_add6_sub_le (a b c d e f g : ℂ) :
    ‖a + b + c + d + e + f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have := norm_sub_le (a + b + c + d + e + f) g
  have := norm_add_le (a + b + c + d + e) f
  have := norm_add_le (a + b + c + d) e
  have := norm_add4_le a b c d
  linarith

private lemma norm_add3_sub_add2_le (a b c d e f : ℂ) :
    ‖a + b + c - d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have := norm_add_le (a + b + c - d + e) f
  have := norm_add_le (a + b + c - d) e
  have := norm_sub_le (a + b + c) d
  have := norm_add_le (a + b) c
  have := norm_add_le a b
  linarith

private noncomputable def Nfn (r : ℝ) (w : ℂ) : ℂ :=
  (w - r) * (1 - r * w) + (1 - (r : ℂ) ^ 2) * Jfn w

private lemma exists_r_Nfn_ne_zero :
    ∃ r : ℝ, ‖Wfn aPt‖ < r ∧ r < 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → Nfn r w ≠ 0 := by
  obtain ⟨MJ0, hMJ0⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn continuousOn_Jfn_closedBall
  obtain ⟨MJ, hMJ_ge1, hMJ⟩ : ∃ MJ : ℝ, 1 ≤ MJ ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Jfn w‖ ≤ MJ :=
    ⟨max MJ0 1, le_max_right _ _, fun w hw => (hMJ0 w (by simpa using hw)).trans (le_max_left _ _)⟩
  obtain ⟨M2, hM2_nn, hTay⟩ := Jfn_taylor_bound
  have hwa_lt : ‖Wfn aPt‖ < 1 := norm_Wfn_lt_one norm_qVal_aPt_lt_one
  obtain ⟨C3, hC3_eq, hC3_pos⟩ : ∃ C3 : ℝ, C3 = 1 + 1 + 2 + MJ + 2 * M2 + 169 + 26 ∧ 0 < C3 :=
    ⟨1 + 1 + 2 + MJ + 2 * M2 + 169 + 26, rfl, by linarith⟩
  have h_eps_ex : ∃ eps : ℝ, 0 < eps ∧ eps < 1 - ‖Wfn aPt‖ ∧ eps ≤ 1 / 4 ∧
      eps * (4 + 2 + 2 * MJ) ≤ delta0 ^ 2 / 2 ∧
      Real.sqrt eps ≤ 1 / (2 * (1 + 2 * M2 + 52)) ∧
      C3 * eps ≤ 1 / 36 ∧ C3 * Real.sqrt eps ≤ 1 / 6 := by
    let e0 : ℝ :=
      min ((1 - ‖Wfn aPt‖) / 2)
        (min (1 / 4)
          (min (delta0 ^ 2 / (2 * (4 + 2 + 2 * MJ)))
            (min (1 / (4 * (1 + 2 * M2 + 52) ^ 2))
              (min (1 / (36 * C3)) (1 / (36 * C3 ^ 2))))))
    have he0_pos : 0 < e0 := by
      refine lt_min (by linarith) (lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))))
      · exact div_pos (sq_pos_of_pos delta0_pos) (by positivity)
      · positivity
      · positivity
      · positivity
    refine ⟨e0, he0_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith),
      (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_, ?_⟩
    · have h1 : e0 ≤ delta0 ^ 2 / (2 * (4 + 2 + 2 * MJ)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (4 + 2 + 2 * MJ))).mp h1
      linarith
    · have h1 : e0 ≤ 1 / (4 * (1 + 2 * M2 + 52) ^ 2) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsq : (1 / (2 * (1 + 2 * M2 + 52))) ^ 2 = 1 / (4 * (1 + 2 * M2 + 52) ^ 2) := by
        rw [div_pow]; ring
      linarith
    · have h1 : e0 ≤ 1 / (36 * C3) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 36 * C3)).mp h1
      linarith
    · have h1 : e0 ≤ 1 / (36 * C3 ^ 2) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 36 * C3 ^ 2)).mp h1
      have hsq : (C3 * Real.sqrt e0) ^ 2 ≤ (1 / 6) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt he0_pos.le]; linarith
      nlinarith [Real.sqrt_nonneg e0]
  obtain ⟨eps, heps_pos, heps_wa, heps_quarter, heps_far, heps_rt, heps_im, heps_re⟩ := h_eps_ex
  refine ⟨1 - eps, by linarith, by linarith, fun w hw hzero => ?_⟩
  set x : ℂ := w - 1
  have hw_eq : w = 1 + x := by ring
  have hx_le2 : ‖x‖ ≤ 2 := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le w 1
    _ ≤ 1 + 1 := by simp [hw]
    _ = 2 := by norm_num
  have hprod : (w - ((1 - eps : ℝ) : ℂ)) * (1 - ((1 - eps : ℝ) : ℂ) * w) =
      -x ^ 2 + (eps : ℂ) * x ^ 2 + (eps : ℂ) ^ 2 + (eps : ℂ) ^ 2 * x := by
    rw [hw_eq]; push_cast; ring
  have h1r2 : (1 - ((1 - eps : ℝ) : ℂ) ^ 2) = 2 * (eps : ℂ) - (eps : ℂ) ^ 2 := by
    push_cast; ring
  have hN_eq : -x ^ 2 + (eps : ℂ) * x ^ 2 + (eps : ℂ) ^ 2 + (eps : ℂ) ^ 2 * x +
      (2 * (eps : ℂ) - (eps : ℂ) ^ 2) * Jfn w = 0 := by
    rw [← hprod, ← h1r2]; exact hzero
  by_cases hfar : delta0 ≤ ‖x‖
  · have hx2 : x ^ 2 = (eps : ℂ) * x ^ 2 + (eps : ℂ) ^ 2 + (eps : ℂ) ^ 2 * x +
        (2 * (eps : ℂ) - (eps : ℂ) ^ 2) * Jfn w := by linear_combination -hN_eq
    have hnorm : ‖x‖ ^ 2 ≤ eps * (4 + 2 + 2 * MJ) := by
      have h2m : ‖(2 * (eps : ℂ) - (eps : ℂ) ^ 2)‖ ≤ 2 * eps := by
        have : (2 * (eps : ℂ) - (eps : ℂ) ^ 2) = ((2 * eps - eps ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, norm_real, Real.norm_of_nonneg (by nlinarith)]
        nlinarith
      calc
        ‖x‖ ^ 2 = ‖x ^ 2‖ := (norm_pow x 2).symm
        _ = ‖(eps : ℂ) * x ^ 2 + (eps : ℂ) ^ 2 + (eps : ℂ) ^ 2 * x +
              (2 * (eps : ℂ) - (eps : ℂ) ^ 2) * Jfn w‖ := congr_arg norm hx2
        _ ≤ ‖(eps : ℂ) * x ^ 2‖ + ‖(eps : ℂ) ^ 2‖ + ‖(eps : ℂ) ^ 2 * x‖ +
              ‖(2 * (eps : ℂ) - (eps : ℂ) ^ 2) * Jfn w‖ := by apply norm_add4_le
        _ = eps * ‖x‖ ^ 2 + eps ^ 2 + eps ^ 2 * ‖x‖ +
              ‖2 * (eps : ℂ) - (eps : ℂ) ^ 2‖ * ‖Jfn w‖ := by
            simp [norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
        _ ≤ eps * 4 + eps * 1 + eps * 1 + (2 * eps) * MJ := by
            have h11 : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
            have h12 : eps ^ 2 ≤ eps * 1 := by nlinarith
            have h13 : eps ^ 2 * ‖x‖ ≤ eps * 1 := by nlinarith [norm_nonneg x]
            have h14 : ‖2 * (eps : ℂ) - (eps : ℂ) ^ 2‖ * ‖Jfn w‖ ≤ (2 * eps) * MJ :=
              mul_le_mul h2m (hMJ w hw) (norm_nonneg _) (by positivity)
            nlinarith
        _ = eps * (4 + 2 + 2 * MJ) := by ring
    have hd2 : delta0 ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [delta0_pos]
    have hd2_pos : 0 < delta0 ^ 2 := sq_pos_of_pos delta0_pos
    linarith
  · push Not at hfar
    set R : ℂ := Jfn (1 + x) - (-(1 / 12 : ℂ)) - (1 + 12 * I) * x
    have hR : ‖R‖ ≤ M2 * ‖x‖ ^ 2 := hTay x hfar.le
    have hJ_split : Jfn w = -(1 / 12 : ℂ) + (1 + 12 * I) * x + R := by
      rw [hw_eq]; simp only [R]; ring
    have hnorm12 : ‖(1 + 12 * I : ℂ)‖ ≤ 13 := by
      have hsq : ‖(1 + 12 * I : ℂ)‖ ^ 2 ≤ 13 ^ 2 := by
        rw [Complex.sq_norm]; norm_num [normSq_apply]
      nlinarith [norm_nonneg (1 + 12 * I : ℂ)]
    have hx_le_sqrt : ‖x‖ ≤ Real.sqrt eps := by
      by_contra hgt
      push Not at hgt
      have hsq_gt : eps < ‖x‖ ^ 2 := by
        have := Real.sq_sqrt heps_pos.le
        nlinarith [Real.sqrt_nonneg eps]
      have hx_eq : x ^ 2 = -(eps : ℂ) / 6 + 2 * (eps : ℂ) * (1 + 12 * I) * x +
          2 * (eps : ℂ) * R + (eps : ℂ) * x ^ 2 + (eps : ℂ) ^ 2 + (eps : ℂ) ^ 2 * x -
          (eps : ℂ) ^ 2 * Jfn w := by
        linear_combination -hN_eq + (2 * (eps : ℂ)) * hJ_split
      have hnorm : ‖x‖ ^ 2 ≤ eps / 6 + 26 * eps * ‖x‖ + 2 * eps * M2 * ‖x‖ ^ 2 +
          eps * ‖x‖ ^ 2 + eps ^ 2 * (1 + 2 + MJ) := by
        have t1 : ‖-(eps : ℂ) / 6‖ = eps / 6 := by
          rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg heps_pos.le]
          norm_num
        have t2 : ‖2 * (eps : ℂ) * (1 + 12 * I) * x‖ ≤ 26 * eps * ‖x‖ := by
          have hm : ‖2 * (eps : ℂ) * (1 + 12 * I) * x‖ =
              (2 * eps * ‖x‖) * ‖(1 + 12 * I : ℂ)‖ := by
            simp [norm_real, Real.norm_of_nonneg heps_pos.le]; ring
          rw [hm]
          have hnn : 0 ≤ 2 * eps * ‖x‖ := by positivity
          have := mul_le_mul_of_nonneg_left hnorm12 hnn
          linarith
        have t3 : ‖2 * (eps : ℂ) * R‖ ≤ 2 * eps * M2 * ‖x‖ ^ 2 := by
          have hm : ‖2 * (eps : ℂ) * R‖ = (2 * eps) * ‖R‖ := by
            simp [norm_real, Real.norm_of_nonneg heps_pos.le]
          rw [hm]
          have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 2 * eps)
          linarith
        have t4 : ‖(eps : ℂ) * x ^ 2‖ = eps * ‖x‖ ^ 2 := by
          simp [norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
        have t5 : ‖(eps : ℂ) ^ 2‖ = eps ^ 2 := by
          simp [norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
        have t6 : ‖(eps : ℂ) ^ 2 * x‖ ≤ eps ^ 2 * 2 := by
          simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
          nlinarith
        have t7 : ‖(eps : ℂ) ^ 2 * Jfn w‖ ≤ eps ^ 2 * MJ := by
          simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
          exact mul_le_mul_of_nonneg_left (hMJ w hw) (sq_nonneg eps)
        have hsqn := (congr_arg norm hx_eq).trans_le (norm_add6_sub_le (-(eps : ℂ) / 6)
          (2 * (eps : ℂ) * (1 + 12 * I) * x) (2 * (eps : ℂ) * R) ((eps : ℂ) * x ^ 2)
          ((eps : ℂ) ^ 2) ((eps : ℂ) ^ 2 * x) ((eps : ℂ) ^ 2 * Jfn w))
        rw [norm_pow] at hsqn
        linarith only [hsqn, t1, t2, t3, t4, t5, t6, t7]
      have h26 : 26 * eps * ‖x‖ ≤ 26 * Real.sqrt eps * ‖x‖ ^ 2 := by
        have h2 : Real.sqrt eps * ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith only [hgt, norm_nonneg x]
        calc
          26 * eps * ‖x‖ = 26 * (Real.sqrt eps * Real.sqrt eps) * ‖x‖ := by
            rw [Real.mul_self_sqrt heps_pos.le]
          _ = (26 * Real.sqrt eps) * (Real.sqrt eps * ‖x‖) := by ring
          _ ≤ (26 * Real.sqrt eps) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      have hcoeff : (1 + 2 * M2) * eps + 26 * Real.sqrt eps ≤ 1 / 2 := by
        have hsq_le1 : eps ≤ Real.sqrt eps := by
          nlinarith only [heps_pos, heps_quarter, Real.sq_sqrt heps_pos.le, Real.sqrt_nonneg eps]
        have hpos : 0 < 1 + 2 * M2 + 52 := by linarith only [hM2_nn]
        have hsum : (1 + 2 * M2 + 52) * Real.sqrt eps ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left heps_rt hpos.le
          have hr : (1 + 2 * M2 + 52) * (1 / (2 * (1 + 2 * M2 + 52))) = 1 / 2 := by field_simp
          linarith only [this, hr]
        have hstep1 : (1 + 2 * M2) * eps ≤ (1 + 2 * M2) * Real.sqrt eps :=
          mul_le_mul_of_nonneg_left hsq_le1 (by linarith only [hM2_nn])
        linarith only [hsum, hstep1, Real.sqrt_nonneg eps]
      have hlast : eps ^ 2 * (1 + 2 + MJ) ≤ eps / 6 := by
        have hMJ_le : 1 + 2 + MJ ≤ C3 := by linarith only [hC3_eq, hM2_nn]
        have hstep : eps * (1 + 2 + MJ) ≤ C3 * eps := by nlinarith only [hMJ_le, heps_pos]
        nlinarith only [hstep, heps_im, heps_pos]
      have hcomb : ((1 + 2 * M2) * eps + 26 * Real.sqrt eps) * ‖x‖ ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      have hmid : ‖x‖ ^ 2 ≤ eps / 6 + ((1 + 2 * M2) * eps + 26 * Real.sqrt eps) * ‖x‖ ^ 2 +
          eps ^ 2 * (1 + 2 + MJ) := by
        linarith only [hnorm, h26]
      linarith only [hmid, hcomb, hlast, hsq_gt, heps_pos]
    obtain ⟨y, hy_def⟩ : ∃ y : ℂ, y = x - (eps : ℂ) * (1 + 12 * I) := ⟨_, rfl⟩
    obtain ⟨E, hE_def⟩ : ∃ E : ℂ, E = y ^ 2 + (eps : ℂ) / 6 := ⟨_, rfl⟩
    have hx2_le : ‖x‖ ^ 2 ≤ eps := by
      have := Real.sq_sqrt heps_pos.le
      nlinarith only [hx_le_sqrt, norm_nonneg x, Real.sqrt_nonneg eps, this]
    have hE_eq : E = (eps : ℂ) * x ^ 2 + (eps : ℂ) ^ 2 + (eps : ℂ) ^ 2 * x -
        (eps : ℂ) ^ 2 * Jfn w + 2 * (eps : ℂ) * R + (eps : ℂ) ^ 2 * (1 + 12 * I) ^ 2 := by
      rw [hE_def, hy_def]
      linear_combination -hN_eq + (2 * (eps : ℂ)) * hJ_split
    have hE_bound : ‖E‖ ≤ C3 * eps ^ 2 := by
      rw [hE_eq]
      have t1 : ‖(eps : ℂ) * x ^ 2‖ ≤ eps ^ 2 := by
        simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
        nlinarith only [hx2_le, heps_pos]
      have t2 : ‖(eps : ℂ) ^ 2‖ = eps ^ 2 := by
        simp [norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
      have t3 : ‖(eps : ℂ) ^ 2 * x‖ ≤ 2 * eps ^ 2 := by
        simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
        nlinarith only [hx_le2, sq_nonneg eps]
      have t4 : ‖(eps : ℂ) ^ 2 * Jfn w‖ ≤ MJ * eps ^ 2 := by
        simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
        have := mul_le_mul_of_nonneg_left (hMJ w hw) (sq_nonneg eps)
        linarith only [this]
      have t5 : ‖2 * (eps : ℂ) * R‖ ≤ 2 * M2 * eps ^ 2 := by
        have hm : ‖2 * (eps : ℂ) * R‖ = 2 * eps * ‖R‖ := by
          simp [norm_real, Real.norm_of_nonneg heps_pos.le]
        rw [hm]
        have h1 : ‖R‖ ≤ M2 * eps := le_trans hR (mul_le_mul_of_nonneg_left hx2_le hM2_nn)
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [heps_pos] : (0 : ℝ) ≤ 2 * eps)
        linarith only [h2]
      have t6 : ‖(eps : ℂ) ^ 2 * (1 + 12 * I) ^ 2‖ ≤ 169 * eps ^ 2 := by
        simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg heps_pos.le]
        have h1 : ‖(1 + 12 * I : ℂ)‖ ^ 2 ≤ 169 := by
          nlinarith only [hnorm12, norm_nonneg (1 + 12 * I : ℂ)]
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg eps)
        linarith only [this]
      have htri := norm_add3_sub_add2_le ((eps : ℂ) * x ^ 2) ((eps : ℂ) ^ 2) ((eps : ℂ) ^ 2 * x)
        ((eps : ℂ) ^ 2 * Jfn w) (2 * (eps : ℂ) * R) ((eps : ℂ) ^ 2 * (1 + 12 * I) ^ 2)
      have hsum : eps ^ 2 + eps ^ 2 + 2 * eps ^ 2 + MJ * eps ^ 2 + 2 * M2 * eps ^ 2 + 169 * eps ^ 2 ≤
          C3 * eps ^ 2 := by
        rw [hC3_eq]
        nlinarith only [sq_nonneg eps]
      linarith only [t1, t2, t3, t4, t5, t6, htri, hsum]
    have hy2_eq : y ^ 2 = -(eps : ℂ) / 6 + E := by
      linear_combination -hE_def
    have hy2_re : y.re ^ 2 - y.im ^ 2 = -(eps / 6) + E.re := by
      have h := congr_arg Complex.re hy2_eq
      simp only [sq, mul_re, add_re, div_ofNat_re, neg_re,
        ofReal_re] at h
      linarith only [h]
    have hy2_im : 2 * y.re * y.im = E.im := by
      have h := congr_arg Complex.im hy2_eq
      simp only [sq, mul_im, add_im, div_ofNat_im, neg_im,
        ofReal_im] at h
      linarith only [h]
    have hEre : |E.re| ≤ C3 * eps ^ 2 := (abs_re_le_norm E).trans hE_bound
    have hEim : |E.im| ≤ C3 * eps ^ 2 := (abs_im_le_norm E).trans hE_bound
    have him_sq : eps / 9 ≤ y.im ^ 2 := by
      have h2 : E.re ≤ C3 * eps ^ 2 := le_trans (le_abs_self E.re) hEre
      have h3 : C3 * eps ^ 2 ≤ eps / 36 := by nlinarith only [heps_im, heps_pos]
      nlinarith only [hy2_re, h2, h3, sq_nonneg y.re]
    have him_ge : Real.sqrt eps / 3 ≤ |y.im| := by
      have hsq : (Real.sqrt eps / 3) ^ 2 ≤ |y.im| ^ 2 := by
        rw [div_pow, Real.sq_sqrt heps_pos.le, sq_abs]; norm_num; exact him_sq
      nlinarith only [hsq, Real.sqrt_nonneg eps, abs_nonneg y.im]
    have hre_lt : |y.re| < eps := by
      have hprod_abs : 2 * |y.re| * |y.im| ≤ C3 * eps ^ 2 := by
        have h1 : |2 * y.re * y.im| = 2 * |y.re| * |y.im| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [← h1, hy2_im]; exact hEim
      have hstep : 2 * |y.re| * (Real.sqrt eps / 3) ≤ C3 * eps ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_left him_ge (by positivity)) hprod_abs
      have hrt_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps_pos
      have heps_eq : eps ^ 2 = (Real.sqrt eps * eps) * Real.sqrt eps := by
        have := Real.mul_self_sqrt heps_pos.le
        nlinarith only [this]
      have hstep2 : (2 / 3) * |y.re| * Real.sqrt eps ≤ (C3 * Real.sqrt eps * eps) * Real.sqrt eps := by
        have hrhs : C3 * eps ^ 2 = (C3 * Real.sqrt eps * eps) * Real.sqrt eps := by
          rw [heps_eq]; ring
        linarith only [hstep, hrhs]
      have hstep3 : (2 / 3) * |y.re| ≤ C3 * Real.sqrt eps * eps :=
        le_of_mul_le_mul_right hstep2 hrt_pos
      nlinarith only [hstep3, heps_re, heps_pos]
    have hx_re : 0 < x.re := by
      have hxy : x.re = y.re + eps := by
        have := congr_arg Complex.re hy_def
        simp only [sub_re, mul_re, ofReal_re, ofReal_im, add_re, one_re, re_ofNat, I_re, I_im,
          Complex.add_im, one_im, im_ofNat] at this
        linarith only [this]
      have := (abs_lt.mp hre_lt).1
      linarith only [hxy, this]
    have hnorm_gt : 1 < ‖w‖ := by
      have h1 : w.re ≤ ‖w‖ := re_le_norm w
      have h2 : w.re = 1 + x.re := by rw [hw_eq]; simp
      linarith only [h1, h2, hx_re]
    linarith only [hw, hnorm_gt]

/-! ### Part 4: Blaschke model and explicit polynomial approximation -/

private lemma norm_le_of_norm_qVal_le {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖qVal z‖ ≤ R) :
    ‖z‖ ≤ sqrtC * R + 36 + 1 := by
  have h1 : ‖z ^ 3 + 36 * I‖ ≤ sqrtC * R := by
    have hq := qVal_eq z
    have hnorm : ‖qVal z‖ = ‖z ^ 3 + 36 * I‖ / sqrtC := by
      rw [hq, norm_div, norm_real, Real.norm_of_nonneg sqrtC_pos.le]
    rw [hnorm, div_le_iff₀ sqrtC_pos] at hz
    linarith
  have h3 : ‖z‖ ^ 3 ≤ sqrtC * R + 36 := by
    calc
      ‖z‖ ^ 3 = ‖z ^ 3‖ := (norm_pow z 3).symm
      _ = ‖(z ^ 3 + 36 * I) - 36 * I‖ := by ring_nf
      _ ≤ ‖z ^ 3 + 36 * I‖ + ‖(36 * I : ℂ)‖ := norm_sub_le _ _
      _ = ‖z ^ 3 + 36 * I‖ + 36 := by simp
      _ ≤ sqrtC * R + 36 := by linarith
  by_cases hle : ‖z‖ ≤ 1
  · have : 0 ≤ sqrtC * R := mul_nonneg sqrtC_pos.le hR
    linarith
  · push Not at hle
    have hpow : ‖z‖ ≤ ‖z‖ ^ 3 := by
      have hsq : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
      nlinarith
    linarith

private lemma isCompact_qLe (R : ℝ) : IsCompact {z : ℂ | ‖qVal z‖ ≤ R} := by
  have hclosed : IsClosed {z : ℂ | ‖qVal z‖ ≤ R} :=
    isClosed_le (qPoly.continuous.norm) continuous_const
  have hsub : {z : ℂ | ‖qVal z‖ ≤ R} ⊆ closedBall (0 : ℂ) (sqrtC * max R 0 + 36 + 1) := by
    intro z hz
    simp only [mem_closedBall, dist_zero_right]
    exact norm_le_of_norm_qVal_le (le_max_right R 0) (hz.trans (le_max_left R 0))
  exact (isCompact_closedBall (0 : ℂ) (sqrtC * max R 0 + 36 + 1)).of_isClosed_subset hclosed hsub

private lemma norm_mul_sub_mul_le {a a0 b b0 : ℂ} {A B e1 e2 : ℝ}
    (ha0 : ‖a0‖ ≤ A) (hb0 : ‖b0‖ ≤ B) (he1 : ‖a - a0‖ ≤ e1) (he2 : ‖b - b0‖ ≤ e2)
    (he1_nn : 0 ≤ e1) :
    ‖a * b - a0 * b0‖ ≤ e1 * (B + e2) + A * e2 := by
  have hb : ‖b‖ ≤ B + e2 := by
    calc
      ‖b‖ = ‖b0 + (b - b0)‖ := by ring_nf
      _ ≤ ‖b0‖ + ‖b - b0‖ := norm_add_le _ _
      _ ≤ B + e2 := add_le_add hb0 he2
  calc
    ‖a * b - a0 * b0‖ = ‖(a - a0) * b + a0 * (b - b0)‖ := by ring_nf
    _ ≤ ‖(a - a0) * b‖ + ‖a0 * (b - b0)‖ := norm_add_le _ _
    _ = ‖a - a0‖ * ‖b‖ + ‖a0‖ * ‖b - b0‖ := by simp
    _ ≤ e1 * (B + e2) + A * e2 := by
      exact add_le_add (mul_le_mul he1 hb (norm_nonneg _) he1_nn)
        (mul_le_mul ha0 he2 (norm_nonneg _) (le_trans (norm_nonneg _) ha0))

private lemma tendsto_pow_div_factorial_zero (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ => A ^ n / (n.factorial : ℝ)) atTop (nhds 0) := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * A)
  have hbound : ∀ k : ℕ, A ^ (N0 + k) / ((N0 + k).factorial : ℝ) ≤
      (A ^ N0 / (N0.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hden : 2 * A ≤ ((N0 + k : ℕ) : ℝ) + 1 := by
        push_cast; linarith
      have hpos : (0 : ℝ) < ((N0 + k : ℕ) : ℝ) + 1 := by positivity
      have hfac : (0 : ℝ) < ((N0 + k).factorial : ℝ) := by positivity
      have hstep : A / (((N0 + k : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc
        A ^ (N0 + k) * A / ((((N0 + k : ℕ) : ℝ) + 1) * ((N0 + k).factorial : ℝ))
          = (A ^ (N0 + k) / ((N0 + k).factorial : ℝ)) * (A / (((N0 + k : ℕ) : ℝ) + 1)) := by
            field_simp [hpos.ne', hfac.ne']
        _ ≤ ((A ^ N0 / (N0.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) * (1 / 2) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (A ^ N0 / (N0.factorial : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  rw [Metric.tendsto_atTop]
  intro eps heps
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have ht' : Tendsto (fun k : ℕ => (A ^ N0 / (N0.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
    simpa using ht.const_mul (A ^ N0 / (N0.factorial : ℝ))
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp ht') eps heps
  refine ⟨N0 + K0, fun n hn => ?_⟩
  have hkn : K0 ≤ n - N0 := by omega
  have hadd : N0 + (n - N0) = n := by omega
  have h1 := hbound (n - N0)
  rw [hadd] at h1
  have h2 := hK0 (n - N0) hkn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2 ⊢
  exact lt_of_le_of_lt h1 h2

private lemma tendsto_succ_mul_pow_zero {theta : ℝ} (ht0 : 0 < theta) (ht1 : theta < 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * theta ^ n) atTop (nhds 0) := by
  let q : ℝ := (1 + theta) / 2
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have htheta_lt_q : theta < q := by simp only [q]; linarith
  let s : ℝ := q / theta - 1
  have hs_pos : 0 < s := by
    have : 1 < q / theta := by rw [one_lt_div ht0]; exact htheta_lt_q
    simp only [s]; linarith
  have hbound : ∀ n : ℕ, ((n : ℝ) + 1) * theta ^ n ≤ (1 + s⁻¹) * q ^ n := by
    intro n
    have h1 : 1 + (n : ℝ) * s ≤ (1 + s) ^ n := one_add_mul_le_pow (by linarith) n
    have h1s : 1 + s = q / theta := by simp only [s]; ring
    rw [h1s, div_pow] at h1
    have h2 : (1 + (n : ℝ) * s) * theta ^ n ≤ q ^ n := by
      have htp : 0 < theta ^ n := pow_pos ht0 n
      have := mul_le_mul_of_nonneg_right h1 htp.le
      rwa [div_mul_cancel₀ _ htp.ne'] at this
    have hn_le : (n : ℝ) * theta ^ n ≤ s⁻¹ * q ^ n := by
      have h3 : (n : ℝ) * s * theta ^ n ≤ q ^ n := by
        have : 0 ≤ theta ^ n := pow_nonneg ht0.le n
        nlinarith only [h2, this]
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hs_pos.le)
      have hl : s⁻¹ * ((n : ℝ) * s * theta ^ n) = (n : ℝ) * theta ^ n := by
        field_simp [hs_pos.ne']
      rwa [hl] at h4
    have hth_le : theta ^ n ≤ q ^ n := pow_le_pow_left₀ ht0.le htheta_lt_q.le n
    linarith only [hn_le, hth_le]
  have htq : Tendsto (fun n : ℕ => (1 + s⁻¹) * q ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (1 + s⁻¹)
  exact squeeze_zero (fun n => by positivity) hbound htq

private lemma norm_exp_sub_exp_le {R : ℝ} {z w : ℂ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖exp z - exp w‖ ≤ Real.exp R * ‖z - w‖ := by
  have hbound : ∀ u ∈ closedBall (0 : ℂ) R, ‖exp u‖ ≤ Real.exp R := by
    intro u hu
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    have hu' : ‖u‖ ≤ R := by simpa using hu
    exact (re_le_norm u).trans hu'
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt)
    hbound (convex_closedBall (0 : ℂ) R) (by simpa using hw) (by simpa using hz)

private noncomputable def Br (r : ℝ) (w : ℂ) : ℂ :=
  (w - (r : ℂ)) / (1 - (r : ℂ) * w)

private noncomputable def BrDeriv (r : ℝ) (w : ℂ) : ℂ :=
  (1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * w) ^ 2

private lemma one_sub_r_mul_ne_zero {r : ℝ} (hr0 : 0 ≤ r) {w : ℂ} (hrw : r * ‖w‖ < 1) :
    1 - (r : ℂ) * w ≠ 0 := by
  intro h
  have h1 : (r : ℂ) * w = 1 := by linear_combination -h
  have h2 := congr_arg norm h1
  simp only [norm_mul, norm_real, Real.norm_of_nonneg hr0, norm_one] at h2
  linarith

private lemma norm_one_sub_r_mul_ge {r : ℝ} (hr0 : 0 ≤ r) (w : ℂ) :
    1 - r * ‖w‖ ≤ ‖1 - (r : ℂ) * w‖ := by
  have h1 : ‖(1 : ℂ)‖ - ‖(r : ℂ) * w‖ ≤ ‖(1 : ℂ) - (r : ℂ) * w‖ := norm_sub_norm_le 1 ((r : ℂ) * w)
  simp only [norm_one, norm_mul, norm_real, Real.norm_of_nonneg hr0] at h1
  exact h1

private lemma normSq_Br_sub (r : ℝ) (w : ℂ) :
    normSq (1 - (r : ℂ) * w) - normSq (w - (r : ℂ)) =
      (1 - r ^ 2) * (1 - normSq w) := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im,
    one_re, one_im, ofReal_re, ofReal_im]
  ring

private lemma norm_Br_eq_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖Br r w‖ = 1 := by
  have hden : 1 - (r : ℂ) * w ≠ 0 := one_sub_r_mul_ne_zero hr0 (by rw [hw, mul_one]; exact hr1)
  have hsq : normSq (w - (r : ℂ)) = normSq (1 - (r : ℂ) * w) := by
    have hsub := normSq_Br_sub r w
    have hnw : normSq w = 1 := by rw [← Complex.sq_norm, hw]; norm_num
    rw [hnw] at hsub
    linarith
  have hnorm : ‖w - (r : ℂ)‖ = ‖1 - (r : ℂ) * w‖ := by
    have h2 : ‖w - (r : ℂ)‖ ^ 2 = ‖1 - (r : ℂ) * w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, hsq]
    nlinarith [norm_nonneg (w - (r : ℂ)), norm_nonneg (1 - (r : ℂ) * w)]
  rw [Br, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hden)]

private lemma norm_Br_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖Br r w‖ < 1 := by
  have hden : 1 - (r : ℂ) * w ≠ 0 := one_sub_r_mul_ne_zero hr0 (by nlinarith [norm_nonneg w])
  have hsub := normSq_Br_sub r w
  have hnw : normSq w < 1 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hlt : ‖w - (r : ℂ)‖ ^ 2 < ‖1 - (r : ℂ) * w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    nlinarith
  have hnorm : ‖w - (r : ℂ)‖ < ‖1 - (r : ℂ) * w‖ := by
    nlinarith [norm_nonneg (w - (r : ℂ)), norm_nonneg (1 - (r : ℂ) * w)]
  rw [Br, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  exact hnorm

private lemma Br_ne_zero_of_norm_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ < r) :
    Br r w ≠ 0 := by
  have hden : 1 - (r : ℂ) * w ≠ 0 := one_sub_r_mul_ne_zero hr0 (by nlinarith [norm_nonneg w])
  have hnum : w - (r : ℂ) ≠ 0 := by
    intro h
    have h1 : w = (r : ℂ) := sub_eq_zero.mp h
    rw [h1, norm_real, Real.norm_of_nonneg hr0] at hw
    exact lt_irrefl r hw
  exact div_ne_zero hnum hden

private lemma hasDerivAt_Br {r : ℝ} {w : ℂ} (hden : 1 - (r : ℂ) * w ≠ 0) :
    HasDerivAt (Br r) (BrDeriv r w) w := by
  have h1 : HasDerivAt (fun t : ℂ => t - (r : ℂ)) 1 w := (hasDerivAt_id w).sub_const (r : ℂ)
  have h2 : HasDerivAt (fun t : ℂ => 1 - (r : ℂ) * t) (-(r : ℂ)) w := by
    simpa using ((hasDerivAt_id w).const_mul (r : ℂ)).const_sub 1
  have hdiv := h1.div h2 hden
  have hval : (1 * (1 - (r : ℂ) * w) - (w - (r : ℂ)) * -(r : ℂ)) / (1 - (r : ℂ) * w) ^ 2 =
      BrDeriv r w := by
    rw [BrDeriv]; ring
  rw [hval] at hdiv
  exact hdiv

private lemma Br_sub_Br {r : ℝ} {w1 w2 : ℂ}
    (h1 : 1 - (r : ℂ) * w1 ≠ 0) (h2 : 1 - (r : ℂ) * w2 ≠ 0) :
    Br r w1 - Br r w2 = (1 - (r : ℂ) ^ 2) * (w1 - w2) / ((1 - (r : ℂ) * w1) * (1 - (r : ℂ) * w2)) := by
  rw [Br, Br, div_sub_div _ _ h1 h2]
  congr 1
  ring

private lemma BrDeriv_sub_BrDeriv {r : ℝ} {w1 w2 : ℂ}
    (h1 : 1 - (r : ℂ) * w1 ≠ 0) (h2 : 1 - (r : ℂ) * w2 ≠ 0) :
    BrDeriv r w1 - BrDeriv r w2 =
      (1 - (r : ℂ) ^ 2) * (r : ℂ) * (2 - (r : ℂ) * (w1 + w2)) * (w1 - w2) /
        ((1 - (r : ℂ) * w1) ^ 2 * (1 - (r : ℂ) * w2) ^ 2) := by
  rw [BrDeriv, BrDeriv, div_sub_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)]
  congr 1
  ring

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (evalRingHom x) f s

private noncomputable def logPoly (M : ℕ) : ℂ[X] :=
  ∑ k ∈ range M,
    C (((-1 : ℂ) ^ k) / ((k + 1 : ℕ) : ℂ)) * X ^ (k + 1)

private lemma logPoly_eval_zero (M : ℕ) : (logPoly M).eval 0 = 0 := by
  rw [logPoly, eval_finset_sum_poly]
  simp

private lemma logPoly_deriv_eval (M : ℕ) {u : ℂ} (hu : 1 + u ≠ 0) :
    (logPoly M).derivative.eval u = (1 - (-u) ^ M) / (1 + u) := by
  have hderiv : (logPoly M).derivative.eval u = ∑ k ∈ range M, (-u) ^ k := by
    rw [logPoly, derivative_sum, eval_finset_sum_poly]
    refine sum_congr rfl fun k _ => ?_
    simp only [derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, eval_mul, eval_C,
      eval_pow, eval_X]
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    calc
      (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) * u ^ k)
        = (-1 : ℂ) ^ k * u ^ k := by field_simp [hk]
      _ = (-u) ^ k := by rw [← mul_pow]; ring_nf
  rw [hderiv]
  have hne : -u ≠ 1 := by
    intro h; apply hu; linear_combination -h
  rw [geom_sum_eq hne]
  have hden : -u - 1 = -(1 + u) := by ring
  rw [hden]
  field_simp [hu]
  ring

private lemma logPoly_deriv_err (M : ℕ) {u : ℂ} (hu : ‖u‖ ≤ rhoV) :
    ‖(logPoly M).derivative.eval u - (1 + u)⁻¹‖ ≤ rhoV ^ M / (1 - rhoV) := by
  have hu_lt : ‖u‖ < 1 := lt_of_le_of_lt hu rhoV_lt_one
  have h1u : 1 + u ≠ 0 := by
    intro h
    have := re_pos_of_norm_lt_one hu_lt
    rw [h, zero_re] at this
    exact lt_irrefl 0 this
  have hdiff : (logPoly M).derivative.eval u - (1 + u)⁻¹ = -((-u) ^ M) / (1 + u) := by
    rw [logPoly_deriv_eval M h1u]
    field_simp [h1u]
    ring
  rw [hdiff, norm_div, norm_neg, norm_pow, norm_neg]
  have hden_ge : 1 - rhoV ≤ ‖1 + u‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖-u‖ ≤ ‖(1 : ℂ) - (-u)‖ := norm_sub_norm_le 1 (-u)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at h1
    linarith
  have h1r : 0 < 1 - rhoV := by linarith [rhoV_lt_one]
  exact div_le_div₀ (pow_nonneg rhoV_pos.le M) (pow_le_pow_left₀ (norm_nonneg u) hu M) h1r hden_ge

private lemma logPoly_val_err (M : ℕ) {u : ℂ} (hu : ‖u‖ ≤ rhoV) :
    ‖(logPoly M).eval u - log (1 + u)‖ ≤ rhoV ^ (M + 1) / (1 - rhoV) := by
  let g : ℂ → ℂ := fun t => (logPoly M).eval t - log (1 + t)
  have hg_deriv : ∀ t ∈ closedBall (0 : ℂ) rhoV,
      HasDerivWithinAt g ((logPoly M).derivative.eval t - (1 + t)⁻¹) (closedBall (0 : ℂ) rhoV) t := by
    intro t ht
    have ht_le : ‖t‖ ≤ rhoV := by simpa using ht
    have hre : 0 < (1 + t).re := re_pos_of_norm_lt_one (lt_of_le_of_lt ht_le rhoV_lt_one)
    have h1 : HasDerivAt (fun s : ℂ => (logPoly M).eval s) ((logPoly M).derivative.eval t) t :=
      (logPoly M).hasDerivAt t
    have h2 : HasDerivAt (fun s : ℂ => log (1 + s)) ((1 + t)⁻¹) t := by
      have hadd : HasDerivAt (fun s : ℂ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hc := HasDerivAt.comp t (hasDerivAt_log (Or.inl hre)) hadd
      simpa only [Function.comp_def, mul_one] using hc
    exact (h1.sub h2).hasDerivWithinAt
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv (fun t ht => logPoly_deriv_err M (by simpa using ht))
    (convex_closedBall (0 : ℂ) rhoV) (mem_closedBall_self rhoV_pos.le) (by simpa using hu)
  have hg0 : g 0 = 0 := by simp [g, logPoly_eval_zero]
  rw [hg0, sub_zero, sub_zero] at hbound
  have h1r : 0 < 1 - rhoV := by linarith [rhoV_lt_one]
  calc
    ‖(logPoly M).eval u - log (1 + u)‖
      ≤ (rhoV ^ M / (1 - rhoV)) * ‖u‖ := hbound
    _ ≤ (rhoV ^ M / (1 - rhoV)) * rhoV :=
        mul_le_mul_of_nonneg_left hu (div_nonneg (pow_nonneg rhoV_pos.le M) h1r.le)
    _ = rhoV ^ (M + 1) / (1 - rhoV) := by rw [pow_succ]; ring

private noncomputable def expPoly (J : ℕ) : ℂ[X] :=
  ∑ j ∈ range J, C (((j.factorial : ℂ))⁻¹) * X ^ j

private lemma expPoly_eval (J : ℕ) (z : ℂ) :
    (expPoly J).eval z = ∑ j ∈ range J, z ^ j / (j.factorial : ℂ) := by
  rw [expPoly, eval_finset_sum_poly]
  refine sum_congr rfl fun j _ => ?_
  simp [div_eq_inv_mul]

private lemma expPoly_derivative (J : ℕ) : (expPoly (J + 1)).derivative = expPoly J := by
  rw [expPoly, sum_range_succ', derivative_add, derivative_sum]
  have hzero : (C (((Nat.factorial 0 : ℂ))⁻¹) * X ^ 0).derivative = 0 := by
    simp
  rw [hzero, add_zero, expPoly]
  refine sum_congr rfl fun j _ => ?_
  simp only [derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, Nat.add_sub_cancel]
  rw [← mul_assoc, ← C_mul]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj1, hjf]

private lemma expPoly_err {R : ℝ} {J : ℕ} (hJ : 2 * R ≤ (J.succ : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(expPoly J).eval z - exp z‖ ≤ R ^ J / (J.factorial : ℝ) * 2 := by
  have hcond : ‖z‖ / (J.succ : ℝ) ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < (J.succ : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hb := exp_bound' hcond
  rw [← expPoly_eval J z, norm_sub_rev] at hb
  have hpow : ‖z‖ ^ J / (J.factorial : ℝ) * 2 ≤ R ^ J / (J.factorial : ℝ) * 2 := by
    gcongr
  exact hb.trans hpow

private noncomputable def Lfn (z : ℂ) : ℂ :=
  -(1 / 3 : ℂ) * log (1 + vVal z)

private noncomputable def Lderiv (z : ℂ) : ℂ :=
  -(1 / 3 : ℂ) * (1 + vVal z)⁻¹ * vPoly.derivative.eval z

private lemma Wderiv_eq_product {z : ℂ} (hz : ‖qVal z‖ ≤ 1) :
    Wderiv z = betaC * exp (Lfn z) + betaC * z * (exp (Lfn z) * Lderiv z) := by
  have hre : 0 < (1 + vVal z).re := one_add_vVal_re_pos hz
  have hv : HasDerivAt (fun t : ℂ => 1 + vVal t) (vPoly.derivative.eval z) z := by
    have h0 := (vPoly.hasDerivAt z).const_add 1
    simpa [vVal] using h0
  have hL : HasDerivAt Lfn (Lderiv z) z := by
    have h1 := HasDerivAt.comp z (hasDerivAt_log (Or.inl hre)) hv
    have h2 := h1.const_mul (-(1 / 3 : ℂ))
    have hval : -(1 / 3 : ℂ) * ((1 + vVal z)⁻¹ * vPoly.derivative.eval z) = Lderiv z := by
      rw [Lderiv]; ring
    rw [hval] at h2
    exact h2
  have hexp : HasDerivAt (fun t : ℂ => exp (Lfn t)) (exp (Lfn z) * Lderiv z) z :=
    HasDerivAt.comp z (hasDerivAt_exp (Lfn z)) hL
  have hW : HasDerivAt Wfn
      ((betaC * 1) * exp (Lfn z) + (betaC * z) * (exp (Lfn z) * Lderiv z)) z :=
    ((hasDerivAt_id z).const_mul betaC).mul hexp
  have heq := (hasDerivAt_Wfn hz).unique hW
  rw [heq]; ring

private noncomputable def LPoly (M : ℕ) : ℂ[X] :=
  C (-(1 / 3 : ℂ)) * (logPoly M).comp vPoly

private noncomputable def EPoly (J M : ℕ) : ℂ[X] :=
  (expPoly (J + 1)).comp (LPoly M)

private noncomputable def WPoly (J M : ℕ) : ℂ[X] :=
  C betaC * X * EPoly J M

private lemma approx_Wfn {delta : ℝ} (hd : 0 < delta) :
    ∃ Wp : ℂ[X], ∀ z : ℂ, ‖qVal z‖ ≤ 1 →
      ‖Wp.eval z - Wfn z‖ ≤ delta ∧ ‖Wp.derivative.eval z - Wderiv z‖ ≤ delta := by
  have hK : IsCompact {z : ℂ | ‖qVal z‖ ≤ 1} := isCompact_qLe 1
  have hcont_L : ContinuousOn Lfn {z : ℂ | ‖qVal z‖ ≤ 1} := by
    intro z hz
    have hre : 0 < (1 + vVal z).re := one_add_vVal_re_pos hz
    have h1 : ContinuousAt (fun t : ℂ => 1 + vVal t) z := by
      unfold vVal; fun_prop
    have h2 : ContinuousAt (fun t : ℂ => log (1 + vVal t)) z :=
      ContinuousAt.comp (g := log) (f := fun t : ℂ => 1 + vVal t)
        (hasDerivAt_log (Or.inl hre)).continuousAt h1
    exact (h2.const_mul (-(1 / 3 : ℂ))).continuousWithinAt
  obtain ⟨RL0, hRL0⟩ := hK.exists_bound_of_continuousOn hcont_L
  set RL : ℝ := max RL0 0
  have hRL_nn : 0 ≤ RL := le_max_right _ _
  have hRL : ∀ z : ℂ, ‖qVal z‖ ≤ 1 → ‖Lfn z‖ ≤ RL :=
    fun z hz => (hRL0 z hz).trans (le_max_left _ _)
  obtain ⟨Mv0, hMv0⟩ := hK.exists_bound_of_continuousOn vPoly.derivative.continuous.continuousOn
  set Mv : ℝ := max Mv0 0
  have hMv_nn : 0 ≤ Mv := le_max_right _ _
  have hMv : ∀ z : ℂ, ‖qVal z‖ ≤ 1 → ‖vPoly.derivative.eval z‖ ≤ Mv :=
    fun z hz => (hMv0 z hz).trans (le_max_left _ _)
  have hcont_Ld : ContinuousOn Lderiv {z : ℂ | ‖qVal z‖ ≤ 1} := by
    intro z hz
    have hre : 0 < (1 + vVal z).re := one_add_vVal_re_pos hz
    have hvz : 1 + vVal z ≠ 0 := by
      intro h; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have h1 : ContinuousAt (fun t : ℂ => 1 + vVal t) z := by unfold vVal; fun_prop
    have h2 : ContinuousAt (fun t : ℂ => (1 + vVal t)⁻¹) z := h1.inv₀ hvz
    have h3 : ContinuousAt (fun t : ℂ => vPoly.derivative.eval t) z :=
      vPoly.derivative.continuous.continuousAt
    exact ((h2.const_mul (-(1 / 3 : ℂ))).mul h3).continuousWithinAt
  obtain ⟨MLd0, hMLd0⟩ := hK.exists_bound_of_continuousOn hcont_Ld
  set MLd : ℝ := max MLd0 0
  have hMLd_nn : 0 ≤ MLd := le_max_right _ _
  have hMLd : ∀ z : ℂ, ‖qVal z‖ ≤ 1 → ‖Lderiv z‖ ≤ MLd :=
    fun z hz => (hMLd0 z hz).trans (le_max_left _ _)
  set RE : ℝ := RL + rhoV / (1 - rhoV)
  have h1r : 0 < 1 - rhoV := by linarith [rhoV_lt_one]
  have hRE_nn : 0 ≤ RE := add_nonneg hRL_nn (div_nonneg rhoV_pos.le h1r.le)
  set Rz : ℝ := sqrtC + 37
  have hRz_pos : 0 < Rz := by linarith [sqrtC_pos]
  have hRz : ∀ z : ℂ, ‖qVal z‖ ≤ 1 → ‖z‖ ≤ Rz := by
    intro z hz
    have := norm_le_of_norm_qVal_le (by norm_num : (0 : ℝ) ≤ 1) hz
    linarith [show Rz = sqrtC * 1 + 36 + 1 by simp only [Rz]; ring]
  set ME : ℝ := Real.exp RE
  have hME_pos : 0 < ME := Real.exp_pos RE
  set B : ℝ := ‖betaC‖ + 1
  have hB_pos : 0 < B := by positivity
  set eta : ℝ := min 1 (delta / (B * (1 + Rz * (ME + MLd + 2))))
  have heta_pos : 0 < eta := by
    refine lt_min (by norm_num) ?_
    have hden : 0 < B * (1 + Rz * (ME + MLd + 2)) := by positivity
    exact div_pos hd hden
  have heta_le1 : eta ≤ 1 := min_le_left _ _
  have hpow_lim : Tendsto (fun M : ℕ => rhoV ^ M) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one rhoV_pos.le rhoV_lt_one
  have hM1 : ∀ᶠ M : ℕ in atTop, ME * (rhoV ^ (M + 1) / (1 - rhoV)) ≤ eta / 2 := by
    have ht : Tendsto (fun M : ℕ => ME * (rhoV ^ M * rhoV / (1 - rhoV))) atTop (nhds 0) := by
      have h1 := (hpow_lim.mul_const rhoV).div_const (1 - rhoV)
      simpa using h1.const_mul ME
    filter_upwards [(tendsto_order.mp ht).2 (eta / 2) (by positivity)] with M hM
    simpa [pow_succ] using hM.le
  have hM2 : ∀ᶠ M : ℕ in atTop, Mv * (rhoV ^ M / (1 - rhoV)) ≤ eta := by
    have ht : Tendsto (fun M : ℕ => Mv * (rhoV ^ M / (1 - rhoV))) atTop (nhds 0) := by
      simpa using (hpow_lim.div_const (1 - rhoV)).const_mul Mv
    filter_upwards [(tendsto_order.mp ht).2 eta heta_pos] with M hM
    exact hM.le
  obtain ⟨M, hM_val, hM_der⟩ := (hM1.and hM2).exists
  have hfac_lim := tendsto_pow_div_factorial_zero RE hRE_nn
  have hJ1 : ∀ᶠ J : ℕ in atTop, 2 * RE ≤ (J.succ : ℝ) := by
    obtain ⟨J0, hJ0⟩ := exists_nat_gt (2 * RE)
    filter_upwards [eventually_ge_atTop J0] with J hJ
    have : (J0 : ℝ) ≤ (J.succ : ℝ) := by exact_mod_cast (show J0 ≤ J.succ by omega)
    linarith
  have hJ2 : ∀ᶠ J : ℕ in atTop, RE ^ J / (J.factorial : ℝ) * 2 ≤ eta / 2 := by
    have ht : Tendsto (fun J : ℕ => RE ^ J / (J.factorial : ℝ) * 2) atTop (nhds 0) := by
      simpa using hfac_lim.mul_const 2
    filter_upwards [(tendsto_order.mp ht).2 (eta / 2) (by positivity)] with J hJ
    exact hJ.le
  have hJ3 : ∀ᶠ J : ℕ in atTop, RE ^ (J + 1) / ((J + 1).factorial : ℝ) * 2 ≤ eta / 2 := by
    have ht : Tendsto (fun J : ℕ => RE ^ (J + 1) / ((J + 1).factorial : ℝ) * 2) atTop (nhds 0) := by
      have hshift := (hfac_lim.comp (tendsto_add_atTop_nat 1)).mul_const 2
      simpa [Function.comp] using hshift
    filter_upwards [(tendsto_order.mp ht).2 (eta / 2) (by positivity)] with J hJ
    exact hJ.le
  obtain ⟨J, ⟨hJ_size, hJ_e0⟩, hJ_e1⟩ := ((hJ1.and hJ2).and hJ3).exists
  refine ⟨WPoly J M, fun z hz => ?_⟩
  have hv_le : ‖vVal z‖ ≤ rhoV := by
    rw [norm_vVal]
    calc rhoV * ‖qVal z‖ ≤ rhoV * 1 := mul_le_mul_of_nonneg_left hz rhoV_pos.le
    _ = rhoV := mul_one rhoV
  have hL_err : ‖(LPoly M).eval z - Lfn z‖ ≤ rhoV ^ (M + 1) / (1 - rhoV) := by
    have heq : (LPoly M).eval z - Lfn z =
        -(1 / 3 : ℂ) * ((logPoly M).eval (vVal z) - log (1 + vVal z)) := by
      simp only [LPoly, Lfn, eval_mul, eval_C, eval_comp, vVal]
      ring
    rw [heq, norm_mul]
    have hthird : ‖(-(1 / 3 : ℂ))‖ ≤ 1 := by norm_num
    have hlog := logPoly_val_err M hv_le
    calc
      ‖(-(1 / 3 : ℂ))‖ * ‖(logPoly M).eval (vVal z) - log (1 + vVal z)‖
        ≤ 1 * (rhoV ^ (M + 1) / (1 - rhoV)) :=
          mul_le_mul hthird hlog (norm_nonneg _) (by norm_num)
      _ = rhoV ^ (M + 1) / (1 - rhoV) := one_mul _
  have hL_norm : ‖(LPoly M).eval z‖ ≤ RE := by
    have hrpow : rhoV ^ (M + 1) ≤ rhoV := by
      rw [pow_succ']
      have : rhoV ^ M ≤ 1 := pow_le_one₀ rhoV_pos.le rhoV_lt_one.le
      nlinarith [rhoV_pos]
    calc
      ‖(LPoly M).eval z‖ = ‖Lfn z + ((LPoly M).eval z - Lfn z)‖ := by ring_nf
      _ ≤ ‖Lfn z‖ + ‖(LPoly M).eval z - Lfn z‖ := norm_add_le _ _
      _ ≤ RL + rhoV ^ (M + 1) / (1 - rhoV) := add_le_add (hRL z hz) hL_err
      _ ≤ RL + rhoV / (1 - rhoV) := by
          gcongr
  have hLfn_norm : ‖Lfn z‖ ≤ RE := by
    have : 0 ≤ rhoV / (1 - rhoV) := div_nonneg rhoV_pos.le h1r.le
    linarith [hRL z hz]
  have hexp_lip : ‖exp ((LPoly M).eval z) - exp (Lfn z)‖ ≤ eta / 2 := by
    calc
      ‖exp ((LPoly M).eval z) - exp (Lfn z)‖
        ≤ ME * ‖(LPoly M).eval z - Lfn z‖ := norm_exp_sub_exp_le hL_norm hLfn_norm
      _ ≤ ME * (rhoV ^ (M + 1) / (1 - rhoV)) := mul_le_mul_of_nonneg_left hL_err hME_pos.le
      _ ≤ eta / 2 := hM_val
  have hE1_err : ‖(EPoly J M).eval z - exp (Lfn z)‖ ≤ eta := by
    have h1 : ‖(expPoly (J + 1)).eval ((LPoly M).eval z) - exp ((LPoly M).eval z)‖ ≤
        eta / 2 := by
      have hJs : 2 * RE ≤ ((J + 1).succ : ℝ) := by
        have : (J.succ : ℝ) ≤ ((J + 1).succ : ℝ) := by exact_mod_cast (Nat.le_succ _)
        linarith
      exact (expPoly_err hJs hL_norm).trans hJ_e1
    calc
      ‖(EPoly J M).eval z - exp (Lfn z)‖
        = ‖((expPoly (J + 1)).eval ((LPoly M).eval z) - exp ((LPoly M).eval z)) +
            (exp ((LPoly M).eval z) - exp (Lfn z))‖ := by
          simp only [EPoly, eval_comp]; ring_nf
      _ ≤ ‖(expPoly (J + 1)).eval ((LPoly M).eval z) - exp ((LPoly M).eval z)‖ +
            ‖exp ((LPoly M).eval z) - exp (Lfn z)‖ := norm_add_le _ _
      _ ≤ eta / 2 + eta / 2 := add_le_add h1 hexp_lip
      _ = eta := by ring
  have hE0_err : ‖(expPoly J).eval ((LPoly M).eval z) - exp (Lfn z)‖ ≤ eta := by
    have h1 : ‖(expPoly J).eval ((LPoly M).eval z) - exp ((LPoly M).eval z)‖ ≤ eta / 2 :=
      (expPoly_err hJ_size hL_norm).trans hJ_e0
    calc
      ‖(expPoly J).eval ((LPoly M).eval z) - exp (Lfn z)‖
        = ‖((expPoly J).eval ((LPoly M).eval z) - exp ((LPoly M).eval z)) +
            (exp ((LPoly M).eval z) - exp (Lfn z))‖ := by ring_nf
      _ ≤ ‖(expPoly J).eval ((LPoly M).eval z) - exp ((LPoly M).eval z)‖ +
            ‖exp ((LPoly M).eval z) - exp (Lfn z)‖ := norm_add_le _ _
      _ ≤ eta / 2 + eta / 2 := add_le_add h1 hexp_lip
      _ = eta := by ring
  have hLd_err : ‖(LPoly M).derivative.eval z - Lderiv z‖ ≤ eta := by
    have heq : (LPoly M).derivative.eval z - Lderiv z =
        -(1 / 3 : ℂ) * vPoly.derivative.eval z *
          ((logPoly M).derivative.eval (vVal z) - (1 + vVal z)⁻¹) := by
      simp only [LPoly, Lderiv, derivative_mul, derivative_C, zero_mul,
        zero_add, derivative_comp, eval_mul, eval_C,
        eval_comp, vVal]
      ring
    rw [heq, norm_mul, norm_mul]
    have hthird : ‖(-(1 / 3 : ℂ))‖ ≤ 1 := by norm_num
    have h1 : ‖(-(1 / 3 : ℂ))‖ * ‖vPoly.derivative.eval z‖ ≤ Mv := by
      calc ‖(-(1 / 3 : ℂ))‖ * ‖vPoly.derivative.eval z‖ ≤ 1 * Mv :=
        mul_le_mul hthird (hMv z hz) (norm_nonneg _) (by norm_num)
      _ = Mv := one_mul Mv
    have h2 := logPoly_deriv_err M hv_le
    calc
      ‖(-(1 / 3 : ℂ))‖ * ‖vPoly.derivative.eval z‖ *
          ‖(logPoly M).derivative.eval (vVal z) - (1 + vVal z)⁻¹‖
        ≤ Mv * (rhoV ^ M / (1 - rhoV)) := mul_le_mul h1 h2 (norm_nonneg _) hMv_nn
      _ ≤ eta := hM_der
  have hExp_bd : ‖exp (Lfn z)‖ ≤ ME := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans hLfn_norm)
  have hEd_err : ‖(EPoly J M).derivative.eval z - exp (Lfn z) * Lderiv z‖ ≤
      eta * (ME + MLd + 1) := by
    have heq : (EPoly J M).derivative.eval z =
        (expPoly J).eval ((LPoly M).eval z) * (LPoly M).derivative.eval z := by
      simp only [EPoly, derivative_comp, expPoly_derivative, eval_mul,
        eval_comp]
      ring
    rw [heq]
    have hmul := norm_mul_sub_mul_le hExp_bd (hMLd z hz) hE0_err hLd_err heta_pos.le
    nlinarith only [hmul, heta_pos, heta_le1]
  have hcoeff_bd : B * (1 + Rz * (ME + MLd + 2)) * eta ≤ delta := by
    have h1 : eta ≤ delta / (B * (1 + Rz * (ME + MLd + 2))) := min_le_right _ _
    have hden : 0 < B * (1 + Rz * (ME + MLd + 2)) := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith only [h2]
  constructor
  · have hweq : (WPoly J M).eval z - Wfn z =
        betaC * z * ((EPoly J M).eval z - exp (Lfn z)) := by
      simp only [WPoly, Wfn, Lfn, eval_mul, eval_C, eval_X]
      ring
    rw [hweq, norm_mul, norm_mul]
    have hbz : ‖betaC‖ * ‖z‖ ≤ B * Rz :=
      mul_le_mul (by linarith only [norm_nonneg betaC] : ‖betaC‖ ≤ B) (hRz z hz) (norm_nonneg _) hB_pos.le
    have hstep : ‖betaC‖ * ‖z‖ * ‖(EPoly J M).eval z - exp (Lfn z)‖ ≤ B * Rz * eta :=
      mul_le_mul hbz hE1_err (norm_nonneg _) (by positivity)
    have hcomp : B * Rz * eta ≤ B * (1 + Rz * (ME + MLd + 2)) * eta := by
      have h1 : Rz ≤ 1 + Rz * (ME + MLd + 2) := by nlinarith only [hRz_pos, hME_pos, hMLd_nn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hB_pos.le) heta_pos.le
    linarith only [hstep, hcomp, hcoeff_bd]
  · have hwdeq : (WPoly J M).derivative.eval z - Wderiv z =
        betaC * ((EPoly J M).eval z - exp (Lfn z)) +
          betaC * z * ((EPoly J M).derivative.eval z - exp (Lfn z) * Lderiv z) := by
      rw [Wderiv_eq_product hz]
      simp only [WPoly, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X, mul_one, eval_add, eval_mul,
        eval_C, eval_X]
      ring
    rw [hwdeq]
    have htri := norm_add_le (betaC * ((EPoly J M).eval z - exp (Lfn z)))
      (betaC * z * ((EPoly J M).derivative.eval z - exp (Lfn z) * Lderiv z))
    have ht1 : ‖betaC * ((EPoly J M).eval z - exp (Lfn z))‖ ≤ B * eta := by
      rw [norm_mul]
      exact mul_le_mul (by linarith only [norm_nonneg betaC]) hE1_err (norm_nonneg _) hB_pos.le
    have ht2 : ‖betaC * z * ((EPoly J M).derivative.eval z - exp (Lfn z) * Lderiv z)‖ ≤
        B * Rz * (eta * (ME + MLd + 1)) := by
      rw [norm_mul, norm_mul]
      have hbz : ‖betaC‖ * ‖z‖ ≤ B * Rz :=
        mul_le_mul (by linarith only [norm_nonneg betaC]) (hRz z hz) (norm_nonneg _) hB_pos.le
      exact mul_le_mul hbz hEd_err (norm_nonneg _) (by positivity)
    have hcomp : B * eta + B * Rz * (eta * (ME + MLd + 1)) ≤ B * (1 + Rz * (ME + MLd + 2)) * eta := by
      have h1 : 1 + Rz * (ME + MLd + 1) ≤ 1 + Rz * (ME + MLd + 2) := by nlinarith only [hRz_pos]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hB_pos.le) heta_pos.le
      have heq : B * eta + B * Rz * (eta * (ME + MLd + 1)) = B * (1 + Rz * (ME + MLd + 1)) * eta := by
        ring
      linarith only [h2, heq]
    linarith only [htri, ht1, ht2, hcomp, hcoeff_bd]

private noncomputable def BPoly (r : ℝ) (K : ℕ) : ℂ[X] :=
  C (-(r : ℂ)) +
    C (1 - (r : ℂ) ^ 2) * X *
      ∑ k ∈ range K, C ((r : ℂ) ^ k) * X ^ k

private lemma BPoly_eval_sub_Br (r : ℝ) (K : ℕ) {w : ℂ} (hden : 1 - (r : ℂ) * w ≠ 0) :
    (BPoly r K).eval w - Br r w =
      -(1 - (r : ℂ) ^ 2) * (r : ℂ) ^ K * w ^ (K + 1) / (1 - (r : ℂ) * w) := by
  have hsum : (∑ k ∈ range K, C ((r : ℂ) ^ k) * X ^ k).eval w =
      (1 - ((r : ℂ) * w) ^ K) / (1 - (r : ℂ) * w) := by
    rw [eval_finset_sum_poly]
    have hcongr : ∑ k ∈ range K, (C ((r : ℂ) ^ k) * X ^ k).eval w =
        ∑ k ∈ range K, ((r : ℂ) * w) ^ k := by
      refine sum_congr rfl fun k _ => ?_
      simp [mul_pow]
    rw [hcongr]
    have hne : (r : ℂ) * w ≠ 1 := by
      intro h; apply hden; linear_combination -h
    rw [geom_sum_eq hne]
    have h1 : (r : ℂ) * w - 1 = -(1 - (r : ℂ) * w) := by ring
    rw [h1]
    field_simp [hden]
    ring
  simp only [BPoly, Br, eval_add, eval_mul, eval_C,
    eval_X, hsum]
  rw [mul_pow, pow_succ]
  field_simp [hden]
  ring

private lemma BPoly_deriv_sub_BrDeriv {r : ℝ} (hr0 : 0 < r) (K : ℕ) {w : ℂ}
    (hw : ‖w‖ < r⁻¹) :
    (BPoly r K).derivative.eval w - BrDeriv r w =
      -(1 - (r : ℂ) ^ 2) * (r : ℂ) ^ K *
        (((K + 1 : ℕ) : ℂ) * w ^ K * (1 - (r : ℂ) * w) + (r : ℂ) * w ^ (K + 1)) /
        (1 - (r : ℂ) * w) ^ 2 := by
  have hrw : r * ‖w‖ < 1 := by
    have := mul_lt_mul_of_pos_left hw hr0
    rwa [mul_inv_cancel₀ hr0.ne'] at this
  have hden : 1 - (r : ℂ) * w ≠ 0 := one_sub_r_mul_ne_zero hr0.le hrw
  let rem : ℂ → ℂ := fun t =>
    -(1 - (r : ℂ) ^ 2) * (r : ℂ) ^ K * t ^ (K + 1) / (1 - (r : ℂ) * t)
  have heq : (fun t : ℂ => (BPoly r K).eval t - Br r t) =ᶠ[𝓝 w] rem := by
    have hmem : ball (0 : ℂ) r⁻¹ ∈ 𝓝 w := isOpen_ball.mem_nhds (by simpa [mem_ball] using hw)
    filter_upwards [hmem] with t ht
    have ht_lt : ‖t‖ < r⁻¹ := by simpa [mem_ball] using ht
    have hrt : r * ‖t‖ < 1 := by
      have := mul_lt_mul_of_pos_left ht_lt hr0
      rwa [mul_inv_cancel₀ hr0.ne'] at this
    exact BPoly_eval_sub_Br r K (one_sub_r_mul_ne_zero hr0.le hrt)
  have hd1 : HasDerivAt (fun t : ℂ => (BPoly r K).eval t - Br r t)
      ((BPoly r K).derivative.eval w - BrDeriv r w) w :=
    ((BPoly r K).hasDerivAt w).sub (hasDerivAt_Br hden)
  have hd2 : HasDerivAt rem
      (-(1 - (r : ℂ) ^ 2) * (r : ℂ) ^ K *
        (((K + 1 : ℕ) : ℂ) * w ^ K * (1 - (r : ℂ) * w) + (r : ℂ) * w ^ (K + 1)) /
        (1 - (r : ℂ) * w) ^ 2) w := by
    have hp : HasDerivAt (fun t : ℂ => t ^ (K + 1)) (((K + 1 : ℕ) : ℂ) * w ^ K) w := by
      simpa using (hasDerivAt_pow (K + 1) w)
    have hnum := hp.const_mul (-(1 - (r : ℂ) ^ 2) * (r : ℂ) ^ K)
    have hden_d : HasDerivAt (fun t : ℂ => 1 - (r : ℂ) * t) (-(r : ℂ)) w := by
      simpa using ((hasDerivAt_id w).const_mul (r : ℂ)).const_sub 1
    have hdiv := hnum.div hden_d hden
    have hval :
        (-(1 - (r : ℂ) ^ 2) * (r : ℂ) ^ K * (((K + 1 : ℕ) : ℂ) * w ^ K) * (1 - (r : ℂ) * w) -
          -(1 - (r : ℂ) ^ 2) * (r : ℂ) ^ K * w ^ (K + 1) * -(r : ℂ)) / (1 - (r : ℂ) * w) ^ 2 =
        -(1 - (r : ℂ) ^ 2) * (r : ℂ) ^ K *
          (((K + 1 : ℕ) : ℂ) * w ^ K * (1 - (r : ℂ) * w) + (r : ℂ) * w ^ (K + 1)) /
          (1 - (r : ℂ) * w) ^ 2 := by ring
    rw [hval] at hdiv
    exact hdiv
  exact (hd1.congr_of_eventuallyEq heq.symm).unique hd2

private noncomputable def Hr (r : ℝ) (z : ℂ) : ℂ := Br r (Wfn z)

private noncomputable def HrDeriv (r : ℝ) (z : ℂ) : ℂ := BrDeriv r (Wfn z) * Wderiv z

private lemma continuousAt_Wderiv {z : ℂ} (hz : ‖qVal z‖ ≤ 1) : ContinuousAt Wderiv z := by
  have hre : 0 < (1 + vVal z).re := one_add_vVal_re_pos hz
  have h1 : ContinuousAt (fun t : ℂ => 1 + vVal t) z := by unfold vVal; fun_prop
  have h2 : ContinuousAt (fun t : ℂ => log (1 + vVal t)) z :=
    ContinuousAt.comp (g := log) (f := fun t : ℂ => 1 + vVal t)
      (hasDerivAt_log (Or.inl hre)).continuousAt h1
  have h3 : ContinuousAt (fun t : ℂ => exp (-(4 / 3 : ℂ) * log (1 + vVal t))) z :=
    ContinuousAt.comp (g := exp)
      (f := fun t : ℂ => -(4 / 3 : ℂ) * log (1 + vVal t))
      (hasDerivAt_exp _).continuousAt (h2.const_mul (-(4 / 3 : ℂ)))
  exact h3.const_mul (betaC / 1297)

private lemma continuousAt_BrDeriv {r : ℝ} {w : ℂ} (hden : 1 - (r : ℂ) * w ≠ 0) :
    ContinuousAt (BrDeriv r) w := by
  have h1 : ContinuousAt (fun t : ℂ => 1 - (r : ℂ) * t) w :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have h2 : ContinuousAt (fun t : ℂ => (1 - (r : ℂ) * t) ^ 2) w := h1.pow 2
  have h3 : ContinuousAt (fun t : ℂ => ((1 - (r : ℂ) * t) ^ 2)⁻¹) w :=
    h2.inv₀ (pow_ne_zero 2 hden)
  have h4 : ContinuousAt (fun t : ℂ => (1 - (r : ℂ) ^ 2) * ((1 - (r : ℂ) * t) ^ 2)⁻¹) w :=
    h3.const_mul (1 - (r : ℂ) ^ 2)
  have hfun : BrDeriv r = fun t : ℂ => (1 - (r : ℂ) ^ 2) * ((1 - (r : ℂ) * t) ^ 2)⁻¹ := by
    ext t; simp [BrDeriv, div_eq_mul_inv]
  rw [hfun]
  exact h4

private lemma approx_Hr {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {eta : ℝ} (heta : 0 < eta) :
    ∃ HPoly : ℂ[X], ∀ z : ℂ, ‖qVal z‖ ≤ 1 →
      ‖HPoly.eval z - Hr r z‖ ≤ eta ∧ ‖HPoly.derivative.eval z - HrDeriv r z‖ ≤ eta := by
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  set rhoW : ℝ := (1 + r⁻¹) / 2
  have hrinv : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
  have hrhoW_gt1 : 1 < rhoW := by simp only [rhoW]; linarith
  have hrhoW_lt : rhoW < r⁻¹ := by simp only [rhoW]; linarith
  have hrhoW_pos : 0 < rhoW := by linarith
  set theta : ℝ := r * rhoW
  have htheta_eq : theta = (r + 1) / 2 := by
    simp only [theta, rhoW]; field_simp [hr0.ne']
  have htheta_pos : 0 < theta := by positivity
  have htheta_lt1 : theta < 1 := by rw [htheta_eq]; linarith
  have h1t_pos : 0 < 1 - theta := by linarith
  have hK : IsCompact {z : ℂ | ‖qVal z‖ ≤ 1} := isCompact_qLe 1
  have hcont_Wd : ContinuousOn Wderiv {z : ℂ | ‖qVal z‖ ≤ 1} :=
    fun z hz => (continuousAt_Wderiv hz).continuousWithinAt
  obtain ⟨MWd0, hMWd0⟩ := hK.exists_bound_of_continuousOn hcont_Wd
  set MWd : ℝ := max MWd0 0
  have hMWd_nn : 0 ≤ MWd := le_max_right _ _
  have hMWd : ∀ z : ℂ, ‖qVal z‖ ≤ 1 → ‖Wderiv z‖ ≤ MWd :=
    fun z hz => (hMWd0 z hz).trans (le_max_left _ _)
  have h1r2_norm : ‖(1 - (r : ℂ) ^ 2)‖ = 1 - r ^ 2 := by
    have : (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_of_nonneg (by nlinarith)]
  set MBd : ℝ := (1 - r ^ 2) / (1 - theta) ^ 2
  have hMBd_pos : 0 < MBd := div_pos (by nlinarith) (sq_pos_of_pos h1t_pos)
  set LB : ℝ := (1 - r ^ 2) / (1 - theta) ^ 2
  set LBd : ℝ := (1 - r ^ 2) * r * (2 + 2 * theta) / (1 - theta) ^ 4
  have hLB_pos : 0 < LB := div_pos (by nlinarith) (sq_pos_of_pos h1t_pos)
  have hLBd_pos : 0 < LBd := by positivity
  have hden_ge : ∀ w : ℂ, ‖w‖ ≤ rhoW → 1 - theta ≤ ‖1 - (r : ℂ) * w‖ := by
    intro w hw
    have h1 := norm_one_sub_r_mul_ge hr0.le w
    have h2 : r * ‖w‖ ≤ theta := mul_le_mul_of_nonneg_left hw hr0.le
    linarith
  have hden_ne : ∀ w : ℂ, ‖w‖ ≤ rhoW → 1 - (r : ℂ) * w ≠ 0 := by
    intro w hw
    exact one_sub_r_mul_ne_zero hr0.le (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw hr0.le) htheta_lt1)
  have hK1 : ∀ᶠ K : ℕ in atTop,
      (1 - r ^ 2) * rhoW * theta ^ K / (1 - theta) ≤ eta / 2 := by
    have ht : Tendsto (fun K : ℕ => (1 - r ^ 2) * rhoW * theta ^ K / (1 - theta)) atTop (nhds 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one htheta_pos.le htheta_lt1
      simpa [mul_div_assoc] using (h1.const_mul ((1 - r ^ 2) * rhoW)).div_const (1 - theta)
    filter_upwards [(tendsto_order.mp ht).2 (eta / 2) (by positivity)] with K hK
    exact hK.le
  have hK2 : ∀ᶠ K : ℕ in atTop,
      (1 - r ^ 2) * (((K : ℝ) + 1) * theta ^ K * (1 + theta) + theta ^ K * theta) / (1 - theta) ^ 2 ≤
        eta / (3 * (MWd + 1)) := by
    have ht1 := tendsto_succ_mul_pow_zero htheta_pos htheta_lt1
    have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one htheta_pos.le htheta_lt1
    have ht : Tendsto (fun K : ℕ =>
        (1 - r ^ 2) * (((K : ℝ) + 1) * theta ^ K * (1 + theta) + theta ^ K * theta) / (1 - theta) ^ 2)
        atTop (nhds 0) := by
      have ha := (ht1.mul_const (1 + theta)).add (ht2.mul_const theta)
      simpa using (ha.const_mul (1 - r ^ 2)).div_const ((1 - theta) ^ 2)
    filter_upwards [(tendsto_order.mp ht).2 (eta / (3 * (MWd + 1))) (by positivity)] with K hK
    exact hK.le
  obtain ⟨K_deg, hK_val, hK_der⟩ := (hK1.and hK2).exists
  set delta : ℝ :=
    min (rhoW - 1)
      (min 1
        (min (eta / (2 * LB))
          (min (eta / (3 * LBd * (MWd + 1)))
            (eta / (3 * MBd)))))
  have hdelta_pos : 0 < delta := by
    refine lt_min (by linarith) (lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  obtain ⟨Wp, hWp⟩ := approx_Wfn hdelta_pos
  refine ⟨(BPoly r K_deg).comp Wp, fun z hz => ?_⟩
  obtain ⟨hW_err, hWd_err⟩ := hWp z hz
  have hWz_le1 : ‖Wfn z‖ ≤ 1 := norm_Wfn_le_one hz
  have hWz_le : ‖Wfn z‖ ≤ rhoW := hWz_le1.trans hrhoW_gt1.le
  have hWp_le : ‖Wp.eval z‖ ≤ rhoW := by
    have hd1 : delta ≤ rhoW - 1 := min_le_left _ _
    calc
      ‖Wp.eval z‖ = ‖Wfn z + (Wp.eval z - Wfn z)‖ := by ring_nf
      _ ≤ ‖Wfn z‖ + ‖Wp.eval z - Wfn z‖ := norm_add_le _ _
      _ ≤ 1 + delta := add_le_add hWz_le1 hW_err
      _ ≤ rhoW := by linarith
  have hB_val_err : ‖(BPoly r K_deg).eval (Wp.eval z) - Br r (Wp.eval z)‖ ≤ eta / 2 := by
    rw [BPoly_eval_sub_Br r K_deg (hden_ne _ hWp_le), norm_div, norm_mul, norm_mul, norm_neg,
      h1r2_norm, norm_pow, norm_real, Real.norm_of_nonneg hr0.le, norm_pow]
    have hnum : (1 - r ^ 2) * r ^ K_deg * ‖Wp.eval z‖ ^ (K_deg + 1) ≤
        (1 - r ^ 2) * rhoW * theta ^ K_deg := by
      have h1 : ‖Wp.eval z‖ ^ (K_deg + 1) ≤ rhoW ^ (K_deg + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hWp_le (K_deg + 1)
      have h2 : r ^ K_deg * rhoW ^ (K_deg + 1) = rhoW * theta ^ K_deg := by
        rw [pow_succ, show theta = r * rhoW from rfl, mul_pow]; ring
      have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
      calc
        (1 - r ^ 2) * r ^ K_deg * ‖Wp.eval z‖ ^ (K_deg + 1)
          ≤ (1 - r ^ 2) * r ^ K_deg * rhoW ^ (K_deg + 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 - r ^ 2) * (r ^ K_deg * rhoW ^ (K_deg + 1)) := by ring
        _ = (1 - r ^ 2) * rhoW * theta ^ K_deg := by rw [h2]; ring
    exact (div_le_div₀ (by positivity) hnum h1t_pos (hden_ge _ hWp_le)).trans hK_val
  have hB_lip : ‖Br r (Wp.eval z) - Br r (Wfn z)‖ ≤ eta / 2 := by
    rw [Br_sub_Br (hden_ne _ hWp_le) (hden_ne _ hWz_le), norm_div, norm_mul, norm_mul, h1r2_norm]
    have hden_prod : (1 - theta) ^ 2 ≤ ‖1 - (r : ℂ) * Wp.eval z‖ * ‖1 - (r : ℂ) * Wfn z‖ := by
      rw [sq]
      exact mul_le_mul (hden_ge _ hWp_le) (hden_ge _ hWz_le) h1t_pos.le (norm_nonneg _)
    have hnum : (1 - r ^ 2) * ‖Wp.eval z - Wfn z‖ ≤ (1 - r ^ 2) * delta :=
      mul_le_mul_of_nonneg_left hW_err (by nlinarith)
    have hstep : (1 - r ^ 2) * ‖Wp.eval z - Wfn z‖ /
        (‖1 - (r : ℂ) * Wp.eval z‖ * ‖1 - (r : ℂ) * Wfn z‖) ≤ LB * delta := by
      calc
        (1 - r ^ 2) * ‖Wp.eval z - Wfn z‖ /
            (‖1 - (r : ℂ) * Wp.eval z‖ * ‖1 - (r : ℂ) * Wfn z‖)
          ≤ (1 - r ^ 2) * delta / (1 - theta) ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1t_pos) hden_prod
        _ = LB * delta := by simp only [LB]; ring
    have hd_le : delta ≤ eta / (2 * LB) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hLB_bd := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * LB)).mp hd_le
    linarith only [hstep, hLB_bd]
  have hBd_val_err : ‖(BPoly r K_deg).derivative.eval (Wp.eval z) - BrDeriv r (Wp.eval z)‖ ≤
      eta / (3 * (MWd + 1)) := by
    have hlt : ‖Wp.eval z‖ < r⁻¹ := lt_of_le_of_lt hWp_le hrhoW_lt
    rw [BPoly_deriv_sub_BrDeriv hr0 K_deg hlt, norm_div, norm_mul, norm_mul, norm_neg,
      h1r2_norm, norm_pow, norm_real, Real.norm_of_nonneg hr0.le, norm_pow]
    have hden_sq : (1 - theta) ^ 2 ≤ ‖1 - (r : ℂ) * Wp.eval z‖ ^ 2 :=
      pow_le_pow_left₀ h1t_pos.le (hden_ge _ hWp_le) 2
    have h1rw_le : ‖1 - (r : ℂ) * Wp.eval z‖ ≤ 1 + theta := by
      calc
        ‖1 - (r : ℂ) * Wp.eval z‖ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Wp.eval z‖ := norm_sub_le _ _
        _ = 1 + r * ‖Wp.eval z‖ := by simp [norm_real, Real.norm_of_nonneg hr0.le]
        _ ≤ 1 + theta := by linarith [mul_le_mul_of_nonneg_left hWp_le hr0.le]
    have hmid : r ^ K_deg *
        ‖((K_deg + 1 : ℕ) : ℂ) * Wp.eval z ^ K_deg * (1 - (r : ℂ) * Wp.eval z) +
          (r : ℂ) * Wp.eval z ^ (K_deg + 1)‖ ≤
        ((K_deg : ℝ) + 1) * theta ^ K_deg * (1 + theta) + theta ^ K_deg * theta := by
      have htri := norm_add_le
        (((K_deg + 1 : ℕ) : ℂ) * Wp.eval z ^ K_deg * (1 - (r : ℂ) * Wp.eval z))
        ((r : ℂ) * Wp.eval z ^ (K_deg + 1))
      have ht1 : ‖((K_deg + 1 : ℕ) : ℂ) * Wp.eval z ^ K_deg * (1 - (r : ℂ) * Wp.eval z)‖ ≤
          ((K_deg : ℝ) + 1) * rhoW ^ K_deg * (1 + theta) := by
        rw [norm_mul, norm_mul, norm_natCast, norm_pow, Nat.cast_add, Nat.cast_one]
        have hp : ‖Wp.eval z‖ ^ K_deg ≤ rhoW ^ K_deg :=
          pow_le_pow_left₀ (norm_nonneg _) hWp_le K_deg
        have h1 : ((K_deg : ℝ) + 1) * ‖Wp.eval z‖ ^ K_deg ≤ ((K_deg : ℝ) + 1) * rhoW ^ K_deg :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        exact mul_le_mul h1 h1rw_le (norm_nonneg _) (by positivity)
      have ht2 : ‖(r : ℂ) * Wp.eval z ^ (K_deg + 1)‖ ≤ r * rhoW ^ (K_deg + 1) := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hWp_le (K_deg + 1)) hr0.le
      have hcomb := mul_le_mul_of_nonneg_left (htri.trans (add_le_add ht1 ht2)) (pow_nonneg hr0.le K_deg)
      have hrhs : r ^ K_deg * (((K_deg : ℝ) + 1) * rhoW ^ K_deg * (1 + theta) + r * rhoW ^ (K_deg + 1)) =
          ((K_deg : ℝ) + 1) * theta ^ K_deg * (1 + theta) + theta ^ K_deg * theta := by
        rw [pow_succ, show theta = r * rhoW from rfl, mul_pow]; ring
      linarith only [hcomb, hrhs]
    have hnum : (1 - r ^ 2) * r ^ K_deg *
        ‖((K_deg + 1 : ℕ) : ℂ) * Wp.eval z ^ K_deg * (1 - (r : ℂ) * Wp.eval z) +
          (r : ℂ) * Wp.eval z ^ (K_deg + 1)‖ ≤
        (1 - r ^ 2) * (((K_deg : ℝ) + 1) * theta ^ K_deg * (1 + theta) + theta ^ K_deg * theta) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmid (by nlinarith)
    exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1t_pos) hden_sq).trans hK_der
  have hBd_lip : ‖BrDeriv r (Wp.eval z) - BrDeriv r (Wfn z)‖ ≤ eta / (3 * (MWd + 1)) := by
    rw [BrDeriv_sub_BrDeriv (hden_ne _ hWp_le) (hden_ne _ hWz_le), norm_div, norm_mul, norm_mul,
      norm_mul, norm_mul, h1r2_norm, norm_real, Real.norm_of_nonneg hr0.le, norm_pow, norm_pow]
    have hden4 : (1 - theta) ^ 4 ≤ ‖1 - (r : ℂ) * Wp.eval z‖ ^ 2 * ‖1 - (r : ℂ) * Wfn z‖ ^ 2 := by
      have h1 : (1 - theta) ^ 2 ≤ ‖1 - (r : ℂ) * Wp.eval z‖ ^ 2 :=
        pow_le_pow_left₀ h1t_pos.le (hden_ge _ hWp_le) 2
      have h2 : (1 - theta) ^ 2 ≤ ‖1 - (r : ℂ) * Wfn z‖ ^ 2 :=
        pow_le_pow_left₀ h1t_pos.le (hden_ge _ hWz_le) 2
      have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      linarith only [this, show (1 - theta) ^ 4 = (1 - theta) ^ 2 * (1 - theta) ^ 2 by ring]
    have h2sub : ‖2 - (r : ℂ) * (Wp.eval z + Wfn z)‖ ≤ 2 + 2 * theta := by
      calc
        ‖2 - (r : ℂ) * (Wp.eval z + Wfn z)‖ ≤ ‖(2 : ℂ)‖ + ‖(r : ℂ) * (Wp.eval z + Wfn z)‖ :=
          norm_sub_le _ _
        _ = 2 + r * ‖Wp.eval z + Wfn z‖ := by
          simp [norm_real, Real.norm_of_nonneg hr0.le]
        _ ≤ 2 + r * (‖Wp.eval z‖ + ‖Wfn z‖) := by
          gcongr; exact norm_add_le _ _
        _ ≤ 2 + r * (rhoW + rhoW) := by gcongr
        _ = 2 + 2 * theta := by simp only [theta]; ring
    have hnum : (1 - r ^ 2) * r * ‖2 - (r : ℂ) * (Wp.eval z + Wfn z)‖ * ‖Wp.eval z - Wfn z‖ ≤
        (1 - r ^ 2) * r * (2 + 2 * theta) * delta := by
      have h1 : (1 - r ^ 2) * r * ‖2 - (r : ℂ) * (Wp.eval z + Wfn z)‖ ≤
          (1 - r ^ 2) * r * (2 + 2 * theta) :=
        mul_le_mul_of_nonneg_left h2sub (by nlinarith)
      exact mul_le_mul h1 hW_err (norm_nonneg _) (by positivity)
    have hstep : (1 - r ^ 2) * r * ‖2 - (r : ℂ) * (Wp.eval z + Wfn z)‖ * ‖Wp.eval z - Wfn z‖ /
        (‖1 - (r : ℂ) * Wp.eval z‖ ^ 2 * ‖1 - (r : ℂ) * Wfn z‖ ^ 2) ≤ LBd * delta := by
      calc
        _ ≤ (1 - r ^ 2) * r * (2 + 2 * theta) * delta / (1 - theta) ^ 4 :=
            div_le_div₀ (by positivity) hnum (pow_pos h1t_pos 4) hden4
        _ = LBd * delta := by simp only [LBd]; ring
    have hd_le : delta ≤ eta / (3 * LBd * (MWd + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hbd := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * LBd * (MWd + 1))).mp hd_le
    have hdiv : LBd * delta ≤ eta / (3 * (MWd + 1)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (MWd + 1))]
      linarith only [hbd]
    exact hstep.trans hdiv
  constructor
  · calc
      ‖((BPoly r K_deg).comp Wp).eval z - Hr r z‖
        = ‖((BPoly r K_deg).eval (Wp.eval z) - Br r (Wp.eval z)) +
            (Br r (Wp.eval z) - Br r (Wfn z))‖ := by
          simp only [Hr, eval_comp]; ring_nf
      _ ≤ ‖(BPoly r K_deg).eval (Wp.eval z) - Br r (Wp.eval z)‖ +
            ‖Br r (Wp.eval z) - Br r (Wfn z)‖ := norm_add_le _ _
      _ ≤ eta / 2 + eta / 2 := add_le_add hB_val_err hB_lip
      _ = eta := by ring
  · have hWp_d_le : ‖Wp.derivative.eval z‖ ≤ MWd + 1 := by
      have hd1 : delta ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      calc
        ‖Wp.derivative.eval z‖ = ‖Wderiv z + (Wp.derivative.eval z - Wderiv z)‖ := by ring_nf
        _ ≤ ‖Wderiv z‖ + ‖Wp.derivative.eval z - Wderiv z‖ := norm_add_le _ _
        _ ≤ MWd + delta := add_le_add (hMWd z hz) hWd_err
        _ ≤ MWd + 1 := by linarith
    have hBd_z : ‖BrDeriv r (Wfn z)‖ ≤ MBd := by
      rw [BrDeriv, norm_div, h1r2_norm, norm_pow]
      exact div_le_div₀ (by nlinarith) le_rfl (sq_pos_of_pos h1t_pos)
        (pow_le_pow_left₀ h1t_pos.le (hden_ge _ hWz_le) 2)
    have hsplit : ((BPoly r K_deg).comp Wp).derivative.eval z - HrDeriv r z =
        ((BPoly r K_deg).derivative.eval (Wp.eval z) - BrDeriv r (Wp.eval z)) * Wp.derivative.eval z +
          (BrDeriv r (Wp.eval z) - BrDeriv r (Wfn z)) * Wp.derivative.eval z +
          BrDeriv r (Wfn z) * (Wp.derivative.eval z - Wderiv z) := by
      simp only [HrDeriv, derivative_comp, eval_mul, eval_comp]
      ring
    rw [hsplit]
    have htri1 := norm_add_le
      (((BPoly r K_deg).derivative.eval (Wp.eval z) - BrDeriv r (Wp.eval z)) * Wp.derivative.eval z +
        (BrDeriv r (Wp.eval z) - BrDeriv r (Wfn z)) * Wp.derivative.eval z)
      (BrDeriv r (Wfn z) * (Wp.derivative.eval z - Wderiv z))
    have htri2 := norm_add_le
      (((BPoly r K_deg).derivative.eval (Wp.eval z) - BrDeriv r (Wp.eval z)) * Wp.derivative.eval z)
      ((BrDeriv r (Wp.eval z) - BrDeriv r (Wfn z)) * Wp.derivative.eval z)
    have ht1 : ‖((BPoly r K_deg).derivative.eval (Wp.eval z) - BrDeriv r (Wp.eval z)) *
        Wp.derivative.eval z‖ ≤ eta / 3 := by
      rw [norm_mul]
      have := mul_le_mul hBd_val_err hWp_d_le (norm_nonneg _) (by positivity)
      have heq : eta / (3 * (MWd + 1)) * (MWd + 1) = eta / 3 := by
        field_simp [show (MWd + 1 : ℝ) ≠ 0 by positivity]
      linarith only [this, heq]
    have ht2 : ‖(BrDeriv r (Wp.eval z) - BrDeriv r (Wfn z)) * Wp.derivative.eval z‖ ≤ eta / 3 := by
      rw [norm_mul]
      have := mul_le_mul hBd_lip hWp_d_le (norm_nonneg _) (by positivity)
      have heq : eta / (3 * (MWd + 1)) * (MWd + 1) = eta / 3 := by
        field_simp [show (MWd + 1 : ℝ) ≠ 0 by positivity]
      linarith only [this, heq]
    have ht3 : ‖BrDeriv r (Wfn z) * (Wp.derivative.eval z - Wderiv z)‖ ≤ eta / 3 := by
      rw [norm_mul]
      have hd_le : delta ≤ eta / (3 * MBd) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h1 := mul_le_mul hBd_z hWd_err (norm_nonneg _) hMBd_pos.le
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * MBd)).mp hd_le
      linarith only [h1, h2]
    linarith only [htri1, htri2, ht1, ht2, ht3]

private lemma exists_fPoly :
    ∃ f : ℂ[X], ∃ L : ℝ, 1 < L ∧
      f.eval aPt = 0 ∧
      f.derivative.eval aPt = 1 ∧
      (∀ z : ℂ, ‖qVal z‖ ≤ 1 → f.derivative.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖qVal z‖ = 1 → L ≤ ‖f.eval z / (z - aPt)‖) := by
  obtain ⟨r, hr_wa, hr_lt1, hN_ne⟩ := exists_r_Nfn_ne_zero
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr_wa
  have hHa_ne : Hr r aPt ≠ 0 := Br_ne_zero_of_norm_lt hr_pos.le hr_lt1 hr_wa
  have hHa_pos : 0 < ‖Hr r aPt‖ := norm_pos_iff.mpr hHa_ne
  have hHa_lt1 : ‖Hr r aPt‖ < 1 :=
    norm_Br_lt_one hr_pos.le hr_lt1 (norm_Wfn_lt_one norm_qVal_aPt_lt_one)
  let Gd : ℂ → ℂ := fun z => Hr r z + (z - aPt) * HrDeriv r z
  have hGd_eq : ∀ z : ℂ, ‖qVal z‖ ≤ 1 →
      Gd z = Nfn r (Wfn z) / (1 - (r : ℂ) * Wfn z) ^ 2 := by
    intro z hz
    have hw_le : ‖Wfn z‖ ≤ 1 := norm_Wfn_le_one hz
    have hden : 1 - (r : ℂ) * Wfn z ≠ 0 :=
      one_sub_r_mul_ne_zero hr_pos.le (by nlinarith [norm_nonneg (Wfn z)])
    have hJ : (z - aPt) * Wderiv z = Jfn (Wfn z) := by
      rw [Jfn_eq_div hw_le, Phifn_Wfn hz]
      have hwp := Wderiv_mul_Phideriv hz
      have hp0 := Phideriv_ne_zero (Wfn z)
      rw [eq_div_iff hp0]
      calc
        (z - aPt) * Wderiv z * Phideriv (Wfn z)
          = (z - aPt) * (Wderiv z * Phideriv (Wfn z)) := by ring
        _ = z - aPt := by rw [hwp, mul_one]
    simp only [Gd, Hr, HrDeriv, Br, BrDeriv, Nfn]
    calc
      (Wfn z - (r : ℂ)) / (1 - (r : ℂ) * Wfn z) +
          (z - aPt) * ((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * Wfn z) ^ 2 * Wderiv z)
        = (Wfn z - (r : ℂ)) / (1 - (r : ℂ) * Wfn z) +
            (1 - (r : ℂ) ^ 2) * ((z - aPt) * Wderiv z) / (1 - (r : ℂ) * Wfn z) ^ 2 := by ring
      _ = (Wfn z - (r : ℂ)) / (1 - (r : ℂ) * Wfn z) +
            (1 - (r : ℂ) ^ 2) * Jfn (Wfn z) / (1 - (r : ℂ) * Wfn z) ^ 2 := by rw [hJ]
      _ = ((Wfn z - (r : ℂ)) * (1 - (r : ℂ) * Wfn z) + (1 - (r : ℂ) ^ 2) * Jfn (Wfn z)) /
            (1 - (r : ℂ) * Wfn z) ^ 2 := by field_simp [hden]
  have hGd_ne : ∀ z : ℂ, ‖qVal z‖ ≤ 1 → Gd z ≠ 0 := by
    intro z hz
    rw [hGd_eq z hz]
    have hw_le : ‖Wfn z‖ ≤ 1 := norm_Wfn_le_one hz
    have hden : 1 - (r : ℂ) * Wfn z ≠ 0 :=
      one_sub_r_mul_ne_zero hr_pos.le (by nlinarith [norm_nonneg (Wfn z)])
    exact div_ne_zero (hN_ne (Wfn z) hw_le) (pow_ne_zero 2 hden)
  have hK : IsCompact {z : ℂ | ‖qVal z‖ ≤ 1} := isCompact_qLe 1
  have hK_ne : ({z : ℂ | ‖qVal z‖ ≤ 1}).Nonempty := ⟨aPt, norm_qVal_aPt_lt_one.le⟩
  have hcont_Gd : ContinuousOn (fun z : ℂ => ‖Gd z‖) {z : ℂ | ‖qVal z‖ ≤ 1} := by
    have hcont : ContinuousOn Gd {z : ℂ | ‖qVal z‖ ≤ 1} := by
      intro z hz
      have hW_c : ContinuousAt Wfn z := (hasDerivAt_Wfn hz).continuousAt
      have hWd_c : ContinuousAt Wderiv z := continuousAt_Wderiv hz
      have hden : 1 - (r : ℂ) * Wfn z ≠ 0 :=
        one_sub_r_mul_ne_zero hr_pos.le (by nlinarith [norm_Wfn_le_one hz, norm_nonneg (Wfn z)])
      have hBr_c : ContinuousAt (Br r) (Wfn z) := (hasDerivAt_Br hden).continuousAt
      have hBrd_c : ContinuousAt (BrDeriv r) (Wfn z) := continuousAt_BrDeriv hden
      have hHr_c : ContinuousAt (Hr r) z :=
        ContinuousAt.comp (g := Br r) (f := Wfn) hBr_c hW_c
      have hHrd_c : ContinuousAt (HrDeriv r) z :=
        (ContinuousAt.comp (g := BrDeriv r) (f := Wfn) hBrd_c hW_c).mul hWd_c
      have hlin : ContinuousAt (fun t : ℂ => t - aPt) z := by fun_prop
      exact (hHr_c.add (hlin.mul hHrd_c)).continuousWithinAt
    exact hcont.norm
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hK.exists_isMinOn hK_ne hcont_Gd
  set mG : ℝ := ‖Gd z0‖
  have hmG_pos : 0 < mG := norm_pos_iff.mpr (hGd_ne z0 hz0_mem)
  set Ra : ℝ := sqrtC + 37 + ‖aPt‖
  have hRa_pos : 0 < Ra := by linarith [sqrtC_pos, norm_nonneg aPt]
  have hRa : ∀ z : ℂ, ‖qVal z‖ ≤ 1 → ‖z - aPt‖ ≤ Ra := by
    intro z hz
    have h1 : ‖z‖ ≤ sqrtC + 37 := by
      have := norm_le_of_norm_qVal_le (by norm_num : (0 : ℝ) ≤ 1) hz
      linarith
    calc
      ‖z - aPt‖ ≤ ‖z‖ + ‖aPt‖ := norm_sub_le z aPt
      _ ≤ Ra := by linarith
  set eta : ℝ := min ((1 - ‖Hr r aPt‖) / 4) (min (‖Hr r aPt‖ / 2) (mG / (2 * (1 + Ra))))
  have heta_pos : 0 < eta := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  obtain ⟨HPoly, hHPoly⟩ := approx_Hr hr_pos hr_lt1 heta_pos
  have hHa_err : ‖HPoly.eval aPt - Hr r aPt‖ ≤ eta := (hHPoly aPt norm_qVal_aPt_lt_one.le).1
  have hHa_ne : HPoly.eval aPt ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at hHa_err
    have : eta ≤ ‖Hr r aPt‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hHa_le : ‖HPoly.eval aPt‖ ≤ ‖Hr r aPt‖ + eta := by
    calc
      ‖HPoly.eval aPt‖ = ‖Hr r aPt + (HPoly.eval aPt - Hr r aPt)‖ := by ring_nf
      _ ≤ ‖Hr r aPt‖ + ‖HPoly.eval aPt - Hr r aPt‖ := norm_add_le _ _
      _ ≤ ‖Hr r aPt‖ + eta := by linarith
  set L : ℝ := (1 - eta) / (‖Hr r aPt‖ + eta)
  have hL_gt1 : 1 < L := by
    have h1 : eta ≤ (1 - ‖Hr r aPt‖) / 4 := min_le_left _ _
    rw [show L = (1 - eta) / (‖Hr r aPt‖ + eta) from rfl, one_lt_div (by linarith)]
    linarith
  let fPoly : ℂ[X] :=
    C ((HPoly.eval aPt)⁻¹) * ((X - C aPt) * HPoly)
  refine ⟨fPoly, L, hL_gt1, ?_, ?_, ?_, ?_⟩
  · simp [fPoly]
  · simp only [fPoly, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_X, sub_zero, one_mul,
      eval_mul, eval_add, eval_C, eval_sub,
      eval_X, sub_self, zero_mul, add_zero]
    exact inv_mul_cancel₀ hHa_ne
  · intro z hz
    have hfd : fPoly.derivative.eval z =
        (HPoly.eval aPt)⁻¹ * (HPoly.eval z + (z - aPt) * HPoly.derivative.eval z) := by
      simp only [fPoly, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_sub, derivative_X, sub_zero, one_mul,
        eval_mul, eval_add, eval_C, eval_sub,
        eval_X]
    rw [hfd]
    refine mul_ne_zero (inv_ne_zero hHa_ne) ?_
    obtain ⟨he1, he2⟩ := hHPoly z hz
    have hdiff : ‖(HPoly.eval z + (z - aPt) * HPoly.derivative.eval z) - Gd z‖ ≤ mG / 2 := by
      have heq : (HPoly.eval z + (z - aPt) * HPoly.derivative.eval z) - Gd z =
          (HPoly.eval z - Hr r z) + (z - aPt) * (HPoly.derivative.eval z - HrDeriv r z) := by
        simp only [Gd]; ring
      rw [heq]
      have htri := norm_add_le (HPoly.eval z - Hr r z)
        ((z - aPt) * (HPoly.derivative.eval z - HrDeriv r z))
      have h2 : ‖(z - aPt) * (HPoly.derivative.eval z - HrDeriv r z)‖ ≤ Ra * eta := by
        rw [norm_mul]
        exact mul_le_mul (hRa z hz) he2 (norm_nonneg _) hRa_pos.le
      have hd_le : eta ≤ mG / (2 * (1 + Ra)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hbd := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + Ra))).mp hd_le
      linarith only [htri, he1, h2, hbd]
    have hGd_ge : mG ≤ ‖Gd z‖ := hz0_min hz
    intro h0
    rw [h0, zero_sub, norm_neg] at hdiff
    linarith
  · intro z hz
    have hza : z - aPt ≠ 0 := by
      intro h
      have h1 : z = aPt := sub_eq_zero.mp h
      rw [h1] at hz
      linarith [norm_qVal_aPt_lt_one]
    have hquot : fPoly.eval z / (z - aPt) = HPoly.eval z / HPoly.eval aPt := by
      simp only [fPoly, eval_mul, eval_C, eval_sub,
        eval_X]
      field_simp [hza, hHa_ne]
    rw [hquot, norm_div]
    have hHz_norm : ‖Hr r z‖ = 1 := norm_Br_eq_one hr_pos.le hr_lt1 (norm_Wfn_eq_one hz)
    have hHz_ge : 1 - eta ≤ ‖HPoly.eval z‖ := by
      have he1 := (hHPoly z hz.le).1
      have h1 : ‖Hr r z‖ - ‖HPoly.eval z‖ ≤ ‖Hr r z - HPoly.eval z‖ := norm_sub_norm_le _ _
      rw [hHz_norm, norm_sub_rev] at h1
      linarith
    exact div_le_div₀ (norm_nonneg (HPoly.eval z)) hHz_ge (norm_pos_iff.mpr hHa_ne) hHa_le

/-! ### Part 5: Power transfer P_N and final refutation -/

private lemma norm_qVal_one : ‖qVal 1‖ = 1 := by
  rw [qVal_eq, norm_div, one_pow, norm_one_add_36I, norm_real,
    Real.norm_of_nonneg sqrtC_pos.le, div_self sqrtC_pos.ne']

private lemma exists_exterior_poly_bound (g : ℂ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖qVal z‖ → ‖g.eval z‖ ≤ C * ‖qVal z‖ ^ g.natDegree := by
  let d := g.natDegree
  let K : ℝ := sqrtC + 37
  have hK_ge1 : 1 ≤ K := by
    have : 0 < sqrtC := sqrtC_pos
    linarith
  refine ⟨(∑ k ∈ range (d + 1), ‖g.coeff k‖) * K ^ d, by positivity, fun z hz => ?_⟩
  have hz_le : ‖z‖ ≤ K * ‖qVal z‖ := by
    have h1 := norm_le_of_norm_qVal_le (by linarith : (0 : ℝ) ≤ ‖qVal z‖) le_rfl
    have hK_eq : K * ‖qVal z‖ = sqrtC * ‖qVal z‖ + 37 * ‖qVal z‖ := by simp only [K]; ring
    linarith
  have hKq_ge1 : 1 ≤ K * ‖qVal z‖ := by nlinarith
  rw [eval_eq_sum_range]
  calc
    ‖∑ k ∈ range (d + 1), g.coeff k * z ^ k‖
      ≤ ∑ k ∈ range (d + 1), ‖g.coeff k * z ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ range (d + 1), ‖g.coeff k‖ * ‖z‖ ^ k := by
        refine sum_congr rfl fun k _ => by simp
    _ ≤ ∑ k ∈ range (d + 1), ‖g.coeff k‖ * (K * ‖qVal z‖) ^ d := by
        refine sum_le_sum fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hpow : ‖z‖ ^ k ≤ (K * ‖qVal z‖) ^ d := by
          calc
            ‖z‖ ^ k ≤ (K * ‖qVal z‖) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz_le k
            _ ≤ (K * ‖qVal z‖) ^ d := pow_le_pow_right₀ hKq_ge1 hkd
        exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (∑ k ∈ range (d + 1), ‖g.coeff k‖) * (K * ‖qVal z‖) ^ d :=
        (sum_mul _ _ _).symm
    _ = (∑ k ∈ range (d + 1), ‖g.coeff k‖) * K ^ d * ‖qVal z‖ ^ d := by
        rw [mul_pow]; ring

private lemma norm_qDeriv_ge_of_norm_qVal_ge {rho : ℝ} (hrho : rhoV < rho) :
    ∃ cq : ℝ, 0 < cq ∧ ∀ z : ℂ, rho ≤ ‖qVal z‖ → cq ≤ ‖qPoly.derivative.eval z‖ := by
  have hsub_pos : 0 < sqrtC * rho - 36 := by
    have h1 := (div_lt_iff₀ sqrtC_pos).mp (show 36 / sqrtC < rho from hrho)
    linarith
  set cz : ℝ := min 1 (sqrtC * rho - 36)
  have hcz_pos : 0 < cz := lt_min (by norm_num) hsub_pos
  refine ⟨3 * cz ^ 2 / sqrtC, div_pos (by positivity) sqrtC_pos, fun z hz => ?_⟩
  have h3 : sqrtC * rho - 36 ≤ ‖z‖ ^ 3 := by
    have hq : sqrtC * ‖qVal z‖ = ‖z ^ 3 + 36 * I‖ := by
      rw [qVal_eq, norm_div, norm_real, Real.norm_of_nonneg sqrtC_pos.le,
        mul_div_cancel₀ _ sqrtC_pos.ne']
    have h1 : sqrtC * rho ≤ ‖z ^ 3 + 36 * I‖ := by
      rw [← hq]; exact mul_le_mul_of_nonneg_left hz sqrtC_pos.le
    have h2 : ‖z ^ 3 + 36 * I‖ ≤ ‖z‖ ^ 3 + 36 := by
      calc
        ‖z ^ 3 + 36 * I‖ ≤ ‖z ^ 3‖ + ‖(36 * I : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ ^ 3 + 36 := by simp [norm_pow]
    linarith
  have hz_ge : cz ≤ ‖z‖ := by
    by_cases h1 : 1 ≤ ‖z‖
    · exact (min_le_left _ _).trans h1
    · push Not at h1
      have hcube : ‖z‖ ^ 3 ≤ ‖z‖ := by
        have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
        nlinarith [norm_nonneg z]
      exact (min_le_right _ _).trans (h3.trans hcube)
  rw [qDeriv_eval, norm_div, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg sqrtC_pos.le]
  simp only [norm_ofNat]
  have hsq : cz ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hcz_pos.le hz_ge 2
  exact div_le_div_of_nonneg_right (by linarith) sqrtC_pos.le

private lemma exists_collar {f : ℂ[X]} {L : ℝ} (hL : 1 < L)
    (hbdry : ∀ z : ℂ, ‖qVal z‖ = 1 → L ≤ ‖f.eval z / (z - aPt)‖) :
    ∃ rho R : ℝ, max ‖qVal aPt‖ rhoV < rho ∧ rho < 1 ∧ 1 < R ∧ R ≤ 2 ∧
      ∀ z : ℂ, rho ≤ ‖qVal z‖ → ‖qVal z‖ ≤ R → (L + 1) / 2 ≤ ‖f.eval z / (z - aPt)‖ := by
  set L2 : ℝ := (L + 1) / 2
  have hL2_lt : L2 < L := by simp only [L2]; linarith
  have hmax_lt1 : max ‖qVal aPt‖ rhoV < 1 := max_lt norm_qVal_aPt_lt_one rhoV_lt_one
  set rho0 : ℝ := (max ‖qVal aPt‖ rhoV + 1) / 2
  have hrho0_gt : max ‖qVal aPt‖ rhoV < rho0 := by simp only [rho0]; linarith
  have hrho0_lt1 : rho0 < 1 := by simp only [rho0]; linarith
  let A : Set ℂ := {z : ℂ | rho0 ≤ ‖qVal z‖ ∧ ‖qVal z‖ ≤ 2}
  have hA_comp : IsCompact A := by
    have hcl : IsClosed A :=
      (isClosed_le continuous_const qPoly.continuous.norm).inter
        (isClosed_le qPoly.continuous.norm continuous_const)
    exact (isCompact_qLe 2).of_isClosed_subset hcl (fun z hz => hz.2)
  have hcont_q : ContinuousOn (fun z : ℂ => ‖f.eval z / (z - aPt)‖) A := by
    have hc : ContinuousOn (fun z : ℂ => f.eval z / (z - aPt)) A := by
      intro z hz
      have hza : z - aPt ≠ 0 := by
        intro h
        have h1 : z = aPt := sub_eq_zero.mp h
        have h2 : ‖qVal aPt‖ < rho0 := lt_of_le_of_lt (le_max_left _ _) hrho0_gt
        have h3 := hz.1
        rw [h1] at h3
        linarith
      exact (f.continuous.continuousAt.div
        ((continuous_id.sub continuous_const).continuousAt) hza).continuousWithinAt
    exact hc.norm
  let B : Set ℂ := {z ∈ A | ‖f.eval z / (z - aPt)‖ ≤ L2}
  have hB_comp : IsCompact B := by
    have hcl : IsClosed B :=
      hcont_q.preimage_isClosed_of_isClosed hA_comp.isClosed isClosed_Iic
    exact hA_comp.of_isClosed_subset hcl (fun _ hz => hz.1)
  by_cases hB_empty : B = ∅
  · refine ⟨rho0, 2, hrho0_gt, hrho0_lt1, by norm_num, le_rfl, fun z hz1 hz2 => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : z ∈ B := ⟨⟨hz1, hz2⟩, hlt.le⟩
    rw [hB_empty] at hmem
    exact hmem
  · have hB_ne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hB_empty
    have hcont_dist : ContinuousOn (fun z : ℂ => |‖qVal z‖ - 1|) B :=
      ((qPoly.continuous.norm.sub continuous_const).abs).continuousOn
    obtain ⟨z0, hz0_mem, hz0_min⟩ := hB_comp.exists_isMinOn hB_ne hcont_dist
    set d0 : ℝ := |‖qVal z0‖ - 1|
    have hd0_pos : 0 < d0 := by
      have hne1 : ‖qVal z0‖ ≠ 1 := by
        intro h1
        have hge := hbdry z0 h1
        have hle := hz0_mem.2
        linarith
      exact abs_pos.mpr (sub_ne_zero.mpr hne1)
    set eps : ℝ := min (min (1 - rho0) 1) (d0 / 2)
    have heps_pos : 0 < eps := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
    refine ⟨1 - eps, 1 + eps, ?_, by linarith, by linarith, ?_, fun z hz1 hz2 => ?_⟩
    · have : eps ≤ 1 - rho0 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    · have : eps ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · by_contra hlt
      push Not at hlt
      have heps1 : eps ≤ 1 - rho0 := (min_le_left _ _).trans (min_le_left _ _)
      have heps2 : eps ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have heps3 : eps ≤ d0 / 2 := min_le_right _ _
      have hmem : z ∈ B := ⟨⟨by linarith, by linarith⟩, hlt.le⟩
      have hge : d0 ≤ |‖qVal z‖ - 1| := hz0_min hmem
      have hle : |‖qVal z‖ - 1| ≤ eps := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith

private lemma refutation_main :
    ∃ p : ℂ[X], 2 ≤ p.degree ∧
      ∀ c : ℂ, p.derivative.eval c = 0 →
        ‖p.derivative.eval aPt‖ < ‖p.eval aPt - p.eval c‖ / ‖aPt - c‖ := by
  obtain ⟨f, L, hL_gt1, hfa, hfda, hfd_ne, hbdry⟩ := exists_fPoly
  set L2 : ℝ := (L + 1) / 2
  have hL2_gt1 : 1 < L2 := by simp only [L2]; linarith
  obtain ⟨rho, R, hrho_gt, hrho_lt1, hR_gt1, hR_le2, hcollar⟩ := exists_collar hL_gt1 hbdry
  have hqa_lt_rho : ‖qVal aPt‖ < rho := lt_of_le_of_lt (le_max_left _ _) hrho_gt
  have hrhoV_lt_rho : rhoV < rho := lt_of_le_of_lt (le_max_right _ _) hrho_gt
  have hrho_pos : 0 < rho := lt_of_le_of_lt (norm_nonneg _) hqa_lt_rho
  -- Interior lower bound on f' and upper bound on q'
  have hKin : IsCompact {z : ℂ | ‖qVal z‖ ≤ rho} := isCompact_qLe rho
  have hKin_ne : ({z : ℂ | ‖qVal z‖ ≤ rho}).Nonempty := ⟨aPt, hqa_lt_rho.le⟩
  obtain ⟨z1, hz1_mem, hz1_min⟩ :=
    hKin.exists_isMinOn hKin_ne f.derivative.continuous.norm.continuousOn
  set mf : ℝ := ‖f.derivative.eval z1‖
  have hmf_pos : 0 < mf := norm_pos_iff.mpr (hfd_ne z1 (hz1_mem.trans hrho_lt1.le))
  obtain ⟨Mq0, hMq0⟩ := hKin.exists_bound_of_continuousOn qPoly.derivative.continuous.continuousOn
  set Mq : ℝ := max Mq0 0
  have hMq_nn : 0 ≤ Mq := le_max_right _ _
  have hMq : ∀ z : ℂ, ‖qVal z‖ ≤ rho → ‖qPoly.derivative.eval z‖ ≤ Mq :=
    fun z hz => (hMq0 z hz).trans (le_max_left _ _)
  -- Exterior and collar lower bound on q'
  obtain ⟨cq, hcq_pos, hcq⟩ := norm_qDeriv_ge_of_norm_qVal_ge hrhoV_lt_rho
  -- Exterior polynomial degree bound on f'
  obtain ⟨Cf, hCf_nn, hCf⟩ := exists_exterior_poly_bound f.derivative
  set d : ℕ := f.derivative.natDegree
  -- Collar upper bound on f' and lower bound on ‖z - aPt‖
  obtain ⟨Mfd0, hMfd0⟩ :=
    (isCompact_qLe R).exists_bound_of_continuousOn f.derivative.continuous.continuousOn
  set Mfd : ℝ := max Mfd0 0
  have hMfd_nn : 0 ≤ Mfd := le_max_right _ _
  have hMfd : ∀ z : ℂ, ‖qVal z‖ ≤ R → ‖f.derivative.eval z‖ ≤ Mfd :=
    fun z hz => (hMfd0 z hz).trans (le_max_left _ _)
  let Acol : Set ℂ := {z : ℂ | rho ≤ ‖qVal z‖ ∧ ‖qVal z‖ ≤ R}
  have hAcol_comp : IsCompact Acol := by
    have hcl : IsClosed Acol :=
      (isClosed_le continuous_const qPoly.continuous.norm).inter
        (isClosed_le qPoly.continuous.norm continuous_const)
    exact (isCompact_qLe R).of_isClosed_subset hcl (fun _ hz => hz.2)
  have hAcol_ne : Acol.Nonempty := ⟨1, by rw [norm_qVal_one]; exact hrho_lt1.le,
    by rw [norm_qVal_one]; exact hR_gt1.le⟩
  obtain ⟨z2, hz2_mem, hz2_min⟩ :=
    hAcol_comp.exists_isMinOn hAcol_ne (continuous_id.sub continuous_const).norm.continuousOn
  set da : ℝ := ‖z2 - aPt‖
  have hda_pos : 0 < da := by
    apply norm_pos_iff.mpr
    intro h
    have h1 : z2 = aPt := sub_eq_zero.mp h
    have h2 := hz2_mem.1
    rw [h1] at h2
    linarith
  -- Choose N large enough for all 6 conditions
  have hN1 : ∀ᶠ N : ℕ in atTop, f.natDegree + 2 ≤ 3 * N ∧ d + 2 ≤ N := by
    filter_upwards [eventually_ge_atTop (max (f.natDegree + 2) (d + 2))] with N hN
    have h1 : f.natDegree + 2 ≤ N := le_trans (le_max_left _ _) hN
    have h2 : d + 2 ≤ N := le_trans (le_max_right _ _) hN
    exact ⟨by omega, h2⟩
  have hN2 : ∀ᶠ N : ℕ in atTop, rho ^ (N - 1) * Mq < mf := by
    have ht0 := tendsto_pow_atTop_nhds_zero_of_lt_one hrho_pos.le hrho_lt1
    have ht1 : Tendsto (fun N : ℕ => rho ^ (N - 1) * Mq) atTop (nhds 0) := by
      have hsub : Tendsto (fun N : ℕ => N - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩
      simpa [Function.comp] using (ht0.comp hsub).mul_const Mq
    exact (tendsto_order.mp ht1).2 mf hmf_pos
  have hN3 : ∀ᶠ N : ℕ in atTop, Cf * (R⁻¹) ^ (N - 1 - d) < cq := by
    have hRi0 : 0 ≤ R⁻¹ := inv_nonneg.mpr (by linarith)
    have hRi1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR_gt1
    have ht0 := tendsto_pow_atTop_nhds_zero_of_lt_one hRi0 hRi1
    have ht1 : Tendsto (fun N : ℕ => Cf * (R⁻¹) ^ (N - 1 - d)) atTop (nhds 0) := by
      have hsub : Tendsto (fun N : ℕ => N - 1 - d) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + d + 1, fun a ha => by omega⟩
      simpa [Function.comp] using (ht0.comp hsub).const_mul Cf
    exact (tendsto_order.mp ht1).2 cq hcq_pos
  have hN4 : ∀ᶠ N : ℕ in atTop,
      ‖qVal aPt‖ ^ (N - 1) * ‖qPoly.derivative.eval aPt‖ < (L2 - 1) / 2 := by
    have ht0 := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (qVal aPt)) norm_qVal_aPt_lt_one
    have ht1 : Tendsto (fun N : ℕ => ‖qVal aPt‖ ^ (N - 1) * ‖qPoly.derivative.eval aPt‖) atTop (nhds 0) := by
      have hsub : Tendsto (fun N : ℕ => N - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩
      simpa [Function.comp] using (ht0.comp hsub).mul_const ‖qPoly.derivative.eval aPt‖
    exact (tendsto_order.mp ht1).2 ((L2 - 1) / 2) (by linarith)
  have hN5 : ∀ᶠ N : ℕ in atTop,
      (R * Mfd / cq + 1) / ((N : ℝ) * da) < (L2 - 1) / 2 := by
    have ht0 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun N : ℕ => (R * Mfd / cq + 1) / da * ((N : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using ht0.const_mul ((R * Mfd / cq + 1) / da)
    filter_upwards [(tendsto_order.mp ht1).2 ((L2 - 1) / 2) (by linarith)] with N hN
    have heq : (R * Mfd / cq + 1) / ((N : ℝ) * da) = (R * Mfd / cq + 1) / da * ((N : ℝ))⁻¹ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv]; ring
    linarith only [hN, heq]
  obtain ⟨N, ⟨⟨⟨⟨⟨hdegN, hdN⟩, hNin⟩, hNout⟩, hNa⟩, hNcol⟩⟩ :=
    ((((hN1.and hN2).and hN3).and hN4).and hN5).exists
  have hN_pos : 1 ≤ N := by omega
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let PN : ℂ[X] :=
    f + C ((N : ℂ)⁻¹) * (qPoly ^ N - C (qVal aPt ^ N))
  have hPN_deg : 2 ≤ PN.degree := by
    have hqN : (qPoly ^ N).natDegree = 3 * N := by
      rw [natDegree_pow, qPoly_natDegree]; ring
    have hsub_deg : (qPoly ^ N - C (qVal aPt ^ N)).natDegree = 3 * N := by
      rw [natDegree_sub_eq_left_of_natDegree_lt
        (by rw [natDegree_C, hqN]; omega), hqN]
    have hsub_ne : qPoly ^ N - C (qVal aPt ^ N) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hsub_deg; omega
    have hC_ne : (C ((N : ℂ)⁻¹) : ℂ[X]) ≠ 0 :=
      C_ne_zero.mpr (inv_ne_zero hN_ne)
    have hmul_deg : (C ((N : ℂ)⁻¹) * (qPoly ^ N - C (qVal aPt ^ N))).natDegree =
        3 * N := by
      rw [natDegree_mul hC_ne hsub_ne, natDegree_C, zero_add, hsub_deg]
    have hPN_nat : PN.natDegree = 3 * N := by
      rw [natDegree_add_eq_right_of_natDegree_lt]
      rw [hmul_deg]; omega
    have hPN_ne : PN ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hPN_nat; omega
    rw [degree_eq_natDegree hPN_ne, hPN_nat]
    exact_mod_cast (by omega : 2 ≤ 3 * N)
  have hPN_deriv : ∀ z : ℂ,
      PN.derivative.eval z = f.derivative.eval z + qVal z ^ (N - 1) * qPoly.derivative.eval z := by
    intro z
    simp only [PN, derivative_add, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_sub, sub_zero, derivative_pow,
      eval_add, eval_mul, eval_C,
      eval_pow, qVal]
    have h1 : (N : ℂ)⁻¹ * ((N : ℂ) * (qPoly.eval z ^ (N - 1) * qPoly.derivative.eval z)) =
        qPoly.eval z ^ (N - 1) * qPoly.derivative.eval z := by
      field_simp [hN_ne]
    linear_combination h1
  refine ⟨PN, hPN_deg, fun c hc => ?_⟩
  have hc_eq : f.derivative.eval c + qVal c ^ (N - 1) * qPoly.derivative.eval c = 0 := by
    rw [← hPN_deriv c]; exact hc
  have hfc_norm : ‖f.derivative.eval c‖ = ‖qVal c‖ ^ (N - 1) * ‖qPoly.derivative.eval c‖ := by
    have h1 : f.derivative.eval c = -(qVal c ^ (N - 1) * qPoly.derivative.eval c) := by
      linear_combination hc_eq
    rw [h1, norm_neg, norm_mul, norm_pow]
  have hc_not_in : ¬ ‖qVal c‖ ≤ rho := by
    intro hle
    have h1 : mf ≤ ‖f.derivative.eval c‖ := hz1_min hle
    have h2 : ‖qVal c‖ ^ (N - 1) * ‖qPoly.derivative.eval c‖ ≤ rho ^ (N - 1) * Mq :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle (N - 1)) (hMq c hle)
        (norm_nonneg _) (pow_nonneg hrho_pos.le _)
    linarith
  have hc_not_out : ¬ R ≤ ‖qVal c‖ := by
    intro hge
    have hge1 : 1 ≤ ‖qVal c‖ := hR_gt1.le.trans hge
    have hge_rho : rho ≤ ‖qVal c‖ := (hrho_lt1.le.trans hR_gt1.le).trans hge
    have hupper : ‖f.derivative.eval c‖ ≤ Cf * ‖qVal c‖ ^ d := hCf c hge1
    have hq_pos : 0 < ‖qVal c‖ := lt_of_lt_of_le (by norm_num) hge1
    have hpow_split : ‖qVal c‖ ^ (N - 1) = ‖qVal c‖ ^ (N - 1 - d) * ‖qVal c‖ ^ d := by
      rw [← pow_add]; congr 1; omega
    have hpow_ge : R ^ (N - 1 - d) ≤ ‖qVal c‖ ^ (N - 1 - d) :=
      pow_le_pow_left₀ (by linarith) hge (N - 1 - d)
    have hlower : R ^ (N - 1 - d) * cq * ‖qVal c‖ ^ d ≤
        ‖qVal c‖ ^ (N - 1) * ‖qPoly.derivative.eval c‖ := by
      rw [hpow_split]
      have h1 : R ^ (N - 1 - d) * cq ≤ ‖qVal c‖ ^ (N - 1 - d) * ‖qPoly.derivative.eval c‖ :=
        mul_le_mul hpow_ge (hcq c hge_rho) hcq_pos.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq_pos.le d)
      linarith only [h2]
    have hqd_pos : 0 < ‖qVal c‖ ^ d := pow_pos hq_pos d
    have hcmp : R ^ (N - 1 - d) * cq ≤ Cf := by
      have h3 : (R ^ (N - 1 - d) * cq) * ‖qVal c‖ ^ d ≤ Cf * ‖qVal c‖ ^ d := by
        linarith only [hlower, hfc_norm, hupper]
      exact le_of_mul_le_mul_right h3 hqd_pos
    have hRpow_pos : 0 < R ^ (N - 1 - d) := pow_pos (by linarith) _
    have hinv : cq ≤ Cf * (R⁻¹) ^ (N - 1 - d) := by
      have h1 := mul_le_mul_of_nonneg_right hcmp (inv_nonneg.mpr hRpow_pos.le)
      rw [inv_pow]
      have hl : R ^ (N - 1 - d) * cq * (R ^ (N - 1 - d))⁻¹ = cq := by
        field_simp [hRpow_pos.ne']
      linarith only [h1, hl]
    linarith only [hinv, hNout]
  push Not at hc_not_in hc_not_out
  have hc_mem : c ∈ Acol := ⟨hc_not_in.le, hc_not_out.le⟩
  have hca_ge : da ≤ ‖c - aPt‖ := hz2_min hc_mem
  have hca_ne : c - aPt ≠ 0 := by
    intro h; rw [h, norm_zero] at hca_ge; linarith
  have hqcN_le : ‖qVal c ^ N‖ ≤ R * Mfd / cq := by
    have hpowN : qVal c ^ N = qVal c * qVal c ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      ring
    have hnormN : ‖qVal c ^ N‖ * ‖qPoly.derivative.eval c‖ = ‖qVal c‖ * ‖f.derivative.eval c‖ := by
      rw [hpowN, norm_mul, mul_assoc, norm_pow, ← hfc_norm]
    have h1 : ‖qVal c ^ N‖ * cq ≤ R * Mfd := by
      calc
        ‖qVal c ^ N‖ * cq ≤ ‖qVal c ^ N‖ * ‖qPoly.derivative.eval c‖ :=
          mul_le_mul_of_nonneg_left (hcq c hc_not_in.le) (norm_nonneg _)
        _ = ‖qVal c‖ * ‖f.derivative.eval c‖ := hnormN
        _ ≤ R * Mfd := mul_le_mul hc_not_out.le (hMfd c hc_not_out.le) (norm_nonneg _) (by linarith)
    exact (le_div_iff₀ hcq_pos).mpr h1
  have hqaN_le : ‖qVal aPt ^ N‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) norm_qVal_aPt_lt_one.le
  have hPNa : PN.eval aPt = 0 := by
    simp [PN, hfa, qVal]
  have hPNda : ‖PN.derivative.eval aPt‖ < (L2 + 1) / 2 := by
    rw [hPN_deriv aPt, hfda]
    calc
      ‖1 + qVal aPt ^ (N - 1) * qPoly.derivative.eval aPt‖
        ≤ ‖(1 : ℂ)‖ + ‖qVal aPt ^ (N - 1) * qPoly.derivative.eval aPt‖ := norm_add_le _ _
      _ = 1 + ‖qVal aPt‖ ^ (N - 1) * ‖qPoly.derivative.eval aPt‖ := by simp [norm_pow]
      _ < 1 + (L2 - 1) / 2 := by linarith
      _ = (L2 + 1) / 2 := by ring
  have herr_col : ‖((N : ℂ)⁻¹ * (qVal c ^ N - qVal aPt ^ N)) / (c - aPt)‖ < (L2 - 1) / 2 := by
    rw [norm_div, norm_mul, norm_inv, norm_natCast]
    have hnum : ‖qVal c ^ N - qVal aPt ^ N‖ ≤ R * Mfd / cq + 1 := by
      calc
        ‖qVal c ^ N - qVal aPt ^ N‖ ≤ ‖qVal c ^ N‖ + ‖qVal aPt ^ N‖ := norm_sub_le _ _
        _ ≤ R * Mfd / cq + 1 := add_le_add hqcN_le hqaN_le
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hstep : (N : ℝ)⁻¹ * ‖qVal c ^ N - qVal aPt ^ N‖ / ‖c - aPt‖ ≤
        (R * Mfd / cq + 1) / ((N : ℝ) * da) := by
      have hrew : (N : ℝ)⁻¹ * ‖qVal c ^ N - qVal aPt ^ N‖ / ‖c - aPt‖ =
          ‖qVal c ^ N - qVal aPt ^ N‖ / ((N : ℝ) * ‖c - aPt‖) := by
        field_simp [hN_rpos.ne', (norm_pos_iff.mpr hca_ne).ne']
      rw [hrew]
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (mul_le_mul_of_nonneg_left hca_ge hN_rpos.le)
    exact lt_of_le_of_lt hstep hNcol
  have hquot_ge : (L2 + 1) / 2 < ‖PN.eval aPt - PN.eval c‖ / ‖aPt - c‖ := by
    have h1 : ‖PN.eval aPt - PN.eval c‖ / ‖aPt - c‖ = ‖PN.eval c / (c - aPt)‖ := by
      rw [hPNa, zero_sub, norm_neg, norm_sub_rev aPt c, norm_div]
    rw [h1]
    have h2 : PN.eval c / (c - aPt) =
        f.eval c / (c - aPt) + ((N : ℂ)⁻¹ * (qVal c ^ N - qVal aPt ^ N)) / (c - aPt) := by
      simp only [PN, eval_add, eval_mul, eval_C,
        eval_sub, eval_pow, qVal]
      ring
    rw [h2]
    have h3 : ‖f.eval c / (c - aPt)‖ -
        ‖((N : ℂ)⁻¹ * (qVal c ^ N - qVal aPt ^ N)) / (c - aPt)‖ ≤
        ‖f.eval c / (c - aPt) + ((N : ℂ)⁻¹ * (qVal c ^ N - qVal aPt ^ N)) / (c - aPt)‖ := by
      have := norm_sub_norm_le (f.eval c / (c - aPt))
        (-(((N : ℂ)⁻¹ * (qVal c ^ N - qVal aPt ^ N)) / (c - aPt)))
      simpa using this
    have h4 : L2 ≤ ‖f.eval c / (c - aPt)‖ := hcollar c hc_not_in.le hc_not_out.le
    linarith
  exact lt_trans hPNda hquot_ge

end SmaleMeanValueRefute

theorem Conjectures.Cuts.Refute84a4613353cc6f8a3f56f691 : ¬ (by
  classical
  exact
    ∀ p : Polynomial ℂ, 2 ≤ p.degree → ∀ z : ℂ, ∃ c : ℂ, p.derivative.eval c = 0 ∧ ‖p.eval z - p.eval c‖ / ‖z-c‖ ≤ ‖p.derivative.eval z‖) := by
  intro h
  obtain ⟨p, hp_deg, hp_gt⟩ := SmaleMeanValueRefute.refutation_main
  obtain ⟨c, hc_crit, hc_le⟩ := h p hp_deg SmaleMeanValueRefute.aPt
  exact not_lt_of_ge hc_le (hp_gt c hc_crit)
