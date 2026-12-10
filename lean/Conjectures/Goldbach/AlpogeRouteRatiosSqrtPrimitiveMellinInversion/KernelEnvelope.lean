import Mathlib

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope

open Complex Real Set Filter MeasureTheory Metric
open scoped Topology Classical

/-! ### Section 1: Explicit Gamma strip bound for 1 <= Re z <= 2 -/

private lemma real_Gamma_two : Real.Gamma 2 = 1 := by
  have h2 : (2 : ℝ) = 1 + 1 := by norm_num
  rw [h2, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, mul_one]

private lemma complex_Gamma_two : Complex.Gamma 2 = 1 := by
  have h2 : (2 : ℂ) = 1 + 1 := by norm_num
  rw [h2, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]

private lemma real_Gamma_le_one {x : ℝ} (hx0 : 1 ≤ x) (hx1 : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  let a : ℝ := 2 - x
  let b : ℝ := x - 1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hcomb : a • (1 : ℝ) + b • (2 : ℝ) = x := by
    simp only [smul_eq_mul, a, b]
    ring
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul, Real.Gamma_one, real_Gamma_two, mul_one, mul_one, hab] at hconv
  exact hconv

private lemma norm_Gamma_one_add_mul_I_le (y : ℝ) :
    ‖Complex.Gamma (1 + (y : ℂ) * I)‖ ≤
      Real.sqrt (1 + 2 * Real.pi * |y|) * Real.exp (-(Real.pi / 2) * |y|) := by
  by_cases hy : y = 0
  · subst hy
    simp [Complex.Gamma_one]
  · set t : ℝ := Real.pi * |y|
    have ht : 0 < t := mul_pos Real.pi_pos (abs_pos.mpr hy)
    have hconj :
        Complex.Gamma (1 - (y : ℂ) * I) = starRingEnd ℂ (Complex.Gamma (1 + (y : ℂ) * I)) := by
      rw [← Complex.Gamma_conj]
      congr 1
      simp [sub_eq_add_neg]
    have hsq : ‖Complex.Gamma (1 + (y : ℂ) * I)‖ ^ 2 =
        ‖Complex.Gamma (1 + (y : ℂ) * I) * Complex.Gamma (1 - (y : ℂ) * I)‖ := by
      rw [hconj, Complex.mul_conj', norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
    have href : Complex.Gamma (1 + (y : ℂ) * I) * Complex.Gamma (1 - (y : ℂ) * I) =
        ((y : ℂ) * I) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * I))) := by
      rw [add_comm (1 : ℂ), Complex.Gamma_add_one _ hyI, mul_assoc,
        Complex.Gamma_mul_Gamma_one_sub]
    have hsin : Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * I)) =
        ((Real.sinh (Real.pi * y) : ℝ) : ℂ) * I := by
      have harg : (Real.pi : ℂ) * ((y : ℂ) * I) = ((Real.pi * y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, Complex.sin_mul_I, Complex.ofReal_sinh]
    have hnorm_eq : ‖Complex.Gamma (1 + (y : ℂ) * I)‖ ^ 2 = t / Real.sinh t := by
      rw [hsq, href, hsin, norm_mul, norm_mul, norm_div, norm_mul,
        Complex.norm_I, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      have hsinh_abs : |Real.sinh (Real.pi * y)| = Real.sinh t := by
        rcases le_total 0 y with h | h
        · have hpy : 0 ≤ Real.pi * y := mul_nonneg Real.pi_pos.le h
          rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hpy),
            show t = Real.pi * y by simp [t, abs_of_nonneg h]]
        · have hpy : Real.pi * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h
          rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr hpy), ← Real.sinh_neg,
            show -(Real.pi * y) = t by simp [t, abs_of_nonpos h]]
      rw [hsinh_abs, mul_div_assoc', mul_comm |y| Real.pi]
    have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hbound_sq : t / Real.sinh t ≤ (1 + 2 * t) * Real.exp (-t) := by
      rw [div_le_iff₀ hsinh_pos]
      have h2e : 0 < 2 * Real.exp (2 * t) := by positivity
      have hexp_add : 1 + 2 * t ≤ Real.exp (2 * t) := by
        linarith [Real.add_one_le_exp (2 * t)]
      have hmul_id : 2 * Real.sinh t * Real.exp t = Real.exp (2 * t) - 1 := by
        rw [Real.sinh_eq]
        have h1 : Real.exp t * Real.exp t = Real.exp (2 * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-t) * Real.exp t = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      have hprod_eq : (1 + 2 * t) * Real.exp (-t) * Real.sinh t * (2 * Real.exp (2 * t)) =
          (1 + 2 * t) * (Real.exp (2 * t) - 1) := by
        have h1 : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          (1 + 2 * t) * Real.exp (-t) * Real.sinh t * (2 * Real.exp (2 * t))
              = (1 + 2 * t) * (2 * Real.sinh t * (Real.exp (-t) * Real.exp (2 * t))) := by ring
          _ = (1 + 2 * t) * (2 * Real.sinh t * Real.exp t) := by rw [h1]
          _ = (1 + 2 * t) * (Real.exp (2 * t) - 1) := by rw [hmul_id]
      have hineq : t * (2 * Real.exp (2 * t)) ≤
          (1 + 2 * t) * Real.exp (-t) * Real.sinh t * (2 * Real.exp (2 * t)) := by
        rw [hprod_eq]
        nlinarith
      exact le_of_mul_le_mul_right hineq h2e
    have hsq_le : ‖Complex.Gamma (1 + (y : ℂ) * I)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * t) * Real.exp (-(t / 2))) ^ 2 := by
      rw [hnorm_eq, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have he : (2 : ℕ) * -(t / 2) = -t := by push_cast; ring
      rw [he]
      exact hbound_sq
    have hrhs_nn : 0 ≤ Real.sqrt (1 + 2 * t) * Real.exp (-(t / 2)) := by positivity
    have hmain : ‖Complex.Gamma (1 + (y : ℂ) * I)‖ ≤
        Real.sqrt (1 + 2 * t) * Real.exp (-(t / 2)) := by
      nlinarith [norm_nonneg (Complex.Gamma (1 + (y : ℂ) * I))]
    have h1 : 1 + 2 * t = 1 + 2 * Real.pi * |y| := by dsimp [t]; ring
    have h2 : -(t / 2) = -(Real.pi / 2) * |y| := by dsimp [t]; ring
    rwa [h1, h2] at hmain

private lemma norm_one_add_mul_I (y : ℝ) :
    ‖(1 : ℂ) + (y : ℂ) * I‖ = Real.sqrt (1 + |y| ^ 2) := by
  have hsq : ‖(1 : ℂ) + (y : ℂ) * I‖ ^ 2 = 1 + |y| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_Gamma_two_add_mul_I_le (y : ℝ) :
    ‖Complex.Gamma (2 + (y : ℂ) * I)‖ ≤
      (Real.sqrt (1 + |y| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |y|)) *
        Real.exp (-(Real.pi / 2) * |y|) := by
  have h1y_ne : (1 : ℂ) + (y : ℂ) * I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have h2y : (2 : ℂ) + (y : ℂ) * I = (1 + (y : ℂ) * I) + 1 := by ring
  rw [h2y, Complex.Gamma_add_one _ h1y_ne, norm_mul, norm_one_add_mul_I]
  calc
    Real.sqrt (1 + |y| ^ 2) * ‖Complex.Gamma (1 + (y : ℂ) * I)‖
        ≤ Real.sqrt (1 + |y| ^ 2) *
            (Real.sqrt (1 + 2 * Real.pi * |y|) * Real.exp (-(Real.pi / 2) * |y|)) :=
          mul_le_mul_of_nonneg_left (norm_Gamma_one_add_mul_I_le y) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (1 + |y| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |y|)) *
          Real.exp (-(Real.pi / 2) * |y|) := by ring

private lemma norm_Gamma_strip_one_two_le {z : ℂ} (hz0 : 1 ≤ z.re) (hz1 : z.re ≤ 2) :
    ‖Complex.Gamma z‖ ≤
      (Real.sqrt (1 + |z.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |z.im|)) *
        Real.exp (-(Real.pi / 2) * |z.im|) := by
  have hstrip : ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖ := by
    rcases eq_or_lt_of_le hz1 with hxeq | hxlt
    · have hz_eq : z = 2 + (z.im : ℂ) * I := by
        apply Complex.ext <;> simp [hxeq]
      conv_lhs => rw [hz_eq]
    · set x : ℝ := z.re
      set v : ℂ := ((2 - x : ℝ) : ℂ)
      have hx_pos : 0 < x := by dsimp [x]; linarith
      have hv_pos : 0 < v.re := by simp [v, x]; linarith
      have hzv : z + v = 2 + (z.im : ℂ) * I := by
        apply Complex.ext <;> simp [v, x]
      have hxv : (x : ℂ) + v = 2 := by
        apply Complex.ext <;> simp [v, x]
      have hbeta1 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := z) (t := v) hx_pos hv_pos
      have hbeta2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (x : ℂ)) (t := v)
        (by simpa using hx_pos) hv_pos
      rw [hzv] at hbeta1
      rw [hxv, complex_Gamma_two, one_mul] at hbeta2
      have hbeta_le : ‖Complex.betaIntegral z v‖ ≤ ‖Complex.betaIntegral (x : ℂ) v‖ := by
        unfold Complex.betaIntegral
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        have hconv : IntegrableOn (fun t : ℝ => t ^ (x - 1) * (1 - t) ^ (1 - x)) (Ioo (0 : ℝ) 1) := by
          have hb := (Complex.betaIntegral_convergent (u := (x : ℂ)) (v := v)
            (by simpa using hx_pos) hv_pos).1.mono_set Ioo_subset_Ioc_self
          have hnorm_eq : EqOn
              (fun t : ℝ => ‖(t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ (v - 1)‖)
              (fun t : ℝ => t ^ (x - 1) * (1 - t) ^ (1 - x)) (Ioo (0 : ℝ) 1) := by
            intro t ht
            have ht0 : 0 < t := ht.1
            have h1t : 0 < 1 - t := sub_pos.mpr ht.2
            have h1tc : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
            dsimp only
            rw [norm_mul, h1tc, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
              Complex.norm_cpow_eq_rpow_re_of_pos h1t]
            have hvre : (v - 1).re = 1 - x := by simp [v]; ring
            simp [hvre]
          exact IntegrableOn.congr_fun hb.norm hnorm_eq measurableSet_Ioo
        have hreal_eq : (∫ t in Ioo (0 : ℝ) 1,
            (t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ (v - 1)) =
            ((∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (1 - x) : ℝ) : ℂ) := by
          calc
            (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ (v - 1))
                = ∫ t in Ioo (0 : ℝ) 1, ((t ^ (x - 1) * (1 - t) ^ (1 - x) : ℝ) : ℂ) := by
                  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
                  have ht0 : 0 < t := ht.1
                  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
                  have h1tc : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
                  have hv1 : v - 1 = ((1 - x : ℝ) : ℂ) := by simp [v]; ring
                  have hx1' : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
                  rw [h1tc, hx1', hv1, ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_cpow h1t.le,
                    Complex.ofReal_mul]
            _ = ((∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (1 - x) : ℝ) : ℂ) :=
                  integral_ofReal
        have hint_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (1 - x) :=
          setIntegral_nonneg measurableSet_Ioo fun t ht =>
            mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
        rw [hreal_eq, Complex.norm_real, Real.norm_of_nonneg hint_nn]
        refine norm_integral_le_of_norm_le hconv ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht0 : 0 < t := ht.1
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have h1tc : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
        have hvre : (v - 1).re = 1 - x := by simp [v]; ring
        rw [norm_mul, h1tc, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
          Complex.norm_cpow_eq_rpow_re_of_pos h1t]
        simp [hvre, x]
      have hgv_pos : 0 < ‖Complex.Gamma v‖ :=
        norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hv_pos)
      have hmul_le : ‖Complex.Gamma z‖ * ‖Complex.Gamma v‖ ≤
          (‖Complex.Gamma (x : ℂ)‖ * ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖) * ‖Complex.Gamma v‖ := by
        calc
          ‖Complex.Gamma z‖ * ‖Complex.Gamma v‖
              = ‖Complex.Gamma z * Complex.Gamma v‖ := (norm_mul _ _).symm
          _ = ‖Complex.Gamma (2 + (z.im : ℂ) * I) * Complex.betaIntegral z v‖ := by rw [hbeta1]
          _ = ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖ * ‖Complex.betaIntegral z v‖ := norm_mul _ _
          _ ≤ ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖ * ‖Complex.betaIntegral (x : ℂ) v‖ :=
                mul_le_mul_of_nonneg_left hbeta_le (norm_nonneg _)
          _ = ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖ * (‖Complex.Gamma (x : ℂ)‖ * ‖Complex.Gamma v‖) := by
                rw [← hbeta2, norm_mul]
          _ = (‖Complex.Gamma (x : ℂ)‖ * ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖) * ‖Complex.Gamma v‖ := by
                ring
      have hg_le : ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (x : ℂ)‖ * ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖ :=
        le_of_mul_le_mul_right hmul_le hgv_pos
      have hgx : ‖Complex.Gamma (x : ℂ)‖ ≤ 1 := by
        rw [Complex.Gamma_ofReal, Complex.norm_real,
          Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx_pos).le]
        exact real_Gamma_le_one hz0 hz1
      calc
        ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (x : ℂ)‖ * ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖ := hg_le
        _ ≤ 1 * ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖ :=
              mul_le_mul_of_nonneg_right hgx (norm_nonneg _)
        _ = ‖Complex.Gamma (2 + (z.im : ℂ) * I)‖ := one_mul _
  exact hstrip.trans (norm_Gamma_two_add_mul_I_le z.im)

/-! ### Section 2: Selector definition, regularity, and Mellin cancellation -/

noncomputable def selSinc (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

noncomputable def selW (x : ℝ) : ℂ :=
  ((Real.exp (20 * (1 - x)) * (selSinc x) ^ 2 : ℝ) : ℂ)

noncomputable def Wfn (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    Complex.Gamma (s + t + 1) * mellin selW (s + t + 1)

lemma selSinc_eq_sinc (x : ℝ) : selSinc x = Real.sinc (Real.pi * (x - 1)) := by
  by_cases hx : x = 1
  · subst hx
    simp [selSinc]
  · have harg : Real.pi * (x - 1) ≠ 0 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx)
    simp [selSinc, hx, Real.sinc_of_ne_zero harg]

lemma ofReal_selW_re (x : ℝ) : ((selW x).re : ℂ) = selW x := by
  unfold selW
  rw [Complex.ofReal_re]

lemma selW_continuous : Continuous selW := by
  have heq : selW = fun x : ℝ =>
      ((Real.exp (20 * (1 - x)) * Real.sinc (Real.pi * (x - 1)) ^ 2 : ℝ) : ℂ) := by
    funext x
    simp [selW, selSinc_eq_sinc]
  rw [heq]
  fun_prop

lemma selW_norm_le (x : ℝ) : ‖selW x‖ ≤ Real.exp (20 * (1 - x)) := by
  rw [selW, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), selSinc_eq_sinc]
  have hs := Real.abs_sinc_le_one (Real.pi * (x - 1))
  have hs2 : Real.sinc (Real.pi * (x - 1)) ^ 2 ≤ 1 := by
    rw [abs_le] at hs
    nlinarith
  exact (mul_le_mul_of_nonneg_left hs2 (Real.exp_pos _).le).trans_eq (mul_one _)

private lemma selW_top : selW =O[atTop] (fun x : ℝ => Real.exp (-20 * x)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp 20, Eventually.of_forall fun x => ?_⟩
  rw [Real.norm_eq_abs, Real.abs_exp]
  calc
    ‖selW x‖ ≤ Real.exp (20 * (1 - x)) := selW_norm_le x
    _ = Real.exp 20 * Real.exp (-20 * x) := by rw [← Real.exp_add]; congr 1; ring

private lemma selW_bot : selW =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp 20, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  simp only [neg_zero, Real.rpow_zero, Real.norm_eq_abs, abs_one, mul_one]
  exact (selW_norm_le x).trans (Real.exp_le_exp.mpr (by linarith))

lemma selW_mellin_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mellin selW) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 20)
    (selW_continuous.locallyIntegrable.locallyIntegrableOn _) selW_top selW_bot hs

lemma selW_mellin_convergent {s : ℂ} (hs : 0 < s.re) : MellinConvergent selW s :=
  mellinConvergent_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 20)
    (selW_continuous.locallyIntegrable.locallyIntegrableOn _) selW_top selW_bot hs

private lemma sinc_integral (r : ℝ) :
    (∫ t in (-1 : ℝ)..1, Complex.exp (((r * t : ℝ) : ℂ) * Complex.I)) = 2 * (Real.sinc r : ℂ) := by
  by_cases hr : r = 0
  · norm_num [hr]
  · rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hr]
    simp only [mul_neg, mul_one, integral_exp_mul_I_eq_sinc, Complex.real_smul,
      Complex.ofReal_inv]
    field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr]

private lemma selector_double_integral (x : ℝ) :
    selW x = Complex.exp (20 * (1 - (x : ℂ))) / 4 *
      ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
        Complex.exp (((Real.pi * (x - 1) * (t + u) : ℝ) : ℂ) * Complex.I) := by
  have hprod :
      (∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
        Complex.exp (((Real.pi * (x - 1) * (t + u) : ℝ) : ℂ) * Complex.I)) =
        (2 * (Real.sinc (Real.pi * (x - 1)) : ℂ)) ^ 2 := by
    have he (t u : ℝ) :
        Complex.exp (((Real.pi * (x - 1) * (t + u) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.pi * (x - 1) * t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((Real.pi * (x - 1) * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [he, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_mul_const, sinc_integral]
    ring
  rw [hprod]
  unfold selW
  rw [selSinc_eq_sinc]
  push_cast
  ring

private noncomputable def lapKernel (s r : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s - 1) * Complex.exp (-r * x)

private lemma norm_lapKernel (s r : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖lapKernel s r x‖ = x ^ (s.re - 1) * Real.exp (-r.re * x) := by
  rw [lapKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
  simp [Complex.mul_re]

private lemma lapKernel_integrable {s r : ℂ} (hs : 0 < s.re) (hr : 0 < r.re) :
    IntegrableOn (lapKernel s r) (Ioi 0) := by
  have hb : IntegrableOn (fun x : ℝ => x ^ (s.re - 1) * Real.exp (-r.re * x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (by linarith : -1 < s.re - 1) (by norm_num : (0 : ℝ) < 1) hr
  apply hb.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold lapKernel
    exact ((continuousAt_cpow_const (a := (x : ℂ)) (b := s - 1) (Or.inl hx)).comp
      Complex.continuous_ofReal.continuousAt).mul (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (norm_lapKernel s r hx).le

private noncomputable def lapTransform (s r : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, lapKernel s r x

private lemma lapKernel_derivative (s r : ℂ) (x : ℝ) :
    HasDerivAt (fun z : ℂ => lapKernel s z x) (-(x : ℂ) * lapKernel s r x) r := by
  have hd := (((hasDerivAt_id r).neg.mul_const (x : ℂ)).cexp).const_mul ((x : ℂ) ^ (s - 1))
  convert hd using 1
  · ext z
    simp [lapKernel]
  · simp only [lapKernel, Pi.neg_apply, id_eq]
    ring

private lemma lapTransform_differentiable {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ (lapTransform s) {r : ℂ | 0 < r.re} := by
  intro r hr
  change 0 < r.re at hr
  have hb : IntegrableOn (fun x : ℝ => x ^ s.re * Real.exp (-(r.re / 2) * x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (by linarith : -1 < s.re) (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < r.re / 2)
  have hmeas (z : ℂ) : AEStronglyMeasurable (lapKernel s z) (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold lapKernel
    exact ((continuousAt_cpow_const (a := (x : ℂ)) (b := s - 1) (Or.inl hx)).comp
      Complex.continuous_ofReal.continuousAt).mul (by fun_prop)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z : ℂ => lapKernel s z) (F' := fun z x => -(x : ℂ) * lapKernel s z x)
    (s := {z : ℂ | r.re / 2 < z.re})
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp; linarith))
    (Eventually.of_forall hmeas) (lapKernel_integrable hs hr)
    ((Complex.continuous_ofReal.neg).aestronglyMeasurable.mul (hmeas r))
    (bound := fun x : ℝ => x ^ s.re * Real.exp (-(r.re / 2) * x)) ?_ hb ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z hz
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le, norm_lapKernel s z hx]
    have hp : x * x ^ (s.re - 1) = x ^ s.re := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]
      congr 1
      ring
    rw [← mul_assoc, hp]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hz.le) hx.le
  · exact Eventually.of_forall fun x => fun z _ => lapKernel_derivative s z x

private lemma lapTransform_eq {s r : ℂ} (hs : 0 < s.re) (hr : 0 < r.re) :
    lapTransform s r = r ^ (-s) * Complex.Gamma s := by
  have hU : IsOpen {r : ℂ | 0 < r.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (lapTransform s) {r : ℂ | 0 < r.re} :=
    (lapTransform_differentiable hs).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun r : ℂ => r ^ (-s) * Complex.Gamma s) {r : ℂ | 0 < r.re} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (((differentiableAt_id).cpow_const (Or.inl hz)).mul_const _).differentiableWithinAt
  have hre (a : ℝ) (ha : 0 < a) : lapTransform s (a : ℂ) = (a : ℂ) ^ (-s) * Complex.Gamma s := by
    unfold lapTransform lapKernel
    simp_rw [neg_mul]
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs ha, one_div, Complex.cpow_neg,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne)]
  have hlim : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc : (1 : ℂ) ∈ closure ({z : ℂ | lapTransform s z = z ^ (-s) * Complex.Gamma s} \ {1}) := by
    apply mem_closure_of_tendsto (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)
    exact Eventually.of_forall fun n => by
      constructor
      · exact hre _ (by positivity)
      · change ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ (1 : ℂ)
        apply ne_of_apply_ne Complex.re
        change 1 + 1 / ((n : ℝ) + 1) ≠ 1
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
  exact (hf.eqOn_of_preconnected_of_mem_closure hg
    (convex_halfSpace_re_gt (r := 0)).isPreconnected (by norm_num) hc) hr

private noncomputable def osc (v x : ℝ) : ℂ :=
  Complex.exp ((v : ℂ) * Complex.I * ((x : ℂ) - 1))

private lemma osc_norm (v x : ℝ) : ‖osc v x‖ = 1 := by
  rw [osc, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private lemma oscillatory_kernel_eq (s : ℂ) (v x : ℝ) :
    lapKernel s 20 x * osc v x =
      Complex.exp (-(v : ℂ) * Complex.I) * lapKernel s (20 - (v : ℂ) * Complex.I) x := by
  unfold lapKernel osc
  simp only [mul_assoc]
  rw [← Complex.exp_add]
  calc
    _ = (x : ℂ) ^ (s - 1) * (Complex.exp (-(v : ℂ) * Complex.I) *
          Complex.exp (-(20 - (v : ℂ) * Complex.I) * (x : ℂ))) := by
        rw [← Complex.exp_add]
        congr 2
        ring
    _ = _ := by ring

private lemma oscillatory_transform {s : ℂ} (hs : 0 < s.re) (v : ℝ) :
    (∫ x : ℝ in Ioi 0, lapKernel s 20 x * osc v x) =
      Complex.exp (-(v : ℂ) * Complex.I) * (20 - (v : ℂ) * Complex.I) ^ (-s) * Complex.Gamma s := by
  simp_rw [oscillatory_kernel_eq]
  rw [MeasureTheory.integral_const_mul]
  change Complex.exp (-(v : ℂ) * Complex.I) * lapTransform s (20 - (v : ℂ) * Complex.I) = _
  rw [lapTransform_eq hs (by norm_num)]
  ring

private lemma oscillatory_fubini {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {v : α → ℝ} (hv : Measurable v) {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ in Ioi 0, lapKernel s 20 x * (∫ y, osc (v y) x ∂μ)) =
      ∫ y, Complex.exp (-(v y : ℂ) * Complex.I) * (20 - (v y : ℂ) * Complex.I) ^ (-s) *
        Complex.Gamma s ∂μ := by
  have hk : IntegrableOn (lapKernel s 20) (Ioi 0) := lapKernel_integrable hs (by norm_num)
  have hbase := hk.comp_snd μ
  have hm : Measurable (fun p : α × ℝ => osc (v p.1) p.2) := by
    unfold osc
    fun_prop
  have hint : Integrable (fun p : α × ℝ => lapKernel s 20 p.2 * osc (v p.1) p.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
    apply hbase.norm.mono' (hbase.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change ‖lapKernel s 20 p.2 * osc (v p.1) p.2‖ ≤ ‖lapKernel s 20 p.2‖
      rw [norm_mul, osc_norm, mul_one]
  rw [show (fun x : ℝ => lapKernel s 20 x * (∫ y, osc (v y) x ∂μ)) =
      (fun x : ℝ => ∫ y, lapKernel s 20 x * osc (v y) x ∂μ) from by
        funext x; exact (integral_const_mul _ _).symm]
  rw [← integral_integral_swap hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => oscillatory_transform hs (v y)

private noncomputable def boxMeas : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (-1) 1)).prod (volume.restrict (Ioc (-1) 1))

private instance : IsFiniteMeasure boxMeas := by
  unfold boxMeas
  infer_instance

private noncomputable def freq (p : ℝ × ℝ) : ℝ := Real.pi * (p.1 + p.2)

private lemma freq_measurable : Measurable freq := by
  unfold freq
  fun_prop

private lemma osc_integrable (x : ℝ) : Integrable (fun p => osc (freq p) x) boxMeas := by
  apply (integrable_const (1 : ℝ)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold osc freq
    fun_prop
  · exact Eventually.of_forall fun p => by rw [osc_norm]

private lemma selector_box (x : ℝ) :
    selW x = Complex.exp 20 / 4 * Complex.exp (-20 * (x : ℂ)) *
      (∫ p, osc (freq p) x ∂boxMeas) := by
  rw [selector_double_integral]
  have he (t u : ℝ) :
      Complex.exp (((Real.pi * (x - 1) * (t + u) : ℝ) : ℂ) * Complex.I) =
        osc (freq (t, u)) x := by
    unfold osc freq
    congr 1
    push_cast
    ring
  simp_rw [he, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← integral_prod _ (osc_integrable x)]
  have he' : Complex.exp (20 * (1 - (x : ℂ))) = Complex.exp 20 * Complex.exp (-20 * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he']
  unfold boxMeas
  ring

private noncomputable def rate (v : ℝ) : ℂ := 20 - (v : ℂ) * Complex.I

private lemma rate_re (v : ℝ) : (rate v).re = 20 := by simp [rate]
private lemma rate_im (v : ℝ) : (rate v).im = -v := by simp [rate]

private lemma rate_norm (v : ℝ) : 20 ≤ ‖rate v‖ := by
  have hh := Complex.re_le_norm (rate v)
  rwa [rate_re] at hh

private lemma freq_bound_ae : ∀ᵐ p ∂boxMeas, |freq p| ≤ 2 * Real.pi := by
  have hp : ∀ᵐ p ∂boxMeas, p ∈ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 := by
    unfold boxMeas
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hp] with p hp
  unfold freq
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have hab : |p.1 + p.2| ≤ 2 := abs_le.mpr ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
  nlinarith [Real.pi_pos]

private lemma boxMeas_mass : boxMeas.real Set.univ = 4 := by
  unfold boxMeas
  simp [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
  norm_num

private lemma rate_arg_le {v : ℝ} (hv : |v| ≤ 2 * Real.pi) :
    |(rate v).arg| ≤ Real.arctan (Real.pi / 10) := by
  have hre : 0 < (rate v).re := by rw [rate_re]; norm_num
  have hnz : rate v ≠ 0 := Complex.ne_zero_of_re_pos hre
  have hn_pos : 0 < ‖rate v‖ := norm_pos_iff.mpr hnz
  have hlt1 : -(Real.pi / 2) < (rate v).arg := by
    rw [Complex.arg_of_re_nonneg hre.le]
    have hsin : -1 < (rate v).im / ‖rate v‖ := by
      rw [lt_div_iff₀ hn_pos]
      have hsq : (rate v).im ^ 2 < ‖rate v‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, rate_re]
        nlinarith
      nlinarith [abs_lt_of_sq_lt_sq hsq hn_pos.le, neg_abs_le (rate v).im]
    exact Real.neg_pi_div_two_lt_arcsin.mpr hsin
  have hlt2 : (rate v).arg < Real.pi / 2 := by
    rw [Complex.arg_of_re_nonneg hre.le]
    have hsin : (rate v).im / ‖rate v‖ < 1 := by
      rw [div_lt_iff₀ hn_pos]
      have hsq : (rate v).im ^ 2 < ‖rate v‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, rate_re]
        nlinarith
      nlinarith [abs_lt_of_sq_lt_sq hsq hn_pos.le, le_abs_self (rate v).im]
    exact Real.arcsin_lt_pi_div_two.mpr hsin
  have htan : Real.tan (rate v).arg = -v / 20 := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hnz, rate_re, rate_im]
    field_simp [hn_pos.ne']
  have harg : (rate v).arg = Real.arctan (-v / 20) := by
    rw [← htan, Real.arctan_tan hlt1 hlt2]
  rw [harg]
  have habs : |Real.arctan (-v / 20)| = Real.arctan (|v| / 20) := by
    rcases le_total 0 v with h | h
    · have hle : Real.arctan (-v / 20) ≤ 0 := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono.monotone (show -v / 20 ≤ 0 by linarith)
      rw [abs_of_nonpos hle, ← Real.arctan_neg,
        show -(-v / 20) = |v| / 20 by rw [abs_of_nonneg h]; ring]
    · have hge : 0 ≤ Real.arctan (-v / 20) := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono.monotone (show 0 ≤ -v / 20 by linarith)
      rw [abs_of_nonneg hge, show -v / 20 = |v| / 20 by rw [abs_of_nonpos h]]
  rw [habs]
  exact Real.arctan_strictMono.monotone (by linarith)

private lemma rate_power_bound {v : ℝ} (hv : |v| ≤ 2 * Real.pi) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖(rate v) ^ (-z)‖ ≤ (20 : ℝ) ^ (-z.re) * Real.exp (Real.arctan (Real.pi / 10) * |z.im|) := by
  have hn := rate_norm v
  have hn0 : 0 < ‖rate v‖ := by linarith
  have hnz : rate v ≠ 0 := norm_pos_iff.mp hn0
  rw [Complex.norm_cpow_of_ne_zero hnz, Complex.neg_re, Complex.neg_im,
    mul_neg, Real.exp_neg, div_inv_eq_mul]
  have hp : ‖rate v‖ ^ (-z.re) ≤ (20 : ℝ) ^ (-z.re) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hn (neg_nonpos.mpr hz)
  have he : Real.exp ((rate v).arg * z.im) ≤ Real.exp (Real.arctan (Real.pi / 10) * |z.im|) := by
    apply Real.exp_le_exp.mpr
    calc
      (rate v).arg * z.im ≤ |(rate v).arg * z.im| := le_abs_self _
      _ = |(rate v).arg| * |z.im| := abs_mul _ _
      _ ≤ Real.arctan (Real.pi / 10) * |z.im| :=
            mul_le_mul_of_nonneg_right (rate_arg_le hv) (abs_nonneg _)
  exact mul_le_mul hp he (Real.exp_pos _).le (Real.rpow_nonneg (by norm_num) _)

private noncomputable def mixing (z : ℂ) : ℂ :=
  Complex.exp 20 / 4 *
    ∫ p, Complex.exp (-(freq p : ℂ) * Complex.I) * (rate (freq p)) ^ (-z) ∂boxMeas

private lemma mellin_selW {z : ℂ} (hz : 0 < z.re) :
    mellin selW z = mixing z * Complex.Gamma z := by
  have hf := oscillatory_fubini boxMeas freq_measurable hz
  unfold mellin
  simp only [smul_eq_mul]
  have he (x : ℝ) : (x : ℂ) ^ (z - 1) * selW x =
      (Complex.exp 20 / 4) * (lapKernel z 20 x * (∫ p, osc (freq p) x ∂boxMeas)) := by
    rw [selector_box]
    unfold lapKernel
    ring
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul, hf]
  unfold mixing rate
  rw [integral_mul_const]
  ring

private lemma norm_mixing_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖mixing z‖ ≤
      Real.exp 20 * (20 : ℝ) ^ (-z.re) * Real.exp (Real.arctan (Real.pi / 10) * |z.im|) := by
  have hint := norm_integral_le_of_norm_le_const (μ := boxMeas)
    (C := (20 : ℝ) ^ (-z.re) * Real.exp (Real.arctan (Real.pi / 10) * |z.im|))
    (f := fun p => Complex.exp (-(freq p : ℂ) * Complex.I) * (rate (freq p)) ^ (-z)) ?_
  · rw [boxMeas_mass] at hint
    unfold mixing
    rw [norm_mul, norm_div, Complex.norm_exp]
    simp only [show (20 : ℂ).re = 20 by norm_num, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    have hh := mul_le_mul_of_nonneg_left hint (show 0 ≤ Real.exp 20 / 4 by positivity)
    linarith
  · filter_upwards [freq_bound_ae] with p hp
    rw [norm_mul, Complex.norm_exp]
    have he : (-(freq p : ℂ) * Complex.I).re = 0 := by simp
    rw [he, Real.exp_zero, one_mul]
    exact rate_power_bound hp z hz

/-! ### Section 3: Kernel envelope, exponential decay, and regularity -/

lemma Wfn_envelope_bound {s t : ℂ}
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 3 / 2)
    (ht0 : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 3 / 2) :
    ‖Wfn s t‖ ≤ Real.exp 20 * (20 : ℝ) ^ (-((s + t).re + 1)) *
      (Real.sqrt (1 + |s.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |s.im|)) *
      (Real.sqrt (1 + |t.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |t.im|)) *
      Real.exp (-(Real.pi / 2) * (|s.im| + |t.im|) + Real.arctan (Real.pi / 10) * |(s + t).im|) := by
  have hs_re0 : 1 ≤ (s + 1 / 2).re := by simp; linarith
  have hs_re1 : (s + 1 / 2).re ≤ 2 := by simp; linarith
  have ht_re0 : 1 ≤ (t + 1 / 2).re := by simp; linarith
  have ht_re1 : (t + 1 / 2).re ≤ 2 := by simp; linarith
  have hs_im : (s + 1 / 2).im = s.im := by simp
  have ht_im : (t + 1 / 2).im = t.im := by simp
  have hst_re : (s + t + 1).re = (s + t).re + 1 := by simp
  have hst_im : (s + t + 1).im = (s + t).im := by simp
  have hst_pos : 0 < (s + t + 1).re := by simp; linarith
  have hG_ne : Complex.Gamma (s + t + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hst_pos
  have hW_eq : Wfn s t =
      Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) * mixing (s + t + 1) := by
    unfold Wfn
    rw [mellin_selW hst_pos]
    field_simp [hG_ne]
  have hGs : ‖Complex.Gamma (s + 1 / 2)‖ ≤
      (Real.sqrt (1 + |s.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |s.im|)) *
        Real.exp (-(Real.pi / 2) * |s.im|) := by
    simpa [hs_im] using norm_Gamma_strip_one_two_le hs_re0 hs_re1
  have hGt : ‖Complex.Gamma (t + 1 / 2)‖ ≤
      (Real.sqrt (1 + |t.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |t.im|)) *
        Real.exp (-(Real.pi / 2) * |t.im|) := by
    simpa [ht_im] using norm_Gamma_strip_one_two_le ht_re0 ht_re1
  have hMix : ‖mixing (s + t + 1)‖ ≤
      Real.exp 20 * (20 : ℝ) ^ (-((s + t).re + 1)) *
        Real.exp (Real.arctan (Real.pi / 10) * |(s + t).im|) := by
    simpa [hst_re, hst_im] using norm_mixing_le hst_pos.le
  have hexp_eq :
      Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (-(Real.pi / 2) * |t.im|) *
        Real.exp (Real.arctan (Real.pi / 10) * |(s + t).im|) =
      Real.exp (-(Real.pi / 2) * (|s.im| + |t.im|) + Real.arctan (Real.pi / 10) * |(s + t).im|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hW_eq, norm_mul, norm_mul]
  calc
    ‖Complex.Gamma (s + 1 / 2)‖ * ‖Complex.Gamma (t + 1 / 2)‖ * ‖mixing (s + t + 1)‖
        ≤ ((Real.sqrt (1 + |s.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |s.im|)) *
            Real.exp (-(Real.pi / 2) * |s.im|)) *
          ((Real.sqrt (1 + |t.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |t.im|)) *
            Real.exp (-(Real.pi / 2) * |t.im|)) *
          (Real.exp 20 * (20 : ℝ) ^ (-((s + t).re + 1)) *
            Real.exp (Real.arctan (Real.pi / 10) * |(s + t).im|)) := by
            gcongr
    _ = Real.exp 20 * (20 : ℝ) ^ (-((s + t).re + 1)) *
          (Real.sqrt (1 + |s.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |s.im|)) *
          (Real.sqrt (1 + |t.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |t.im|)) *
          (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (-(Real.pi / 2) * |t.im|) *
            Real.exp (Real.arctan (Real.pi / 10) * |(s + t).im|)) := by ring
    _ = Real.exp 20 * (20 : ℝ) ^ (-((s + t).re + 1)) *
          (Real.sqrt (1 + |s.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |s.im|)) *
          (Real.sqrt (1 + |t.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |t.im|)) *
          Real.exp (-(Real.pi / 2) * (|s.im| + |t.im|) +
            Real.arctan (Real.pi / 10) * |(s + t).im|) := by rw [hexp_eq]

noncomputable def WConst : ℝ := Real.exp 20 * 9216

lemma WConst_pos : 0 < WConst := by
  unfold WConst
  positivity

private lemma poly_factor_exp_le (y : ℝ) :
    Real.sqrt (1 + |y| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |y|) * Real.exp (-(1 / 4) * |y|) ≤ 96 := by
  set r : ℝ := |y|
  have hr : 0 ≤ r := abs_nonneg y
  have hsq1 : Real.sqrt (1 + r ^ 2) ≤ 1 + r := by
    calc
      Real.sqrt (1 + r ^ 2) ≤ Real.sqrt ((1 + r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + r := Real.sqrt_sq (by linarith)
  have hsq2 : Real.sqrt (1 + 2 * Real.pi * r) ≤ 3 * (1 + r) := by
    calc
      Real.sqrt (1 + 2 * Real.pi * r) ≤ Real.sqrt ((3 * (1 + r)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four])
      _ = 3 * (1 + r) := Real.sqrt_sq (by linarith)
  have hexp_ge : 1 + r / 4 + (r / 4) ^ 2 / 2 ≤ Real.exp (r / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ r / 4) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hquad : (1 + r) ^ 2 * Real.exp (-(1 / 4) * r) ≤ 32 := by
    have hpos : 0 < Real.exp (r / 4) := Real.exp_pos _
    rw [show -(1 / 4) * r = -(r / 4) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    nlinarith
  calc
    Real.sqrt (1 + r ^ 2) * Real.sqrt (1 + 2 * Real.pi * r) * Real.exp (-(1 / 4) * r)
        ≤ ((1 + r) * (3 * (1 + r))) * Real.exp (-(1 / 4) * r) := by gcongr
    _ = 3 * ((1 + r) ^ 2 * Real.exp (-(1 / 4) * r)) := by ring
    _ ≤ 3 * 32 := by gcongr
    _ = 96 := by norm_num

lemma Wfn_exp_bound {s t : ℂ}
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 3 / 2)
    (ht0 : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 3 / 2) :
    ‖Wfn s t‖ ≤ WConst * Real.exp (-(1 / 2) * |s.im|) * Real.exp (-(1 / 2) * |t.im|) := by
  have henv := Wfn_envelope_bound hs0 hs1 ht0 ht1
  have hpow20 : (20 : ℝ) ^ (-((s + t).re + 1)) ≤ 1 := by
    have hneg : -((s + t).re + 1) ≤ 0 := by simp; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hneg
  have hatan : Real.arctan (Real.pi / 10) ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone (by linarith [Real.pi_lt_four])
  have hatan_nn : 0 ≤ Real.arctan (Real.pi / 10) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono.monotone (by positivity)
  have him_tri : |(s + t).im| ≤ |s.im| + |t.im| := by
    simpa [Complex.add_im] using abs_add_le s.im t.im
  have hexp_le :
      Real.exp (-(Real.pi / 2) * (|s.im| + |t.im|) + Real.arctan (Real.pi / 10) * |(s + t).im|) ≤
        Real.exp (-(1 / 4) * |s.im|) * Real.exp (-(1 / 4) * |t.im|) *
          Real.exp (-(1 / 2) * |s.im|) * Real.exp (-(1 / 2) * |t.im|) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : Real.arctan (Real.pi / 10) * |(s + t).im| ≤ (Real.pi / 4) * (|s.im| + |t.im|) :=
      mul_le_mul hatan him_tri (abs_nonneg _) (by positivity)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [abs_nonneg s.im, abs_nonneg t.im]
  have hps := poly_factor_exp_le s.im
  have hpt := poly_factor_exp_le t.im
  calc
    ‖Wfn s t‖
        ≤ Real.exp 20 * (20 : ℝ) ^ (-((s + t).re + 1)) *
            (Real.sqrt (1 + |s.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |s.im|)) *
            (Real.sqrt (1 + |t.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |t.im|)) *
            Real.exp (-(Real.pi / 2) * (|s.im| + |t.im|) +
              Real.arctan (Real.pi / 10) * |(s + t).im|) := henv
    _ ≤ Real.exp 20 * 1 *
          (Real.sqrt (1 + |s.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |s.im|)) *
          (Real.sqrt (1 + |t.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |t.im|)) *
          (Real.exp (-(1 / 4) * |s.im|) * Real.exp (-(1 / 4) * |t.im|) *
            Real.exp (-(1 / 2) * |s.im|) * Real.exp (-(1 / 2) * |t.im|)) := by gcongr
    _ = Real.exp 20 *
          (Real.sqrt (1 + |s.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |s.im|) *
            Real.exp (-(1 / 4) * |s.im|)) *
          (Real.sqrt (1 + |t.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |t.im|) *
            Real.exp (-(1 / 4) * |t.im|)) *
          Real.exp (-(1 / 2) * |s.im|) * Real.exp (-(1 / 2) * |t.im|) := by ring
    _ ≤ Real.exp 20 * 96 * 96 * Real.exp (-(1 / 2) * |s.im|) * Real.exp (-(1 / 2) * |t.im|) := by
          gcongr
    _ = WConst * Real.exp (-(1 / 2) * |s.im|) * Real.exp (-(1 / 2) * |t.im|) := by
          unfold WConst; ring

private lemma not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma Wfn_differentiableAt_left {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    DifferentiableAt ℂ (fun z : ℂ => Wfn z t) s := by
  unfold Wfn
  have hGs : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1 / 2)) s :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp; linarith))).comp s
      (differentiableAt_id.add_const _)
  have hGst : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + t + 1)) s :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp; linarith))).comp s
      ((differentiableAt_id.add_const _).add_const _)
  have hGne : Complex.Gamma (s + t + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hM : DifferentiableAt ℂ (fun z : ℂ => mellin selW (z + t + 1)) s :=
    (selW_mellin_diff (by simp; linarith)).comp s
      ((differentiableAt_id.add_const _).add_const _)
  exact ((hGs.mul_const _).div hGst hGne).mul hM

lemma Wfn_differentiableAt_right {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    DifferentiableAt ℂ (fun z : ℂ => Wfn s z) t := by
  unfold Wfn
  have hGt : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1 / 2)) t :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp; linarith))).comp t
      (differentiableAt_id.add_const _)
  have hGst : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (s + z + 1)) t :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp; linarith))).comp t
      ((differentiableAt_id.const_add _).add_const _)
  have hGne : Complex.Gamma (s + t + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hM : DifferentiableAt ℂ (fun z : ℂ => mellin selW (s + z + 1)) t :=
    (selW_mellin_diff (by simp; linarith)).comp t
      ((differentiableAt_id.const_add _).add_const _)
  exact ((hGt.const_mul _).div hGst hGne).mul hM

lemma Wfn_continuous_on_lines {σ₁ σ₂ : ℝ} (h1 : 0 < σ₁) (h2 : 0 < σ₂) :
    Continuous (fun p : ℝ × ℝ =>
      Wfn ((σ₁ : ℂ) + (p.1 : ℂ) * I) ((σ₂ : ℂ) + (p.2 : ℂ) * I)) := by
  let s : ℝ × ℝ → ℂ := fun p => (σ₁ : ℂ) + (p.1 : ℂ) * I
  let t : ℝ × ℝ → ℂ := fun p => (σ₂ : ℂ) + (p.2 : ℂ) * I
  have hs_cont : Continuous s := by dsimp [s]; fun_prop
  have ht_cont : Continuous t := by dsimp [t]; fun_prop
  have hsum_cont : Continuous (fun p : ℝ × ℝ => s p + t p + 1) :=
    (hs_cont.add ht_cont).add continuous_const
  have hGs : Continuous (fun p : ℝ × ℝ => Complex.Gamma (s p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp [s]; linarith))).continuousAt.comp
        (hs_cont.add continuous_const).continuousAt
  have hGt : Continuous (fun p : ℝ × ℝ => Complex.Gamma (t p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp [t]; linarith))).continuousAt.comp
        (ht_cont.add continuous_const).continuousAt
  have hGst : Continuous (fun p : ℝ × ℝ => Complex.Gamma (s p + t p + 1)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp [s, t]; linarith))).continuousAt.comp
        hsum_cont.continuousAt
  have hM : Continuous (fun p : ℝ × ℝ => mellin selW (s p + t p + 1)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (selW_mellin_diff (by simp [s, t]; linarith)).continuousAt.comp hsum_cont.continuousAt
  have hne : ∀ p : ℝ × ℝ, Complex.Gamma (s p + t p + 1) ≠ 0 := fun p =>
    Complex.Gamma_ne_zero_of_re_pos (by simp [s, t]; linarith)
  exact ((hGs.mul hGt).div hGst hne).mul hM

lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-c * |y|)) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -c < 0) (0 : ℝ)).congr_fun
      (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
  have hneg : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Iic (0 : ℝ)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hcomp : Integrable (fun y : ℝ =>
        (Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-c * |t|)) (-y)) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine hcomp.congr (.of_forall fun y => ?_)
    by_cases hy : y < 0
    · have hy1 : y ∈ Iio (0 : ℝ) := hy
      have hy2 : -y ∈ Ioi (0 : ℝ) := neg_pos.mpr hy
      simp [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
    · have hy1 : y ∉ Iio (0 : ℝ) := hy
      have hy2 : -y ∉ Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  simpa [compl_Ioi] using hpos.union hneg

/-! ### Section 4: Beta integral on (0, infty) -/

private lemma cpow_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ (-s) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hab' : ((a / b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos ha hb).ne'
  rw [Complex.cpow_def_of_ne_zero hab', Complex.cpow_def_of_ne_zero ha',
    Complex.cpow_def_of_ne_zero hb', ← Complex.exp_add,
    ← Complex.ofReal_log (div_pos ha hb).le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_div ha.ne' hb.ne']
  congr 1
  push_cast
  ring

private lemma cexp_neg_mul_eq_cpow_rexp (u : ℝ) (w : ℂ) :
    Complex.exp (-w * (u : ℂ)) = ((Real.exp (-u) : ℝ) : ℂ) ^ w := by
  have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_exp]
  congr 1
  push_cast
  ring

private lemma betaIntegral_eq_integral_exp (w w' : ℂ) :
    Complex.betaIntegral w w' =
      ∫ u : ℝ, Complex.exp (-w * (u : ℂ)) * ((1 + Real.exp (-u) : ℝ) : ℂ) ^ (-(w + w')) := by
  let psi : ℝ → ℝ := fun u => (1 + Real.exp u)⁻¹
  let psi' : ℝ → ℝ := fun u => -Real.exp u / (1 + Real.exp u) ^ 2
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt psi (psi' u) univ u := by
    intro u _
    have hpos : 1 + Real.exp u ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp u) u := by
      simpa using (Real.hasDerivAt_exp u).const_add (1 : ℝ)
    exact (h1.inv hpos).hasDerivWithinAt
  have hinj : univ.InjOn psi := by
    intro u _ v _ huv
    dsimp [psi] at huv
    have h1 : 1 + Real.exp u = 1 + Real.exp v := inv_injective huv
    exact Real.exp_injective (by linarith)
  have himg : psi '' univ = Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨u, -, rfl⟩
      dsimp [psi]
      have he : 0 < Real.exp u := Real.exp_pos u
      exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨Real.log ((1 - x) / x), mem_univ _, ?_⟩
      dsimp [psi]
      have hpos : 0 < (1 - x) / x := div_pos (by linarith) hx0
      rw [Real.exp_log hpos]
      have hsum : 1 + (1 - x) / x = x⁻¹ := by
        field_simp [hx0.ne']
        ring
      rw [hsum, inv_inv]
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
    Measure.restrict_univ]
  congr 1
  ext u
  set a : ℝ := Real.exp (-u)
  set b : ℝ := 1 + Real.exp (-u)
  have ha : 0 < a := Real.exp_pos (-u)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hprod_exp : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpsi : psi u = a / b := by
    dsimp [psi, a, b]
    rw [inv_eq_iff_eq_inv, inv_div]
    field_simp [ha.ne']
    nlinarith [hprod_exp]
  have habs : |psi' u| = a / b ^ 2 := by
    dsimp [psi', a, b]
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    field_simp [(by positivity : 1 + Real.exp u ≠ 0), hb.ne']
    nlinarith [hprod_exp]
  rw [Complex.real_smul, habs, hpsi]
  have h1c : (1 : ℂ) - ((a / b : ℝ) : ℂ) = ((1 / b : ℝ) : ℂ) := by
    have : (1 : ℝ) - a / b = 1 / b := by
      dsimp [a, b]
      field_simp [hb.ne']
      ring
    rw [← this]
    push_cast
    ring
  rw [h1c, cpow_div_of_pos ha hb (w - 1), cpow_div_of_pos zero_lt_one hb (w' - 1)]
  have hone : ((1 : ℝ) : ℂ) ^ (w' - 1) = 1 := by simp
  rw [hone, one_mul]
  have hab2 : ((a / b ^ 2 : ℝ) : ℂ) = (a : ℂ) ^ (1 : ℂ) * (b : ℂ) ^ (-2 : ℂ) := by
    have hpow2 : (b : ℂ) ^ (-2 : ℂ) = ((b : ℂ) ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    rw [Complex.cpow_one, hpow2]
    push_cast
    ring
  rw [hab2]
  calc
    (a : ℂ) ^ (1 : ℂ) * (b : ℂ) ^ (-2 : ℂ) *
        ((a : ℂ) ^ (w - 1) * (b : ℂ) ^ (-(w - 1)) * (b : ℂ) ^ (-(w' - 1)))
        = ((a : ℂ) ^ (1 : ℂ) * (a : ℂ) ^ (w - 1)) *
            ((b : ℂ) ^ (-2 : ℂ) * (b : ℂ) ^ (-(w - 1)) * (b : ℂ) ^ (-(w' - 1))) := by ring
    _ = (a : ℂ) ^ (1 + (w - 1)) * (b : ℂ) ^ ((-2 : ℂ) + -(w - 1) + -(w' - 1)) := by
          rw [← Complex.cpow_add _ _ ha_ne, ← Complex.cpow_add _ _ hb_ne,
            ← Complex.cpow_add _ _ hb_ne]
    _ = (a : ℂ) ^ w * (b : ℂ) ^ (-(w + w')) := by
          congr 2 <;> ring
    _ = Complex.exp (-w * (u : ℂ)) * (b : ℂ) ^ (-(w + w')) := by
          rw [← cexp_neg_mul_eq_cpow_rexp]

lemma integral_Ioi_beta (w w' : ℂ) :
    (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (w - 1) * ((1 + z : ℝ) : ℂ) ^ (-(w + w'))) =
      Complex.betaIntegral w w' := by
  let phi : ℝ → ℝ := fun u => Real.exp (-u)
  let phi' : ℝ → ℝ := fun u => -Real.exp (-u)
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt phi (phi' u) univ u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    exact h1.hasDerivWithinAt
  have hinj : univ.InjOn phi := by
    intro u _ v _ huv
    dsimp [phi] at huv
    exact neg_injective (Real.exp_injective huv)
  have himg : phi '' univ = Ioi (0 : ℝ) := by
    ext z
    constructor
    · rintro ⟨u, -, rfl⟩
      exact Real.exp_pos (-u)
    · intro hz
      refine ⟨-Real.log z, mem_univ _, ?_⟩
      dsimp [phi]
      rw [neg_neg, Real.exp_log hz]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
    Measure.restrict_univ, betaIntegral_eq_integral_exp]
  congr 1
  ext u
  have heu : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have heu_ne : ((Real.exp (-u) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heu.ne'
  have habs : |phi' u| = Real.exp (-u) := by
    dsimp [phi']
    rw [abs_neg, abs_of_pos heu]
  rw [Complex.real_smul, habs, cexp_neg_mul_eq_cpow_rexp]
  dsimp [phi]
  calc
    ((Real.exp (-u) : ℝ) : ℂ) *
        (((Real.exp (-u) : ℝ) : ℂ) ^ (w - 1) * ((1 + Real.exp (-u) : ℝ) : ℂ) ^ (-(w + w')))
        = (((Real.exp (-u) : ℝ) : ℂ) ^ (1 : ℂ) * ((Real.exp (-u) : ℝ) : ℂ) ^ (w - 1)) *
            ((1 + Real.exp (-u) : ℝ) : ℂ) ^ (-(w + w')) := by rw [Complex.cpow_one]; ring
    _ = ((Real.exp (-u) : ℝ) : ℂ) ^ (1 + (w - 1)) *
            ((1 + Real.exp (-u) : ℝ) : ℂ) ^ (-(w + w')) := by
          rw [← Complex.cpow_add _ _ heu_ne]
    _ = ((Real.exp (-u) : ℝ) : ℂ) ^ w *
            ((1 + Real.exp (-u) : ℝ) : ℂ) ^ (-(w + w')) := by congr 2; ring

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
