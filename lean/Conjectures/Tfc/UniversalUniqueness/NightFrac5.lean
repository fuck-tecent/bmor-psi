import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightFrac1
import Conjectures.Tfc.UniversalUniqueness.NightFrac2
import Conjectures.Tfc.UniversalUniqueness.NightFrac3
import Conjectures.Tfc.UniversalUniqueness.NightFrac4
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

-- TF006 quadratic fractional case with the common Newton and mass definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def extensionTailCoefficient {N : ℕ} (alpha : ℝ) (rho : Profile N) : ℝ :=
  (rieszConstant N alpha * ((N : ℝ) - alpha)) *
    (∫ z : Space N, ‖rho z‖ ∂lebesgue N)

def extensionSourceTailCoefficient {N : ℕ} (alpha : ℝ) (rho : Profile N) : ℝ :=
  (rieszConstant N alpha * ((N : ℝ) - alpha)) *
    (∫ z : Space N, ‖fderiv ℝ rho z‖ ∂lebesgue N)

theorem rieszGradientEnvelope_uniform_height_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha x y ≤
      (rieszConstant N alpha * ((N : ℝ) - alpha)) * y ^ (alpha - (N : ℝ) - 1) := by
  have hp : (alpha - (N : ℝ) - 1) / 2 ≤ 0 := by linarith
  have hb : y ^ 2 ≤ ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) hb hp
  have he : (y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2) =
      y ^ (alpha - (N : ℝ) - 1) := by
    rw [← Real.rpow_natCast_mul hy.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  unfold rieszGradientEnvelope
  exact (mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)).trans_eq
      (congrArg (fun t : ℝ => (rieszConstant N alpha * ((N : ℝ) - alpha)) * t) he)

theorem rieszExtension_gradient_height_power_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) x‖ ≤
      extensionTailCoefficient alpha rho * y ^ (alpha - (N : ℝ) - 1) ∧
    |deriv (fun t : ℝ => rieszExtension alpha rho x t) y| ≤
      extensionTailCoefficient alpha rho * y ^ (alpha - (N : ℝ) - 1) := by
  let M : ℝ := (rieszConstant N alpha * ((N : ℝ) - alpha)) * y ^ (alpha - (N : ℝ) - 1)
  have hB : Integrable (fun z : Space N => M * ‖rho z‖) (lebesgue N) :=
    hrho.norm.const_mul M
  have hvalue : (∫ z : Space N, M * ‖rho z‖ ∂lebesgue N) =
      extensionTailCoefficient alpha rho * y ^ (alpha - (N : ℝ) - 1) := by
    rw [integral_const_mul]
    dsimp only [M, extensionTailCoefficient]
    ring
  have hG : Integrable (fun z : Space N => rho z •
      extendedRieszSpatialGradient N alpha (x - z) y) (lebesgue N) :=
    extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hY := rieszExtension_hasDerivAt_height ha haN hrho x hy
  constructor
  · rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
    calc
      _ ≤ ∫ z : Space N, M * ‖rho z‖ ∂lebesgue N := by
        apply norm_integral_le_of_norm_le hB
        apply Eventually.of_forall
        intro z
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left
          ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans
            (rieszGradientEnvelope_uniform_height_bound ha haN (x - z) hy))
          (norm_nonneg (rho z))).trans_eq (mul_comm _ _)
      _ = _ := hvalue
  · rw [hY.2.deriv]
    change ‖∫ z : Space N, extendedRieszHeightDerivative N alpha (x - z) y * rho z
      ∂lebesgue N‖ ≤ extensionTailCoefficient alpha rho * y ^ (alpha - (N : ℝ) - 1)
    calc
      _ ≤ ∫ z : Space N, M * ‖rho z‖ ∂lebesgue N := by
        apply norm_integral_le_of_norm_le hB
        apply Eventually.of_forall
        intro z
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((extendedRieszHeightDerivative_energy_bound ha haN (x - z) hy).trans
            (rieszGradientEnvelope_uniform_height_bound ha haN (x - z) hy))
          (norm_nonneg (rho z))
      _ = _ := hvalue

theorem extensionDirectionalSourceHessian_height_power_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extensionDirectionalSourceHessian alpha rho theta x y‖ ≤
      (extensionSourceTailCoefficient alpha rho * ‖theta‖) * y ^ (alpha - (N : ℝ) - 1) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hDI : Integrable (fun z : Space N => fderiv ℝ rho z) (lebesgue N) :=
    (hc.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hcompact.fderiv ℝ)
  let M : ℝ := (rieszConstant N alpha * ((N : ℝ) - alpha)) *
    y ^ (alpha - (N : ℝ) - 1) * ‖theta‖
  have hB : Integrable (fun z : Space N => M * ‖fderiv ℝ rho z‖) (lebesgue N) :=
    hDI.norm.const_mul M
  have hi := extensionDirectionalSourceHessian_row_integrable (alpha := alpha) hc hcompact theta x hy
  unfold extensionDirectionalSourceHessian
  calc
    _ ≤ ∫ z : Space N, M * ‖fderiv ℝ rho z‖ ∂lebesgue N := by
      apply norm_integral_le_of_norm_le hB
      apply Eventually.of_forall
      intro z
      rw [norm_smul]
      calc
        _ ≤ (‖extendedRieszSpatialGradient N alpha (x - z) y‖ * ‖theta‖) *
            ‖fderiv ℝ rho z‖ := mul_le_mul_of_nonneg_right
              ((extendedRieszSpatialGradient N alpha (x - z) y).le_opNorm theta) (norm_nonneg _)
        _ ≤ ((rieszConstant N alpha * ((N : ℝ) - alpha)) *
              y ^ (alpha - (N : ℝ) - 1) * ‖theta‖) * ‖fderiv ℝ rho z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans
              (rieszGradientEnvelope_uniform_height_bound ha haN (x - z) hy))
            (norm_nonneg theta)) (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul]
      dsimp only [M, extensionSourceTailCoefficient]
      ring

theorem ground_rieszExtension_ray_far_height_bounds {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ theta : Space params.N, ‖theta‖ = 1 →
      ∀ r y : ℝ, 0 < y →
        |deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) w) (t • theta) y) r| ≤
            C * y ^ (params.alpha - (params.N : ℝ) - 1) ∧
        |deriv (deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) w) (t • theta) y)) r| ≤
            C * y ^ (params.alpha - (params.N : ℝ) - 1) ∧
        |deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) w) (r • theta) t) y| ≤
            C * y ^ (params.alpha - (params.N : ℝ) - 1) := by
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have hrho := plasmaDensity_integrable w hu hp.p_eq_two
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hs := plasmaDensity_hasCompactSupport (params := params) w
  let A := extensionTailCoefficient params.alpha (plasmaDensity (params := params) w)
  let B := extensionSourceTailCoefficient params.alpha (plasmaDensity (params := params) w)
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
    (integral_nonneg fun z => norm_nonneg _)
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
    (integral_nonneg fun z => norm_nonneg _)
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro theta htheta r y hy
  have hpow : 0 ≤ y ^ (params.alpha - (params.N : ℝ) - 1) := Real.rpow_nonneg hy.le _
  have hAB : A ≤ A + B := le_add_of_nonneg_right hB
  have hBA : B ≤ A + B := le_add_of_nonneg_left hA
  have hg := rieszExtension_gradient_height_power_bound ha haN hrho (r • theta) hy
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hF : HasFDerivAt (fun a : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) a y)
      (fderiv ℝ (fun a : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) a y) (r • theta))
      (r • theta) :=
    (rieszExtension_hasFDerivAt_source hc hs (r • theta) hy).differentiableAt.hasFDerivAt
  have hfirst : HasDerivAt (fun t : ℝ => rieszExtension params.alpha
      (plasmaDensity (params := params) w) (t • theta) y)
      ((fderiv ℝ (fun a : Space params.N => rieszExtension params.alpha
        (plasmaDensity (params := params) w) a y) (r • theta)) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (hF.comp_hasDerivAt r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hsecond := rieszExtension_ray_deriv_hasDerivAt_source ha haN hrho hc hs theta r hy
  have hH := extensionDirectionalSourceHessian_height_power_bound ha haN hc hs theta (r • theta) hy
  refine ⟨?_, ?_, ?_⟩
  · rw [hfirst.deriv]
    change ‖(fderiv ℝ (fun a : Space params.N => rieszExtension params.alpha
      (plasmaDensity (params := params) w) a y) (r • theta)) theta‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ (fun a : Space params.N => rieszExtension params.alpha
          (plasmaDensity (params := params) w) a y) (r • theta)‖ * ‖theta‖ :=
        (fderiv ℝ (fun a : Space params.N => rieszExtension params.alpha
          (plasmaDensity (params := params) w) a y) (r • theta)).le_opNorm theta
      _ ≤ (A * y ^ (params.alpha - (params.N : ℝ) - 1)) * ‖theta‖ :=
        mul_le_mul_of_nonneg_right hg.1 (norm_nonneg theta)
      _ ≤ _ := by rw [htheta, mul_one]; exact mul_le_mul_of_nonneg_right hAB hpow
  · rw [hsecond.deriv]
    change ‖(extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
      theta (r • theta) y) theta‖ ≤ _
    calc
      _ ≤ ‖extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
          theta (r • theta) y‖ * ‖theta‖ :=
        (extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
          theta (r • theta) y).le_opNorm theta
      _ ≤ ((B * ‖theta‖) * y ^ (params.alpha - (params.N : ℝ) - 1)) * ‖theta‖ :=
        mul_le_mul_of_nonneg_right hH (norm_nonneg theta)
      _ ≤ _ := by rw [htheta, mul_one, mul_one]; exact mul_le_mul_of_nonneg_right hBA hpow
  · exact hg.2.trans (mul_le_mul_of_nonneg_right hAB hpow)

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def raySpatialDerivative {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta : Space N) (r y : ℝ) : ℝ :=
  deriv (fun t : ℝ => rieszExtension alpha rho (t • theta) y) r

def rayHeightDerivative {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta : Space N) (r y : ℝ) : ℝ :=
  deriv (fun t : ℝ => rieszExtension alpha rho (r • theta) t) y

def rayEnergyHeightIntegrand {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta : Space N) (r y : ℝ) : ℝ :=
  y ^ (1 - alpha) *
    ((raySpatialDerivative alpha rho theta r y) ^ 2 -
      (rayHeightDerivative alpha rho theta r y) ^ 2)

private theorem weighted_square_power_bound {a b C v y : ℝ}
    (hy : 0 < y) (hC : 0 ≤ C) (hv : |v| ≤ C * y ^ b) :
    ‖y ^ a * v ^ 2‖ ≤ C ^ 2 * y ^ (a + 2 * b) := by
  have hp : 0 ≤ y ^ b := Real.rpow_nonneg hy.le _
  have hs : |v| ^ 2 ≤ (C * y ^ b) ^ 2 := by
    nlinarith [abs_nonneg v, mul_nonneg hC hp]
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (Real.rpow_nonneg hy.le a), Real.norm_eq_abs]
  calc
    _ ≤ y ^ a * (C * y ^ b) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hy.le _)
    _ = C ^ 2 * y ^ (a + 2 * b) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hy.le b 2]
      norm_num only [Nat.cast_ofNat]
      rw [show b * 2 = 2 * b by ring,
        show y ^ a * (C ^ 2 * y ^ (2 * b)) =
        C ^ 2 * (y ^ a * y ^ (2 * b)) by ring, ← Real.rpow_add hy]

private theorem weighted_square_integrableOn_Ioi {f : ℝ → ℝ} {a b c C K : ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hnear : ∀ y : ℝ, 0 < y → y ≤ 1 → |f y| ≤ C * y ^ b)
    (hfar : ∀ y : ℝ, 1 < y → |f y| ≤ K * y ^ c)
    (hb : -1 < a + 2 * b) (hcFar : a + 2 * c < -1) :
    IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 0) := by
  have hp : ContinuousOn (fun y : ℝ => y ^ a) (Ioi 0) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (mem_Ioi.mp hy).ne')
  have hm : ContinuousOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 0) := hp.mul (hc.pow 2)
  have h0pow : IntegrableOn (fun y : ℝ => y ^ (a + 2 * b)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hb)
  have hinfpow : IntegrableOn (fun y : ℝ => y ^ (a + 2 * c)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hcFar zero_lt_one
  have h0 : IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioc 0 1) := by
    apply (h0pow.const_mul (C ^ 2)).mono'
      ((hm.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact weighted_square_power_bound hy.1 hC (hnear y hy.1 hy.2)
  have hinf : IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 1) := by
    apply (hinfpow.const_mul (K ^ 2)).mono'
      ((hm.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact weighted_square_power_bound (zero_lt_one.trans hy) hK (hfar y hy)
  simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using h0.union hinf

theorem ground_raySpatialDerivative_continuousOn_height {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ) :
    ContinuousOn (raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      theta r) (Ioi 0) := by
  intro y hy
  exact (ground_rieszExtension_ray_mixed_hasDerivAt_height hp w hu theta r
    (mem_Ioi.mp hy)).continuousAt.continuousWithinAt

theorem ground_rayHeightDerivative_continuousOn_height {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ) :
    ContinuousOn (rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      theta r) (Ioi 0) := by
  intro y hy
  exact (rieszExtension_deriv_hasDerivAt_height hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
      (r • theta) (mem_Ioi.mp hy)).2.continuousAt.continuousWithinAt

theorem ground_rayEnergy_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta r y) ^ 2)
        (Ioi 0) ∧
    IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta r y) ^ 2)
        (Ioi 0) ∧
    IntegrableOn (rayEnergyHeightIntegrand params.alpha (plasmaDensity (params := params) w)
      theta r) (Ioi 0) := by
  obtain ⟨C, D, hC, hD, hnear⟩ :=
    ground_rieszExtension_ray_boundary_spatial_bounds hp w hu (abs_nonneg r)
  obtain ⟨B, hB, hheight⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  obtain ⟨K, hK, hfar⟩ := ground_rieszExtension_ray_far_height_bounds hp w hu
  have hN : 0 < (params.N : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1)
  have hInf : 1 - params.alpha + 2 * (params.alpha - (params.N : ℝ) - 1) < -1 := by
    linarith [hp.isAdmissible.alpha_lt_N]
  have hR : IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta r y) ^ 2)
        (Ioi 0) := by
    apply weighted_square_integrableOn_Ioi
      (ground_raySpatialDerivative_continuousOn_height hp w hu theta r) hC hK
      (b := 0) (c := params.alpha - (params.N : ℝ) - 1)
    · intro y hy hy1
      simpa only [raySpatialDerivative, Real.rpow_zero, mul_one] using
        (hnear theta htheta r le_rfl y hy).1
    · intro y hy
      exact (hfar theta htheta r y (zero_lt_one.trans hy)).1
    · linarith [hp.2.2.1]
    · exact hInf
  have hY : IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta r y) ^ 2)
        (Ioi 0) := by
    apply weighted_square_integrableOn_Ioi
      (ground_rayHeightDerivative_continuousOn_height hp w hu theta r) hB hK
      (b := params.alpha - 1) (c := params.alpha - (params.N : ℝ) - 1)
    · intro y hy hy1
      simpa only [rayHeightDerivative, Real.norm_eq_abs] using hheight (r • theta) y hy
    · intro y hy
      exact (hfar theta htheta r y (zero_lt_one.trans hy)).2.2
    · linarith [hp.isAdmissible.alpha_pos]
    · exact hInf
  refine ⟨hR, hY, ?_⟩
  apply (hR.sub hY).congr_fun _ measurableSet_Ioi
  intro y hy
  dsimp only [Pi.sub_apply, rayEnergyHeightIntegrand]
  ring

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def comparisonRaySpatialDerivative {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  deriv (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu (t • theta) y) r

def comparisonRayHeightDerivative {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  deriv (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu (r • theta) t) y

def comparisonRayEnergyHeightIntegrand {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  y ^ (1 - alpha) *
    ((comparisonRaySpatialDerivative alpha rho sigma lambda mu theta r y) ^ 2 -
      (comparisonRayHeightDerivative alpha rho sigma lambda mu theta r y) ^ 2)

private theorem weighted_square_positive_dilation_integrable {f : ℝ → ℝ} {a mu : ℝ}
    (hmu : 0 < mu) (hf : IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => y ^ a * (f (mu * y)) ^ 2) (Ioi 0) := by
  have hcomp : IntegrableOn (fun y : ℝ => (mu * y) ^ a * (f (mu * y)) ^ 2) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ => y ^ a * (f y) ^ 2) 0 hmu).mpr
    simpa only [mul_zero] using hf
  apply IntegrableOn.congr_fun (hcomp.const_mul (mu ^ (-a))) _ measurableSet_Ioi
  intro y hy
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hweight : mu ^ (-a) * (mu * y) ^ a = y ^ a := by
    rw [Real.mul_rpow hmu.le hy0.le, ← mul_assoc, ← Real.rpow_add hmu]
    rw [show -a + a = 0 by ring, Real.rpow_zero, one_mul]
  change mu ^ (-a) * ((mu * y) ^ a * (f (mu * y)) ^ 2) =
    y ^ a * (f (mu * y)) ^ 2
  rw [← mul_assoc, hweight]

private theorem weighted_difference_square_integrable {f g h : ℝ → ℝ} {a lambda : ℝ}
    (hc : ContinuousOn h (Ioi 0))
    (hh : ∀ y : ℝ, 0 < y → h y = lambda * f y - g y)
    (hf : IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 0))
    (hg : IntegrableOn (fun y : ℝ => y ^ a * (g y) ^ 2) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => y ^ a * (h y) ^ 2) (Ioi 0) := by
  have hp : ContinuousOn (fun y : ℝ => y ^ a) (Ioi 0) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (mem_Ioi.mp hy).ne')
  have hmeas : AEStronglyMeasurable (fun y : ℝ => y ^ a * (h y) ^ 2)
      (volume.restrict (Ioi 0)) :=
    (hp.mul (hc.pow 2)).aestronglyMeasurable measurableSet_Ioi
  apply ((hf.const_mul (2 * lambda ^ 2)).add (hg.const_mul 2)).mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hsq : (lambda * f y - g y) ^ 2 ≤
      2 * lambda ^ 2 * (f y) ^ 2 + 2 * (g y) ^ 2 := by
    nlinarith [sq_nonneg (lambda * f y + g y)]
  change ‖y ^ a * (h y) ^ 2‖ ≤
    2 * lambda ^ 2 * (y ^ a * (f y) ^ 2) + 2 * (y ^ a * (g y) ^ 2)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le a) (sq_nonneg _)), hh y hy0]
  calc
    _ ≤ y ^ a * (2 * lambda ^ 2 * (f y) ^ 2 + 2 * (g y) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hy0.le a)
    _ = _ := by ring

theorem ground_comparisonRaySpatialDerivative_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y =
      (centerMatchingAmplitude params u v * centerMatchingDilation params u v) *
        raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          theta (centerMatchingDilation params u v * r) (centerMatchingDilation params u v * y) -
        raySpatialDerivative params.alpha (plasmaDensity (params := params) z) theta r y := by
  exact ground_centerMatchingComparison_deriv_ray hp w z hu hv theta r hy

theorem ground_comparisonRayHeightDerivative_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y =
      (centerMatchingAmplitude params u v * centerMatchingDilation params u v) *
        rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          theta (centerMatchingDilation params u v * r) (centerMatchingDilation params u v * y) -
        rayHeightDerivative params.alpha (plasmaDensity (params := params) z) theta r y := by
  have hmu := centerMatchingDilation_pos hp w z hu hv
  simpa only [comparisonRayHeightDerivative, rayHeightDerivative, smul_smul] using
    plasmaComparisonExtension_deriv_height hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
      (centerMatchingAmplitude params u v) hmu (r • theta) hy

theorem ground_comparisonRaySpatialDerivative_continuousOn_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) :
    ContinuousOn (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hscale : ContinuousOn (fun y : ℝ => mu * y) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hmap : MapsTo (fun y : ℝ => mu * y) (Ioi 0) (Ioi 0) :=
    fun y hy => mul_pos hmu (mem_Ioi.mp hy)
  have h1 := (ground_raySpatialDerivative_continuousOn_height hp w hu theta (mu * r)).comp hscale hmap
  have h2 := ground_raySpatialDerivative_continuousOn_height hp z hv theta r
  apply (continuousOn_const.mul h1 |>.sub h2).congr
  intro y hy
  exact ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r (mem_Ioi.mp hy)

theorem ground_comparisonRayHeightDerivative_continuousOn_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) :
    ContinuousOn (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hscale : ContinuousOn (fun y : ℝ => mu * y) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hmap : MapsTo (fun y : ℝ => mu * y) (Ioi 0) (Ioi 0) :=
    fun y hy => mul_pos hmu (mem_Ioi.mp hy)
  have h1 := (ground_rayHeightDerivative_continuousOn_height hp w hu theta (mu * r)).comp hscale hmap
  have h2 := ground_rayHeightDerivative_continuousOn_height hp z hv theta r
  apply (continuousOn_const.mul h1 |>.sub h2).congr
  intro y hy
  exact ground_comparisonRayHeightDerivative_eq hp w z hu hv theta r (mem_Ioi.mp hy)

theorem ground_comparisonRayEnergy_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y) ^ 2) (Ioi 0) ∧
    IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y) ^ 2) (Ioi 0) ∧
    IntegrableOn (comparisonRayEnergyHeightIntegrand params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rayEnergy_height_integrable hp w hu htheta (mu * r)
  have h2 := ground_rayEnergy_height_integrable hp z hv htheta r
  have hR := weighted_difference_square_integrable
    (ground_comparisonRaySpatialDerivative_continuousOn_height hp w z hu hv theta r)
    (fun y hy => ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r hy)
    (weighted_square_positive_dilation_integrable hmu h1.1) h2.1
  have hY := weighted_difference_square_integrable
    (ground_comparisonRayHeightDerivative_continuousOn_height hp w z hu hv theta r)
    (fun y hy => ground_comparisonRayHeightDerivative_eq hp w z hu hv theta r hy)
    (weighted_square_positive_dilation_integrable hmu h1.2.1) h2.2.1
  refine ⟨hR, hY, ?_⟩
  apply (hR.sub hY).congr_fun _ measurableSet_Ioi
  intro y hy
  dsimp only [Pi.sub_apply, comparisonRayEnergyHeightIntegrand]
  ring

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def rayEnergyRadialDerivative {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta : Space N) (r y : ℝ) : ℝ :=
  2 * y ^ (1 - alpha) *
    (raySpatialDerivative alpha rho theta r y *
        deriv (fun t : ℝ => raySpatialDerivative alpha rho theta t y) r -
      rayHeightDerivative alpha rho theta r y *
        deriv (fun t : ℝ => rayHeightDerivative alpha rho theta t y) r)

private theorem partial_derivative_height_aestronglyMeasurable
    {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {r : ℝ}
    (hc : ∀ t : ℝ, ContinuousOn (F t) (Ioi 0))
    (hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun t : ℝ => F t y) (D y) r) :
    AEStronglyMeasurable D (volume.restrict (Ioi 0)) := by
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let Q : ℕ → ℝ → ℝ := fun n y => (delta n)⁻¹ * (F (r + delta n) y - F r y)
  have hdelta : Tendsto delta atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      change 0 < 1 / ((n : ℝ) + 1)
      positivity
  have hm (n : ℕ) : AEStronglyMeasurable (Q n) (volume.restrict (Ioi 0)) := by
    have hn : ContinuousOn (Q n) (Ioi 0) := by
      exact continuousOn_const.mul ((hc (r + delta n)).sub (hc r))
    exact hn.aestronglyMeasurable measurableSet_Ioi
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hraw := HasDerivAt.tendsto_slope_zero_right
    (f := fun t : ℝ => F t y) (f' := D y) (x := r) (by
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      have hrem := (hd y (mem_Ioi.mp hy)).hasFDerivAt.isLittleOTVS
      exact hrem.congr_left fun t => by
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul])
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (F (r + t) y - F r y))
      (𝓝[>] (0 : ℝ)) (𝓝 (D y)) := by
    apply Filter.Tendsto.congr' _ hraw
    exact Eventually.of_forall fun t => by simp only [smul_eq_mul]
  apply Filter.Tendsto.congr' _ (hslope.comp hdelta)
  exact Eventually.of_forall fun n => by rfl

theorem ground_rayHeightDerivative_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ =>
      rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta t y)
      (deriv (fun t : ℝ =>
        rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta t y) r) r := by
  obtain ⟨C, hC, hbound⟩ := ground_rieszExtension_heightGradient_spatial_bound hp w hu
  have hF := (hbound (r • theta) y hy).1.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hd : HasDerivAt (fun t : ℝ =>
      rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta t y)
      ((fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
          (r • theta)) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (hF.comp_hasDerivAt r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun t => by
      simp only [rayHeightDerivative, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact hd.congr_deriv hd.deriv.symm

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def comparisonRayEnergyRadialDerivative {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  2 * y ^ (1 - alpha) *
    (comparisonRaySpatialDerivative alpha rho sigma lambda mu theta r y *
        deriv (fun t : ℝ => comparisonRaySpatialDerivative alpha rho sigma lambda mu theta t y) r -
      comparisonRayHeightDerivative alpha rho sigma lambda mu theta r y *
        deriv (fun t : ℝ => comparisonRayHeightDerivative alpha rho sigma lambda mu theta t y) r)

theorem ground_comparisonRayHeightDerivative_hasDerivAt_scaled_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => comparisonRayHeightDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y)
      ((centerMatchingAmplitude params u v * centerMatchingDilation params u v ^ 2) *
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          theta t (centerMatchingDilation params u v * y)) (centerMatchingDilation params u v * r) -
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
          theta t y) r) r := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rayHeightDerivative_hasDerivAt_radius hp w hu theta (mu * r) (mul_pos hmu hy)
  have h2 := ground_rayHeightDerivative_hasDerivAt_radius hp z hv theta r hy
  have hraw := ((h1.comp r ((hasDerivAt_id r).const_mul mu)).const_mul (lambda * mu)).sub h2
  have hvalue : (lambda * mu) *
      (deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        theta t (mu * y)) (mu * r) * (mu * 1)) -
      deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
        theta t y) r =
      (lambda * mu ^ 2) *
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          theta t (mu * y)) (mu * r) -
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
          theta t y) r := by ring
  have heq : (fun t : ℝ => comparisonRayHeightDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      lambda mu theta t y) =ᶠ[𝓝 r]
      (fun t : ℝ => (lambda * mu) *
        rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta (mu * t) (mu * y) -
        rayHeightDerivative params.alpha (plasmaDensity (params := params) z) theta t y) :=
    Eventually.of_forall fun t => ground_comparisonRayHeightDerivative_eq hp w z hu hv theta t hy
  have hd := (hraw.congr_deriv hvalue).congr_of_eventuallyEq heq
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [lambda, mu, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem ground_comparisonRayHeightDerivative_deriv_scaled_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y) r =
      (centerMatchingAmplitude params u v * centerMatchingDilation params u v ^ 2) *
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          theta t (centerMatchingDilation params u v * y)) (centerMatchingDilation params u v * r) -
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
          theta t y) r :=
  (ground_comparisonRayHeightDerivative_hasDerivAt_scaled_radius hp w z hu hv theta r hy).deriv

theorem ground_comparisonRayHeightDerivative_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => comparisonRayHeightDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y)
      (deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y) r) r := by
  have hd := ground_comparisonRayHeightDerivative_hasDerivAt_scaled_radius hp w z hu hv theta r hy
  exact hd.congr_deriv hd.deriv.symm

theorem ground_comparisonRayEnergy_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => comparisonRayEnergyHeightIntegrand params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y)
      (comparisonRayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y) r := by
  have hc := ground_centerMatchingComparison_contDiff_ray hp w z hu hv theta hy
  have hRcont : ContDiff ℝ 1 (fun t : ℝ => comparisonRaySpatialDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y) := hc.deriv'
  have hR := ((hRcont.differentiable one_ne_zero) r).hasDerivAt
  have hY := ground_comparisonRayHeightDerivative_hasDerivAt_radius hp w z hu hv theta r hy
  have he := ((hR.pow 2).sub (hY.pow 2)).const_mul (y ^ (1 - params.alpha))
  have hvalue : y ^ (1 - params.alpha) *
      ((2 : ℝ) *
        comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta r y ^ (2 - 1) *
            deriv (fun t : ℝ => comparisonRaySpatialDerivative params.alpha
              (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
              (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y) r -
        (2 : ℝ) *
        comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta r y ^ (2 - 1) *
            deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha
              (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
              (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y) r) =
      comparisonRayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y := by
    simp only [comparisonRayEnergyRadialDerivative, Nat.reduceSub, pow_one]
    ring
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact (he.congr_deriv hvalue).hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [comparisonRayEnergyHeightIntegrand, Pi.pow_apply, Pi.sub_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem ground_comparisonRayEnergy_radialDerivative_aestronglyMeasurable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) :
    AEStronglyMeasurable (comparisonRayEnergyRadialDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r)
      (volume.restrict (Ioi 0)) := by
  apply partial_derivative_height_aestronglyMeasurable
    (F := fun t y => comparisonRayEnergyHeightIntegrand params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y)
  · intro t
    have hw : ContinuousOn (fun y : ℝ => y ^ (1 - params.alpha)) (Ioi 0) :=
      continuousOn_id.rpow_const (fun y hy => Or.inl (mem_Ioi.mp hy).ne')
    exact hw.mul
      (((ground_comparisonRaySpatialDerivative_continuousOn_height hp w z hu hv theta t).pow 2).sub
        ((ground_comparisonRayHeightDerivative_continuousOn_height hp w z hu hv theta t).pow 2))
  · intro y hy
    exact ground_comparisonRayEnergy_hasDerivAt_radius hp w z hu hv theta r hy

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem weighted_product_power_bound {a b c C D v w y : ℝ}
    (hy : 0 < y) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hv : |v| ≤ C * y ^ b) (hw : |w| ≤ D * y ^ c) :
    ‖y ^ a * (v * w)‖ ≤ C * D * y ^ (a + b + c) := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy.le a),
    Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ y ^ a * ((C * y ^ b) * (D * y ^ c)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hv hw (abs_nonneg w) (mul_nonneg hC (Real.rpow_nonneg hy.le b)))
        (Real.rpow_nonneg hy.le a)
    _ = C * D * ((y ^ a * y ^ b) * y ^ c) := by ring
    _ = _ := by rw [← Real.rpow_add hy, ← Real.rpow_add hy]

private theorem weighted_product_difference_bound
    {a b c d e C D B H v w z t y : ℝ}
    (hy : 0 < y) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hv : |v| ≤ C * y ^ b) (hw : |w| ≤ D * y ^ c)
    (hz : |z| ≤ B * y ^ d) (ht : |t| ≤ H * y ^ e) :
    ‖2 * y ^ a * (v * w - z * t)‖ ≤
      2 * C * D * y ^ (a + b + c) + 2 * B * H * y ^ (a + d + e) := by
  have h1 := weighted_product_power_bound (a := a) hy hC hD hv hw
  have h2 := weighted_product_power_bound (a := a) hy hB hH hz ht
  calc
    _ = 2 * ‖y ^ a * (v * w) - y ^ a * (z * t)‖ := by
      rw [show 2 * y ^ a * (v * w - z * t) =
        2 * (y ^ a * (v * w) - y ^ a * (z * t)) by ring, norm_mul]
      norm_num
    _ ≤ 2 * (‖y ^ a * (v * w)‖ + ‖y ^ a * (z * t)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ 2 * (C * D * y ^ (a + b + c) + B * H * y ^ (a + d + e)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ = _ := by ring

theorem ground_rayHeightDerivative_radius_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ theta : Space params.N, ‖theta‖ = 1 →
      ∀ r y : ℝ, 0 < y →
        |deriv (fun t : ℝ => rayHeightDerivative params.alpha
          (plasmaDensity (params := params) w) theta t y) r| ≤
          H * y ^ (params.alpha - 1) := by
  obtain ⟨H, hH, hbound⟩ := ground_rieszExtension_heightGradient_spatial_bound hp w hu
  refine ⟨H, hH, ?_⟩
  intro theta htheta r y hy
  have hF := (hbound (r • theta) y hy).1.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hd : HasDerivAt (fun t : ℝ =>
      rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta t y)
      ((fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
          (r • theta)) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (hF.comp_hasDerivAt r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun t => by
      simp only [rayHeightDerivative, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [hd.deriv]
  change ‖(fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
    rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
      (r • theta)) theta‖ ≤ H * y ^ (params.alpha - 1)
  calc
    _ ≤ ‖fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
          (r • theta)‖ * ‖theta‖ :=
      (fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
          (r • theta)).le_opNorm theta
    _ ≤ (H * y ^ (params.alpha - 1)) * ‖theta‖ :=
      mul_le_mul_of_nonneg_right (hbound (r • theta) y hy).2 (norm_nonneg theta)
    _ = _ := by rw [htheta, mul_one]

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem scaled_difference_power_bound {mu y lambda C D b v w : ℝ}
    (hmu : 0 < mu) (hy : 0 < y) (hl : 0 ≤ lambda)
    (hv : |v| ≤ C * (mu * y) ^ b) (hw : |w| ≤ D * y ^ b) :
    |lambda * v - w| ≤ (lambda * C * mu ^ b + D) * y ^ b := by
  have hm : |lambda * v| ≤ lambda * (C * (mu * y) ^ b) := by
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hv hl
  calc
    _ ≤ |lambda * v| + |w| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (lambda * v) w
    _ ≤ lambda * (C * (mu * y) ^ b) + D * y ^ b := add_le_add hm hw
    _ = _ := by rw [Real.mul_rpow hmu.le hy.le]; ring

theorem ground_comparisonRay_fields_bounds {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C D B H K : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 ≤ K ∧
      ∀ theta : Space params.N, ‖theta‖ = 1 → ∀ r : ℝ, |r| ≤ L →
        ∀ y : ℝ, 0 < y →
          |comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y| ≤ C ∧
          |deriv (fun t : ℝ => comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta t y) r| ≤ D * y ^ (fractionalOrder params.alpha - 1) ∧
          |comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y| ≤ B * y ^ (params.alpha - 1) ∧
          |deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta t y) r| ≤ H * y ^ (params.alpha - 1) ∧
          |comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y| ≤ K * y ^ (params.alpha - (params.N : ℝ) - 1) ∧
          |deriv (fun t : ℝ => comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta t y) r| ≤ K * y ^ (params.alpha - (params.N : ℝ) - 1) ∧
          |comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y| ≤ K * y ^ (params.alpha - (params.N : ℝ) - 1) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hlambda : 0 < lambda := centerMatchingAmplitude_pos hp w z hu hv
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hl1 : 0 ≤ lambda * mu := mul_nonneg hlambda.le hmu.le
  have hl2 : 0 ≤ lambda * mu ^ 2 := mul_nonneg hlambda.le (sq_nonneg mu)
  obtain ⟨C1, D1, hC1, hD1, hnear1⟩ :=
    ground_rieszExtension_ray_boundary_spatial_bounds hp w hu (mul_nonneg hmu.le hL)
  obtain ⟨C2, D2, hC2, hD2, hnear2⟩ := ground_rieszExtension_ray_boundary_spatial_bounds hp z hv hL
  obtain ⟨B1, hB1, hY1⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  obtain ⟨B2, hB2, hY2⟩ := ground_rieszExtension_height_gradient_bound hp z hv
  obtain ⟨H1, hH1, hDmix1⟩ := ground_rayHeightDerivative_radius_bound hp w hu
  obtain ⟨H2, hH2, hDmix2⟩ := ground_rayHeightDerivative_radius_bound hp z hv
  obtain ⟨K1, hK1, hfar1⟩ := ground_rieszExtension_ray_far_height_bounds hp w hu
  obtain ⟨K2, hK2, hfar2⟩ := ground_rieszExtension_ray_far_height_bounds hp z hv
  let C := (lambda * mu) * C1 + C2
  let D := (lambda * mu ^ 2) * D1 * mu ^ (fractionalOrder params.alpha - 1) + D2
  let B := (lambda * mu) * B1 * mu ^ (params.alpha - 1) + B2
  let H := (lambda * mu ^ 2) * H1 * mu ^ (params.alpha - 1) + H2
  let K := max ((lambda * mu) * K1 * mu ^ (params.alpha - (params.N : ℝ) - 1) + K2)
    ((lambda * mu ^ 2) * K1 * mu ^ (params.alpha - (params.N : ℝ) - 1) + K2)
  refine ⟨C, D, B, H, K, by dsimp [C]; positivity, by dsimp [D]; positivity,
    by dsimp [B]; positivity, by dsimp [H]; positivity, by dsimp [K]; positivity, ?_⟩
  intro theta htheta r hr y hy
  have hr1 : |mu * r| ≤ mu * L := by
    rw [abs_mul, abs_of_pos hmu]
    exact mul_le_mul_of_nonneg_left hr hmu.le
  have hn1 := hnear1 theta htheta (mu * r) hr1 (mu * y) (mul_pos hmu hy)
  have hn2 := hnear2 theta htheta r hr y hy
  have hf1 := hfar1 theta htheta (mu * r) (mu * y) (mul_pos hmu hy)
  have hf2 := hfar2 theta htheta r y hy
  have hRi := ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r hy
  have hYi := ground_comparisonRayHeightDerivative_eq hp w z hu hv theta r hy
  have hSi : deriv (fun t : ℝ => comparisonRaySpatialDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      lambda mu theta t y) r =
      (lambda * mu ^ 2) *
        deriv (fun t : ℝ => raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          theta t (mu * y)) (mu * r) -
        deriv (fun t : ℝ => raySpatialDerivative params.alpha (plasmaDensity (params := params) z)
          theta t y) r :=
    ground_centerMatchingComparison_second_deriv_ray hp w z hu hv theta r hy
  have hDi := ground_comparisonRayHeightDerivative_deriv_scaled_radius hp w z hu hv theta r hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRi]
    have h1 : |raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        theta (mu * r) (mu * y)| ≤ C1 * (mu * y) ^ (0 : ℝ) := by
      simpa only [raySpatialDerivative, Real.rpow_zero, mul_one] using hn1.1
    have h2 : |raySpatialDerivative params.alpha (plasmaDensity (params := params) z)
        theta r y| ≤ C2 * y ^ (0 : ℝ) := by
      simpa only [raySpatialDerivative, Real.rpow_zero, mul_one] using hn2.1
    simpa only [C, lambda, mu, Real.rpow_zero, mul_one] using
      scaled_difference_power_bound hmu hy hl1 h1 h2
  · rw [hSi]
    have h1 : |deriv (fun t : ℝ => raySpatialDerivative params.alpha
        (plasmaDensity (params := params) w) theta t (mu * y)) (mu * r)| ≤
          D1 * (mu * y) ^ (fractionalOrder params.alpha - 1) := hn1.2
    have h2 : |deriv (fun t : ℝ => raySpatialDerivative params.alpha
        (plasmaDensity (params := params) z) theta t y) r| ≤
          D2 * y ^ (fractionalOrder params.alpha - 1) := hn2.2
    exact scaled_difference_power_bound hmu hy hl2 h1 h2
  · rw [hYi]
    have h1 : |rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        theta (mu * r) (mu * y)| ≤ B1 * (mu * y) ^ (params.alpha - 1) := by
      simpa only [rayHeightDerivative, Real.norm_eq_abs] using hY1 ((mu * r) • theta) (mu * y) (mul_pos hmu hy)
    have h2 : |rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
        theta r y| ≤ B2 * y ^ (params.alpha - 1) := by
      simpa only [rayHeightDerivative, Real.norm_eq_abs] using hY2 (r • theta) y hy
    exact scaled_difference_power_bound hmu hy hl1 h1 h2
  · rw [hDi]
    exact scaled_difference_power_bound hmu hy hl2
      (hDmix1 theta htheta (mu * r) (mu * y) (mul_pos hmu hy)) (hDmix2 theta htheta r y hy)
  · rw [hRi]
    have hb := scaled_difference_power_bound hmu hy hl1 hf1.1 hf2.1
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hy.le (params.alpha - (params.N : ℝ) - 1)))
  · rw [hSi]
    have hb := scaled_difference_power_bound hmu hy hl2 hf1.2.1 hf2.2.1
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hy.le (params.alpha - (params.N : ℝ) - 1)))
  · rw [hYi]
    have hb := scaled_difference_power_bound hmu hy hl1 hf1.2.2 hf2.2.2
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hy.le (params.alpha - (params.N : ℝ) - 1)))

theorem ground_comparisonRayEnergy_radialDerivative_local_majorant {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) {L : ℝ} (hL : 0 ≤ L) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioi 0) ∧
      ∀ theta : Space params.N, ‖theta‖ = 1 → ∀ r : ℝ, |r| ≤ L →
        ∀ y : ℝ, 0 < y →
          ‖comparisonRayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta r y‖ ≤ M y := by
  obtain ⟨C, D, B, H, K, hC, hD, hB, hH, hK, hbound⟩ :=
    ground_comparisonRay_fields_bounds hp w z hu hv hL
  let M : ℝ → ℝ := fun y => if y ≤ 1 then
      (2 * C * D) * y ^ (-params.alpha / 2) + (2 * B * H) * y ^ (params.alpha - 1)
    else (2 * K * K) * y ^ (params.alpha - 2 * (params.N : ℝ) - 1) +
      (2 * K * H) * y ^ (params.alpha - (params.N : ℝ) - 1)
  have hN : 0 < (params.N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1)
  have h0R : IntegrableOn (fun y : ℝ => y ^ (-params.alpha / 2)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [hp.2.2.1]))
  have h0Y : IntegrableOn (fun y : ℝ => y ^ (params.alpha - 1)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith [hp.isAdmissible.alpha_pos]))
  have hInfR : IntegrableOn (fun y : ℝ => y ^ (params.alpha - 2 * (params.N : ℝ) - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hp.isAdmissible.alpha_lt_N]) zero_lt_one
  have hInfY : IntegrableOn (fun y : ℝ => y ^ (params.alpha - (params.N : ℝ) - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hp.isAdmissible.alpha_lt_N]) zero_lt_one
  have h0 : IntegrableOn M (Ioc 0 1) := by
    apply IntegrableOn.congr_fun ((h0R.const_mul (2 * C * D)).add (h0Y.const_mul (2 * B * H)))
      _ measurableSet_Ioc
    intro y hy
    simp only [M, if_pos hy.2, Pi.add_apply]
  have hInf : IntegrableOn M (Ioi 1) := by
    apply IntegrableOn.congr_fun ((hInfR.const_mul (2 * K * K)).add (hInfY.const_mul (2 * K * H)))
      _ measurableSet_Ioi
    intro y hy
    simp only [M, if_neg (not_le.mpr (mem_Ioi.mp hy)), Pi.add_apply]
  refine ⟨M, ?_, ?_⟩
  · simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using h0.union hInf
  intro theta htheta r hr y hy
  obtain ⟨hRn, hSn, hYn, hDn, hRf, hSf, hYf⟩ := hbound theta htheta r hr y hy
  by_cases hy1 : y ≤ 1
  · have hR0 : |comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y| ≤ C * y ^ (0 : ℝ) := by
      simpa only [Real.rpow_zero, mul_one] using hRn
    have h1 : 1 - params.alpha + 0 + (fractionalOrder params.alpha - 1) = -params.alpha / 2 := by
      unfold fractionalOrder; ring
    have h2 : 1 - params.alpha + (params.alpha - 1) + (params.alpha - 1) = params.alpha - 1 := by ring
    have hb := weighted_product_difference_bound (a := 1 - params.alpha)
      hy hC hD hB hH hR0 hSn hYn hDn
    simpa only [comparisonRayEnergyRadialDerivative, M, if_pos hy1, h1, h2] using hb
  · have h1 : 1 - params.alpha + (params.alpha - (params.N : ℝ) - 1) +
        (params.alpha - (params.N : ℝ) - 1) = params.alpha - 2 * (params.N : ℝ) - 1 := by ring
    have h2 : 1 - params.alpha + (params.alpha - (params.N : ℝ) - 1) +
        (params.alpha - 1) = params.alpha - (params.N : ℝ) - 1 := by ring
    have hb := weighted_product_difference_bound (a := 1 - params.alpha)
      hy hK hK hK hH hRf hSf hYf hDn
    simpa only [comparisonRayEnergyRadialDerivative, M, if_neg hy1, h1, h2] using hb

theorem ground_comparisonRayEnergy_radialDerivative_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (comparisonRayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  obtain ⟨M, hM, hbound⟩ := ground_comparisonRayEnergy_radialDerivative_local_majorant
    hp w z hu hv (abs_nonneg r)
  apply hM.mono' (ground_comparisonRayEnergy_radialDerivative_aestronglyMeasurable hp w z hu hv theta r)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact hbound theta htheta r le_rfl y (mem_Ioi.mp hy)

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def comparisonRayHeightEnergyIntegral {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r : ℝ) : ℝ :=
  ∫ y : ℝ in Ioi 0, comparisonRayEnergyHeightIntegrand alpha rho sigma lambda mu theta r y

def comparisonRayKineticHamiltonian {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r : ℝ) : ℝ :=
  (extensionConstant (fractionalOrder alpha) / 2) *
    comparisonRayHeightEnergyIntegral alpha rho sigma lambda mu theta r

theorem ground_comparisonRayHeightEnergyIntegral_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    HasDerivAt (comparisonRayHeightEnergyIntegral params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta)
      (∫ y : ℝ in Ioi 0, comparisonRayEnergyRadialDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r y) r := by
  let F : ℝ → ℝ → ℝ := fun t y => comparisonRayEnergyHeightIntegrand params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y
  let F' : ℝ → ℝ → ℝ := fun t y => comparisonRayEnergyRadialDerivative params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y
  obtain ⟨M, hM, hbound⟩ := ground_comparisonRayEnergy_radialDerivative_local_majorant
    hp w z hu hv (show 0 ≤ |r| + 1 by linarith [abs_nonneg r])
  have hs : Ioo (r - 1) (r + 1) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hFmeas : ∀ᶠ t : ℝ in 𝓝 r,
      AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun t =>
      (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta t).2.2.aestronglyMeasurable
  have hFI : Integrable (F r) (volume.restrict (Ioi 0)) :=
    (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r).2.2
  have hF'meas : AEStronglyMeasurable (F' r) (volume.restrict (Ioi 0)) :=
    ground_comparisonRayEnergy_radialDerivative_aestronglyMeasurable hp w z hu hv theta r
  have hB : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0),
      ∀ t ∈ Ioo (r - 1) (r + 1), ‖F' t y‖ ≤ M y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro t ht
    have htL : |t| ≤ |r| + 1 := by
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le r, ht.1]
      · linarith [le_abs_self r, ht.2]
    exact hbound theta htheta t htL y (mem_Ioi.mp hy)
  have hdiff : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0),
      ∀ t ∈ Ioo (r - 1) (r + 1), HasDerivAt (fun v : ℝ => F v y) (F' t y) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro t ht
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (ground_comparisonRayEnergy_hasDerivAt_radius hp w z hu hv theta t
      (mem_Ioi.mp hy)).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun v => by
      simp only [F, F', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFmeas hFI hF'meas hB hM hdiff
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.2.hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [comparisonRayHeightEnergyIntegral, F, F',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem ground_comparisonRayKineticHamiltonian_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    HasDerivAt (comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta)
      ((extensionConstant (fractionalOrder params.alpha) / 2) *
        ∫ y : ℝ in Ioi 0, comparisonRayEnergyRadialDerivative params.alpha
          (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
          (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r y) r := by
  have hd := (ground_comparisonRayHeightEnergyIntegral_hasDerivAt_radius hp w z hu hv htheta r).const_mul
    (extensionConstant (fractionalOrder params.alpha) / 2)
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [comparisonRayKineticHamiltonian, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaComparisonTrace (params : Parameters) (u v : Profile params.N)
    (x : Space params.N) : ℝ :=
  centerMatchingAmplitude params u v *
    (potential params u (centerMatchingDilation params u v • x) - 1) -
      (potential params v x - 1)

def plasmaComparisonSource (params : Parameters) (u v : Profile params.N)
    (x : Space params.N) : ℝ :=
  max (centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1)) 0 ^ plasmaExponent params.q -
    max (potential params v x - 1) 0 ^ plasmaExponent params.q

private theorem positive_dilation_tendsto_zero_right {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun y : ℝ => mu * y) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun y : ℝ => mu * y) (𝓝[>] 0) (𝓝 (mu * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_pos hmu (mem_Ioi.mp hy)

theorem centerMatchingDilation_rpow_alpha {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    centerMatchingDilation params u v ^ params.alpha =
      centerMatchingAmplitude params u v ^ (plasmaExponent params.q - 1) := by
  have hl := centerMatchingAmplitude_pos hp w z hu hv
  unfold centerMatchingDilation
  rw [← Real.rpow_mul hl.le]
  congr 1
  exact div_mul_cancel₀ _ hp.isAdmissible.alpha_pos.ne'

theorem centerMatching_flux_coefficient {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    centerMatchingAmplitude params u v * centerMatchingDilation params u v ^ params.alpha =
      centerMatchingAmplitude params u v ^ plasmaExponent params.q := by
  have hl := centerMatchingAmplitude_pos hp w z hu hv
  calc
    _ = centerMatchingAmplitude params u v ^ (1 : ℝ) *
        centerMatchingAmplitude params u v ^ (plasmaExponent params.q - 1) := by
      rw [Real.rpow_one, centerMatchingDilation_rpow_alpha hp w z hu hv]
    _ = centerMatchingAmplitude params u v ^ ((1 : ℝ) + (plasmaExponent params.q - 1)) :=
      (Real.rpow_add hl 1 (plasmaExponent params.q - 1)).symm
    _ = _ := by congr 1; ring

private theorem positivePart_rpow_mul {lambda : ℝ} (hl : 0 ≤ lambda) (t kappa : ℝ) :
    max (lambda * t) 0 ^ kappa = lambda ^ kappa * max t 0 ^ kappa := by
  have hm : max (lambda * t) 0 = lambda * max t 0 := by
    rw [mul_max_of_nonneg t 0 hl, mul_zero]
  rw [hm, Real.mul_rpow hl (le_max_right _ _)]

theorem centerMatching_scaled_density_eq_source {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    (centerMatchingAmplitude params u v * centerMatchingDilation params u v ^ params.alpha) *
      plasmaDensity (params := params) w (centerMatchingDilation params u v • x) -
        plasmaDensity (params := params) z x = plasmaComparisonSource params u v x := by
  rw [centerMatching_flux_coefficient hp w z hu hv,
    plasmaDensity_eq_positivePart w hu hp.p_eq_two,
    plasmaDensity_eq_positivePart z hv hp.p_eq_two]
  unfold plasmaComparisonSource
  rw [positivePart_rpow_mul (centerMatchingAmplitude_pos hp w z hu hv).le]

theorem plasmaComparisonTrace_origin {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    plasmaComparisonTrace params u v 0 = 0 := by
  have hpos : 0 < potential params u 0 - 1 := by
    have hs := (OriginalPositiveInverse.ground_support_p_eq_two w hu hp.p_eq_two).1
    have hg := (ground_potential_gt_one_iff w hu hp.p_eq_two 0).2
      (by simpa only [norm_zero] using hs)
    exact sub_pos.mpr hg
  unfold plasmaComparisonTrace centerMatchingAmplitude
  rw [smul_zero, div_mul_cancel₀ _ hpos.ne', sub_self]

private theorem comparison_normalized_flux_scaling {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (lambda d : ℝ) {mu : ℝ} (hmu : 0 < mu) (x : Space N) {y : ℝ} (hy : 0 < y) :
    -d * y ^ (1 - alpha) *
        deriv (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu x t) y =
      (lambda * mu ^ alpha) * (-d * (mu * y) ^ (1 - alpha) *
        deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)) -
      (-d * y ^ (1 - alpha) * deriv (fun t : ℝ => rieszExtension alpha sigma x t) y) := by
  have hpow : mu ^ alpha * mu ^ (1 - alpha) = mu := by
    rw [← Real.rpow_add hmu, show alpha + (1 - alpha) = 1 by ring, Real.rpow_one]
  have hf : (lambda * mu ^ alpha) * (-d * (mu * y) ^ (1 - alpha) *
      deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)) =
      (lambda * mu) * (-d * y ^ (1 - alpha) *
        deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)) := by
    rw [Real.mul_rpow hmu.le hy.le]
    calc
      _ = lambda * (mu ^ alpha * mu ^ (1 - alpha)) *
          (-d * y ^ (1 - alpha) *
            deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)) := by ring
      _ = _ := by rw [hpow]
  rw [plasmaComparisonExtension_deriv_height ha haN hrho hsigma lambda hmu x hy, hf]
  ring

theorem ground_centerMatchingComparison_tendsto_normalized_flux {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) * y ^ (1 - params.alpha) *
      deriv (fun t : ℝ =>
        plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) x t) y)
      (𝓝[>] 0) (𝓝 (plasmaComparisonSource params u v x)) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have ht := positive_dilation_tendsto_zero_right hmu
  have h1 := (ground_rieszExtension_tendsto_normalized_flux hp w hu (mu • x)).comp ht
  have h2 := ground_rieszExtension_tendsto_normalized_flux hp z hv x
  have h := (Filter.Tendsto.const_mul (lambda * mu ^ params.alpha) h1).sub h2
  have hactual : Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) *
      y ^ (1 - params.alpha) * deriv (fun t : ℝ =>
        plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) lambda mu x t) y)
      (𝓝[>] 0) (𝓝 ((lambda * mu ^ params.alpha) * plasmaDensity (params := params) w (mu • x) -
        plasmaDensity (params := params) z x)) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (comparison_normalized_flux_scaling hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
      lambda (extensionConstant (fractionalOrder params.alpha)) hmu x (mem_Ioi.mp hy)).symm
  have hs : (lambda * mu ^ params.alpha) * plasmaDensity (params := params) w (mu • x) -
      plasmaDensity (params := params) z x = plasmaComparisonSource params u v x :=
    centerMatching_scaled_density_eq_source hp w z hu hv x
  rw [hs] at hactual
  exact hactual

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaSlope (kappa t : ℝ) : ℝ := kappa * max t 0 ^ (kappa - 1)

def plasmaDividedDifference (kappa a b : ℝ) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..1, plasmaSlope kappa (t * a + (1 - t) * b)

theorem plasmaSlope_continuous {kappa : ℝ} (hk : 1 < kappa) :
    Continuous (plasmaSlope kappa) := by
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))

theorem plasmaSlope_nonneg {kappa : ℝ} (hk : 1 < kappa) (t : ℝ) :
    0 ≤ plasmaSlope kappa t :=
  mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right t 0) _)

theorem plasmaSlope_monotone {kappa : ℝ} (hk : 1 < kappa) :
    Monotone (plasmaSlope kappa) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right a 0) (max_le_max hab le_rfl) (by linarith))
    (by linarith)

theorem plasmaSlope_lt {kappa a b : ℝ} (hk : 1 < kappa) (ha : 0 < a) (hab : a < b) :
    plasmaSlope kappa a < plasmaSlope kappa b := by
  have hb : 0 < b := ha.trans hab
  unfold plasmaSlope
  rw [max_eq_left ha.le, max_eq_left hb.le]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab (by linarith)) (by linarith)

theorem plasmaDividedDifference_intervalIntegrable {kappa : ℝ} (hk : 1 < kappa)
    (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * b)) volume 0 1 := by
  have hc : Continuous (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * b)) :=
    (plasmaSlope_continuous hk).comp (by fun_prop)
  exact hc.intervalIntegrable 0 1

theorem plasmaDividedDifference_nonneg {kappa : ℝ} (hk : 1 < kappa) (a b : ℝ) :
    0 ≤ plasmaDividedDifference kappa a b := by
  have hfinite := plasmaDividedDifference_intervalIntegrable hk a b
  apply intervalIntegral.integral_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  intro t ht
  exact plasmaSlope_nonneg hk _

theorem plasmaDividedDifference_diagonal (kappa a : ℝ) :
    plasmaDividedDifference kappa a a = plasmaSlope kappa a := by
  have hf : (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * a)) =
      (fun _ : ℝ => plasmaSlope kappa a) := by
    funext t
    congr 1
    ring
  unfold plasmaDividedDifference
  rw [hf]
  simp

set_option maxHeartbeats 1000000 in

theorem plasmaDividedDifference_mul_sub {kappa : ℝ} (hk : 1 < kappa) (a b : ℝ) :
    plasmaDividedDifference kappa a b * (a - b) =
      plasmaNonlinearity kappa a - plasmaNonlinearity kappa b := by
  let F : ℝ → ℝ := fun t => plasmaNonlinearity kappa (t * a + (1 - t) * b)
  let G : ℝ → ℝ := fun t => plasmaSlope kappa (t * a + (1 - t) * b) * (a - b)
  have hd : ∀ t : ℝ, HasDerivAt F (G t) t := by
    intro t
    have haff : HasDerivAt (fun z : ℝ => z * a + (1 - z) * b) (a - b) t := by
      have hraw := ((hasDerivAt_id t).mul_const a).add
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const b)
      exact hraw.congr_deriv (by ring)
    have hraw := (plasmaNonlinearity_hasDerivAt hk (t * a + (1 - t) * b)).comp t haff
    simpa only [F, G, plasmaSlope, Function.comp_def] using hraw
  have hG : IntervalIntegrable G volume 0 1 := by
    have hc : Continuous (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * b)) :=
      (plasmaSlope_continuous hk).comp (by fun_prop)
    exact (hc.mul continuous_const).intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (f := F) (f' := G) (fun t _ => hd t) hG
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1,
        plasmaSlope kappa (t * a + (1 - t) * b) * (a - b) := by
      rw [plasmaDividedDifference, intervalIntegral.integral_mul_const]
    _ = _ := by
      simpa only [G, F, one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add] using hFTC

theorem plasmaDividedDifference_mono {kappa a0 a1 b0 b1 : ℝ} (hk : 1 < kappa)
    (ha : a0 ≤ a1) (hb : b0 ≤ b1) :
    plasmaDividedDifference kappa a0 b0 ≤ plasmaDividedDifference kappa a1 b1 := by
  apply intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (plasmaDividedDifference_intervalIntegrable hk a0 b0)
    (plasmaDividedDifference_intervalIntegrable hk a1 b1)
  intro t ht
  apply plasmaSlope_monotone hk
  exact add_le_add (mul_le_mul_of_nonneg_left ha ht.1)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2))

theorem plasmaDividedDifference_lt_active {kappa a0 a1 b0 b1 : ℝ} (hk : 1 < kappa)
    (ha : a0 < a1) (hb : b0 < b1) (hactive : 0 < a0 ∨ 0 < b0) :
    plasmaDividedDifference kappa a0 b0 < plasmaDividedDifference kappa a1 b1 := by
  have hc (a b : ℝ) : Continuous (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * b)) :=
    (plasmaSlope_continuous hk).comp (by fun_prop)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show (0 : ℝ) < 1 by norm_num) (hc a0 b0).continuousOn (hc a1 b1).continuousOn
  · intro t ht
    apply plasmaSlope_monotone hk
    exact add_le_add (mul_le_mul_of_nonneg_left ha.le ht.1.le)
      (mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr ht.2))
  · rcases hactive with hapos | hbpos
    · refine ⟨1, by constructor <;> norm_num, ?_⟩
      simpa only [one_mul, sub_self, zero_mul, add_zero] using plasmaSlope_lt hk hapos ha
    · refine ⟨0, by constructor <;> norm_num, ?_⟩
      simpa only [zero_mul, sub_zero, one_mul, zero_add] using plasmaSlope_lt hk hbpos hb

theorem plasmaDividedDifference_eq_zero_of_nonpos {kappa a b : ℝ}
    (hk : 1 < kappa) (ha : a ≤ 0) (hb : b ≤ 0) :
    plasmaDividedDifference kappa a b = 0 := by
  have hz : plasmaDividedDifference kappa 0 0 = 0 := by
    rw [plasmaDividedDifference_diagonal]
    simp only [plasmaSlope, max_self,
      Real.zero_rpow (by linarith : kappa - 1 ≠ 0), mul_zero]
  have hle := plasmaDividedDifference_mono hk ha hb
  rw [hz] at hle
  exact le_antisymm hle (plasmaDividedDifference_nonneg hk a b)

def plasmaComparisonCoefficient (params : Parameters) (u v : Profile params.N)
    (x : Space params.N) : ℝ :=
  plasmaDividedDifference (plasmaExponent params.q)
    (centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1))
    (potential params v x - 1)

theorem plasmaComparisonCoefficient_mul_trace {params : Parameters}
    (hp : OriginalSlice params) (u v : Profile params.N) (x : Space params.N) :
    plasmaComparisonCoefficient params u v x * plasmaComparisonTrace params u v x =
      plasmaComparisonSource params u v x := by
  simpa only [plasmaComparisonCoefficient, plasmaComparisonTrace, plasmaComparisonSource,
    plasmaNonlinearity] using plasmaDividedDifference_mul_sub hp.exponent_gt_one
      (centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • x) - 1))
      (potential params v x - 1)

private theorem original_comparison_trace_levels_strictAnti {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (fun r : ℝ => centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • (r • theta)) - 1)) (Ici 0) ∧
    StrictAntiOn (fun r : ℝ => potential params v (r • theta) - 1) (Ici 0) := by
  have hl := centerMatchingAmplitude_pos hp w z hu hv
  have hm := centerMatchingDilation_pos hp w z hu hv
  have hU := TfcTf000.P2Mass.ground_potential_strictAntiOn_general hu w htheta
  have hV := TfcTf000.P2Mass.ground_potential_strictAntiOn_general hv z htheta
  constructor
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := mem_Ici.mp ha
    have hb0 : 0 ≤ b := mem_Ici.mp hb
    have horder := hU (mul_nonneg hm.le ha0) (mul_nonneg hm.le hb0)
      (mul_lt_mul_of_pos_left hab hm)
    simpa only [smul_smul] using mul_lt_mul_of_pos_left (sub_lt_sub_right horder 1) hl
  · intro a ha b hb hab
    exact sub_lt_sub_right (hV ha hb hab) 1

theorem ground_plasmaComparisonCoefficient_antitoneOn {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    AntitoneOn (fun r : ℝ => plasmaComparisonCoefficient params u v (r • theta)) (Ici 0) := by
  obtain ⟨hA, hB⟩ := original_comparison_trace_levels_strictAnti hp w z hu hv htheta
  intro a ha b hb hab
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact plasmaDividedDifference_mono hp.exponent_gt_one (hA ha hb hlt).le (hB ha hb hlt).le
  · exact le_rfl

theorem ground_plasmaComparisonCoefficient_lt_of_active {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a < b)
    (hactive : 0 < centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • (b • theta)) - 1) ∨
      0 < potential params v (b • theta) - 1) :
    plasmaComparisonCoefficient params u v (b • theta) <
      plasmaComparisonCoefficient params u v (a • theta) := by
  obtain ⟨hA, hB⟩ := original_comparison_trace_levels_strictAnti hp w z hu hv htheta
  exact plasmaDividedDifference_lt_active hp.exponent_gt_one (hA ha hb hab) (hB ha hb hab) hactive

end TfcTf000.P2Fractional
end
