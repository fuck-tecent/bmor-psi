import Conjectures.Tfc.Tf006.P2FractionalSourceSpatialDerivatives
import Conjectures.Tfc.Tf006.P2FractionalEnergyKernelBounds
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual pointwise large-height derivative bounds for the Hamiltonian

F044 / TF006, original consumer Section 6. The paid physical gradient
envelope is bounded at every spatial point by its height-only power.
True signed source L1 and compact-C1 source-derivative L1 give actual
first, second ray and height derivative bounds. These are the far-height
majorants; no Hamiltonian differentiation or boundary limit is assumed.
-/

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

/-- The actual physical envelope has the sharp spatially uniform height power. -/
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

/-- True signed L1 gives bounds for the actual spatial and actual height derivatives. -/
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

/-- The actual compact source derivative is truly L1 before the second-row bound. -/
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

/-- Every original ground pays the true first, second-ray and height large-height powers. -/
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
