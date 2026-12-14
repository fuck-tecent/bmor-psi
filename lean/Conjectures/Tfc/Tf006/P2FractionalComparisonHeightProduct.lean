import Conjectures.Tfc.Tf006.P2FractionalComparisonIntegralDerivative
import Conjectures.Tfc.Tf006.P2FractionalComparisonLocalTerm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual two-ground height boundary product and its genuine open-side limits

F044 / TF006, original Section6. True scaled mixed and second-height
derivatives precede the physical product rule and actual radial PDE.
The source coefficient ds and (N-1)/r are exact. At height zero only
the actual right-side trace is used; no totalized value or endpoint
smoothness is asserted. Constant tail remains in the comparison.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

def comparisonRayHeightBoundaryProduct {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  y ^ (1 - alpha) *
    (comparisonRaySpatialDerivative alpha rho sigma lambda mu theta r y *
      comparisonRayHeightDerivative alpha rho sigma lambda mu theta r y)

def comparisonRayHeightBoundaryProductDerivative {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  -(((N : ℝ) - 1) / r) * y ^ (1 - alpha) *
    (comparisonRaySpatialDerivative alpha rho sigma lambda mu theta r y) ^ 2 -
      comparisonRayEnergyRadialDerivative alpha rho sigma lambda mu theta r y / 2

/-- Verbatim private-access reuse from frozen ComparisonBoundary2; exact source is bound before code. -/
private theorem positive_dilation_tendsto_zero_right {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun y : ℝ => mu * y) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun y : ℝ => mu * y) (𝓝[>] 0) (𝓝 (mu * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_pos hmu (mem_Ioi.mp hy)

/-- Actual scaled original mixed derivatives give the true comparison mixed derivative. -/
theorem ground_comparisonRaySpatialDerivative_hasDerivAt_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r)
      (deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y) r) y := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rieszExtension_ray_mixed_hasDerivAt_height hp w hu theta (mu * r) (mul_pos hmu hy)
  have h2 := ground_rieszExtension_ray_mixed_hasDerivAt_height hp z hv theta r hy
  have hraw := ((h1.comp y ((hasDerivAt_id y).const_mul mu)).const_mul (lambda * mu)).sub h2
  have hDi := ground_comparisonRayHeightDerivative_deriv_scaled_radius hp w z hu hv theta r hy
  have hvalue : (lambda * mu) *
      (deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        theta t (mu * y)) (mu * r) * (mu * 1)) -
      deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
        theta t y) r =
      deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        lambda mu theta t y) r := by
    calc
      _ = (lambda * mu ^ 2) *
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          theta t (mu * y)) (mu * r) -
        deriv (fun t : ℝ => rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
          theta t y) r := by ring
      _ = _ := hDi.symm
  have heq : comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) lambda mu theta r =ᶠ[𝓝 y]
      (fun a : ℝ => (lambda * mu) *
        raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta (mu * r) (mu * a) -
        raySpatialDerivative params.alpha (plasmaDensity (params := params) z) theta r a) := by
    filter_upwards [Ioi_mem_nhds hy] with a ha
    exact ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r (mem_Ioi.mp ha)
  have hd := (hraw.congr_deriv hvalue).congr_of_eventuallyEq heq
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun a => by
    simp only [lambda, mu, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- Genuine original second-height derivatives supply the actual comparison second-height derivative. -/
theorem ground_comparisonRayHeightDerivative_hasDerivAt_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r)
      (deriv (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r) y) y := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := (rieszExtension_deriv_hasDerivAt_height hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
      ((mu * r) • theta) (mul_pos hmu hy)).2
  have h2 := (rieszExtension_deriv_hasDerivAt_height hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable z hv hp.p_eq_two) (r • theta) hy).2
  have hraw := ((h1.comp y ((hasDerivAt_id y).const_mul mu)).const_mul (lambda * mu)).sub h2
  have heq : comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) lambda mu theta r =ᶠ[𝓝 y]
      (fun a : ℝ => (lambda * mu) *
        rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta (mu * r) (mu * a) -
        rayHeightDerivative params.alpha (plasmaDensity (params := params) z) theta r a) := by
    filter_upwards [Ioi_mem_nhds hy] with a ha
    exact ground_comparisonRayHeightDerivative_eq hp w z hu hv theta r (mem_Ioi.mp ha)
  have hd := hraw.congr_of_eventuallyEq heq
  have hd' := hd.congr_deriv hd.deriv.symm
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd'.hasFDerivAt.isLittleOTVS.congr_left fun a => by
    simp only [lambda, mu, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- True product differentiation and the actual comparison PDE give the complete physical height identity. -/
theorem ground_comparisonRayHeightBoundaryProduct_hasDerivAt_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : UnitSphere params.N)
    {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    HasDerivAt (comparisonRayHeightBoundaryProduct params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta.1 r)
      (comparisonRayHeightBoundaryProductDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta.1 r y) y := by
  let R := comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
    (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
    (centerMatchingDilation params u v) theta.1
  let Y := comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
    (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
    (centerMatchingDilation params u v) theta.1
  have hR := ground_comparisonRaySpatialDerivative_hasDerivAt_height hp w z hu hv theta.1 r hy
  have hY := ground_comparisonRayHeightDerivative_hasDerivAt_height hp w z hu hv theta.1 r hy
  have hpow := Real.hasDerivAt_rpow_const (p := 1 - params.alpha) (Or.inl hy.ne')
  have hraw := hpow.mul (hR.mul hY)
  have hPDE := ground_centerMatchingComparison_radial_weighted_PDE hp w z hu hv theta hr hy
  change deriv (fun t : ℝ => R t y) r + ((params.N : ℝ) - 1) / r * R r y +
    deriv (Y r) y + (1 - params.alpha) / y * Y r y = 0 at hPDE
  have hsecond : deriv (Y r) y = -deriv (fun t : ℝ => R t y) r -
      ((params.N : ℝ) - 1) / r * R r y - (1 - params.alpha) / y * Y r y := by linarith [hPDE]
  have hvalue : (1 - params.alpha) * y ^ (1 - params.alpha - 1) * (R r y * Y r y) +
      y ^ (1 - params.alpha) *
        (deriv (fun t : ℝ => Y t y) r * Y r y + R r y * deriv (Y r) y) =
      comparisonRayHeightBoundaryProductDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta.1 r y := by
    rw [hsecond, Real.rpow_sub_one hy.ne']
    dsimp only [comparisonRayHeightBoundaryProductDerivative, comparisonRayEnergyRadialDerivative, R, Y]
    field_simp
    <;> ring
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  have hd := hraw.congr_deriv (g' := comparisonRayHeightBoundaryProductDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y)
    (by simpa only [R, Y, Pi.mul_apply] using hvalue)
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun a => by
    simp only [comparisonRayHeightBoundaryProduct, Pi.mul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- The actual comparison boundary-product derivative is genuinely height L1. -/
theorem ground_comparisonRayHeightBoundaryProductDerivative_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (comparisonRayHeightBoundaryProductDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  have hR := (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r).1
  have hE := ground_comparisonRayEnergy_radialDerivative_height_integrable hp w z hu hv htheta r
  apply IntegrableOn.congr_fun
    ((hR.const_mul (-(((params.N : ℝ) - 1) / r))).sub (hE.const_mul (1 / 2)))
    _ measurableSet_Ioi
  intro y hy
  simp only [Pi.sub_apply, comparisonRayHeightBoundaryProductDerivative]
  ring

/-- The actual radial derivative tends to the derivative of the true original comparison trace. -/
theorem ground_comparisonRaySpatialDerivative_tendsto_trace_deriv {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N) (r : ℝ) :
    Tendsto (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r)) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hU := (((ground_potential_contDiff_one hp w hu).comp hline).differentiable one_ne_zero (mu * r)).hasDerivAt
  have hV := (((ground_potential_contDiff_one hp z hv).comp hline).differentiable one_ne_zero r).hasDerivAt
  have hraw := ((((hU.comp r ((hasDerivAt_id r).const_mul mu)).sub_const 1).const_mul lambda).sub
    (hV.sub_const 1))
  have hvalue : lambda * (deriv (fun t : ℝ => potential params u (t • theta)) (mu * r) * (mu * 1)) -
      deriv (fun t : ℝ => potential params v (t • theta)) r =
      (lambda * mu) * deriv (fun t : ℝ => potential params u (t • theta)) (mu * r) -
        deriv (fun t : ℝ => potential params v (t • theta)) r := by ring
  have hd : HasDerivAt (fun t : ℝ => plasmaComparisonTrace params u v (t • theta))
      ((lambda * mu) * deriv (fun t : ℝ => potential params u (t • theta)) (mu * r) -
        deriv (fun t : ℝ => potential params v (t • theta)) r) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hraw.congr_deriv hvalue).hasFDerivAt.isLittleOTVS.congr_left fun t => by
      simp only [plasmaComparisonTrace, lambda, mu, smul_smul, Function.comp_apply, Pi.sub_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [hd.deriv]
  have h1 := (ground_rieszExtension_ray_deriv_tendsto_potential hp w hu theta (mu * r)).comp
    (positive_dilation_tendsto_zero_right hmu)
  have h2 := ground_rieszExtension_ray_deriv_tendsto_potential hp z hv theta r
  apply Filter.Tendsto.congr' _ ((h1.const_mul (lambda * mu)).sub h2)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r (mem_Ioi.mp hy)).symm

/-- The genuine normalized product right trace is f times w-prime, including the retained tail. -/
theorem ground_comparisonRayHeightBoundaryProduct_tendsto_normalized_boundary {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N) (r : ℝ) :
    Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) *
      comparisonRayHeightBoundaryProduct params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r *
        plasmaComparisonSource params u v (r • theta))) := by
  have hR := ground_comparisonRaySpatialDerivative_tendsto_trace_deriv hp w z hu hv theta r
  have hY := ground_centerMatchingComparison_tendsto_normalized_flux hp w z hu hv (r • theta)
  apply Filter.Tendsto.congr' _ (hR.mul hY)
  exact Eventually.of_forall fun y => by
    simp only [comparisonRayHeightBoundaryProduct, comparisonRayHeightDerivative]
    ring

/-- Actual far-height field decay makes the real comparison boundary product tend to zero. -/
theorem ground_comparisonRayHeightBoundaryProduct_tendsto_zero_atTop {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    Tendsto (comparisonRayHeightBoundaryProduct params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) atTop (𝓝 0) := by
  obtain ⟨C, D, B, H, K, hC, hD, hB, hH, hK, hbound⟩ :=
    ground_comparisonRay_fields_bounds hp w z hu hv (abs_nonneg r)
  have hN : 0 < (params.N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1)
  have hpow : Tendsto (fun y : ℝ => y ^ (params.alpha - 2 * (params.N : ℝ) - 1)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop
      (show 0 < -(params.alpha - 2 * (params.N : ℝ) - 1) by linarith [hp.isAdmissible.alpha_lt_N])
  have hlim : Tendsto (fun y : ℝ => (K * K) *
      y ^ (params.alpha - 2 * (params.N : ℝ) - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (K * K)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
  obtain ⟨hRn, hSn, hYn, hDn, hR, hS, hY⟩ := hbound theta htheta r le_rfl y hy
  calc
    _ = y ^ (1 - params.alpha) *
      (|comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta r y| *
        |comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta r y|) := by
      rw [comparisonRayHeightBoundaryProduct, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ y ^ (1 - params.alpha) *
      ((K * y ^ (params.alpha - (params.N : ℝ) - 1)) *
        (K * y ^ (params.alpha - (params.N : ℝ) - 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hR hY (abs_nonneg _) (mul_nonneg hK (Real.rpow_nonneg hy.le _)))
        (Real.rpow_nonneg hy.le _)
    _ = K * K * y ^ (params.alpha - 2 * (params.N : ℝ) - 1) := by
      rw [show y ^ (1 - params.alpha) *
        ((K * y ^ (params.alpha - (params.N : ℝ) - 1)) *
          (K * y ^ (params.alpha - (params.N : ℝ) - 1))) =
        K * K * ((y ^ (1 - params.alpha) * y ^ (params.alpha - (params.N : ℝ) - 1)) *
          y ^ (params.alpha - (params.N : ℝ) - 1)) by ring]
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]
      congr 2
      ring

end TfcTf000.P2Fractional
