import Conjectures.Tfc.Tf006.P2FractionalComparisonHeightRows
import Conjectures.Tfc.Tf006.P2FractionalHamiltonianRadialDerivative
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# True radial derivative and height measurability of the original comparison row

F044 / TF006, original Section6. Actual comparison C2 and true scaled
original height-gradient derivatives supply the product-rule inputs.
The generic countable-difference-quotient proof below is an attributed
verbatim private-access reuse, recorded before code in
comparison-radial-derivative-reuse-v1.json. It earns no new generic-result
credit. All original inputs and the comparison constant tail are retained.
-/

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

/-- Exact generic private-access reuse from frozen HamiltonianRadialDerivative2. -/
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

/-- The actual comparison height derivative has the genuine scaled radial derivative. -/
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

/-- Literal radial derivative equality follows from the genuine derivative producer. -/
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

/-- Every comparison's actual height derivative is truly radially differentiable. -/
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

/-- Product differentiation gives the true radial derivative of the actual signed comparison row. -/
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

/-- A true countable radial derivative limit pays actual fixed-height AE measurability. -/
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
