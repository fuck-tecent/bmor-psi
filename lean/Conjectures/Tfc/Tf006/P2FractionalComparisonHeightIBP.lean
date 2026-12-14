import Conjectures.Tfc.Tf006.P2FractionalComparisonHeightProduct
import Conjectures.Tfc.Tf006.P2FractionalComparisonIntegralDerivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine two-ground open-height FTC and physical comparison kinetic identity

F044 / TF006 original Section6. The actual rescaled comparison retains
the constant tail. Only the genuine one-sided boundary limits are
used; the totalized product value or differentiability at height0 is not
assumed. Every split integral is paid L1. The original Gamma d_s and the
derived (N-1)/r factor are retained.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

/-- The true improper-height FTC uses the paid normalized trace, not the totalized endpoint value. -/
theorem ground_comparisonRayHeightBoundaryProductDerivative_normalized_integral {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ in Ioi 0, -extensionConstant (fractionalOrder params.alpha) *
      comparisonRayHeightBoundaryProductDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) =
      -(deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
        plasmaComparisonSource params u v (r • theta.1)) := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  let J : ℝ → ℝ := comparisonRayHeightBoundaryProduct params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r
  let J' : ℝ → ℝ := comparisonRayHeightBoundaryProductDerivative params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r
  let c : ℝ := -extensionConstant (fractionalOrder params.alpha)
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => c * J t) (c * J' y) y := by
    intro y hy
    have hraw := (ground_comparisonRayHeightBoundaryProduct_hasDerivAt_height hp w z hu hv theta
      hr (mem_Ioi.mp hy)).const_mul c
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact hraw.hasFDerivAt.isLittleOTVS.congr_left fun t => by
      simp only [J, J', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have h1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 y := by
    intro y hy
    exact hasDerivAt_const y (1 : ℝ)
  have hint : IntegrableOn
      (fun y : ℝ => (c * J' y) * 1 + (c * J y) * 0) (Ioi 0) := by
    apply IntegrableOn.congr_fun
      ((ground_comparisonRayHeightBoundaryProductDerivative_height_integrable hp w z hu hv htheta r).const_mul c)
      _ measurableSet_Ioi
    intro y hy
    simp only [J', mul_one, mul_zero, add_zero]
  have hzero : Tendsto ((fun y : ℝ => c * J y) * (fun _ : ℝ => (1 : ℝ)))
      (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
        plasmaComparisonSource params u v (r • theta.1))) := by
    apply Filter.Tendsto.congr' _
      (ground_comparisonRayHeightBoundaryProduct_tendsto_normalized_boundary hp w z hu hv theta.1 r)
    exact Eventually.of_forall fun y => by simp only [c, J, Pi.mul_apply, mul_one]
  have htop : Tendsto ((fun y : ℝ => c * J y) * (fun _ : ℝ => (1 : ℝ)))
      atTop (𝓝 (0 : ℝ)) := by
    have ht := (ground_comparisonRayHeightBoundaryProduct_tendsto_zero_atTop hp w z hu hv htheta r).const_mul c
    apply Filter.Tendsto.congr' _ (show Tendsto (fun y : ℝ => c * J y) atTop (𝓝 (0 : ℝ)) by
      simpa only [J, mul_zero] using ht)
    exact Eventually.of_forall fun y => by simp only [Pi.mul_apply, mul_one]
  have hFTC := MeasureTheory.integral_Ioi_deriv_mul_eq_sub
    (u := fun y : ℝ => c * J y) (u' := fun y : ℝ => c * J' y)
    (v := fun _ : ℝ => (1 : ℝ)) (v' := fun _ : ℝ => (0 : ℝ))
    hd h1 hint hzero htop
  simpa only [c, J', mul_one, mul_zero, add_zero, zero_sub] using hFTC

/-- The genuine kinetic derivative includes the physical dimension term and actual source boundary term. -/
theorem ground_comparisonRayKineticHamiltonian_hasDerivAt_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1)
      (-extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
          (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
            (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) ^ 2) -
        deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
          plasmaComparisonSource params u v (r • theta.1)) r := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  let F : ℝ → ℝ := fun y => y ^ (1 - params.alpha) *
    (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) ^ 2
  let G : ℝ → ℝ := comparisonRayEnergyRadialDerivative params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r
  let ds : ℝ := extensionConstant (fractionalOrder params.alpha)
  let a : ℝ := ((params.N : ℝ) - 1) / r
  have hF : IntegrableOn F (Ioi 0) := (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r).1
  have hG : IntegrableOn G (Ioi 0) :=
    ground_comparisonRayEnergy_radialDerivative_height_integrable hp w z hu hv htheta r
  have heq :
      (∫ y : ℝ in Ioi 0, -ds * comparisonRayHeightBoundaryProductDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) =
      (ds * a) * (∫ y : ℝ in Ioi 0, F y) +
        (ds / 2) * (∫ y : ℝ in Ioi 0, G y) := by
    calc
      _ = ∫ y : ℝ in Ioi 0,
          ((fun t : ℝ => (ds * a) * F t) + (fun t : ℝ => (ds / 2) * G t)) y := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          simp only [Pi.add_apply, comparisonRayHeightBoundaryProductDerivative, F, G, a]
          ring
      _ = (∫ y : ℝ in Ioi 0, (ds * a) * F y) +
          (∫ y : ℝ in Ioi 0, (ds / 2) * G y) :=
        integral_add (hF.const_mul (ds * a)) (hG.const_mul (ds / 2))
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hb := ground_comparisonRayHeightBoundaryProductDerivative_normalized_integral hp w z hu hv theta hr
  have hvalue :
      -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
          (∫ y : ℝ in Ioi 0, F y) -
        deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
          plasmaComparisonSource params u v (r • theta.1) =
      (ds / 2) * (∫ y : ℝ in Ioi 0, G y) := by
    change (∫ y : ℝ in Ioi 0, -ds * comparisonRayHeightBoundaryProductDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) = _ at hb
    rw [heq] at hb
    have hc : -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r =
        -(ds * a) := by dsimp only [ds, a]; ring
    rw [hc]
    linarith [hb]
  exact (ground_comparisonRayKineticHamiltonian_hasDerivAt_radius hp w z hu hv htheta r).congr_deriv hvalue.symm

/-- The literal derivative identity is a consequence of genuine differentiability and true height FTC. -/
theorem ground_comparisonRayKineticHamiltonian_deriv_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    deriv (comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1) r =
      -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
          (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
            (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta.1 r y) ^ 2) -
        deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) r *
          plasmaComparisonSource params u v (r • theta.1) :=
  (ground_comparisonRayKineticHamiltonian_hasDerivAt_identity hp w z hu hv theta hr).deriv

end TfcTf000.P2Fractional
