import Conjectures.Tfc.Tf006.P2FractionalComparisonHeightIBP
import Conjectures.Tfc.Tf006.P2FractionalComparisonLocalTerm
import Conjectures.Tfc.Tf006.P2FractionalRadialExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual original-pair Hamiltonian cancellation, nonincrease and origin

F044 / TF006, source Section6. The genuine comparison kinetic integral
and the actual local product a*w^2/2 define Phi. Global C1 of a is not
assumed: the paid f*w/2 identity gives the genuine local derivative and
the continuous cancellation Gamma. All dimension/Gamma constants stay
fixed, including the zero geometric term when N=1. Radial infinity and
strict finite-interval consequences are separate obligations.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

def comparisonRayHamiltonian (params : Parameters) (u v : Profile params.N)
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (theta : Space params.N) (r : ℝ) : ℝ :=
  comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
    (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
    (centerMatchingDilation params u v) theta r +
      plasmaComparisonLocalTerm params u v (r • theta)

/-- Genuine all-real kinetic differentiability and the actual local product give true continuity. -/
theorem ground_comparisonRayHamiltonian_continuous {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    Continuous (comparisonRayHamiltonian params u v w z theta) := by
  have hK : Continuous (comparisonRayKineticHamiltonian params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta) :=
    continuous_iff_continuousAt.mpr fun r =>
      (ground_comparisonRayKineticHamiltonian_hasDerivAt_radius hp w z hu hv htheta r).continuousAt
  have hline : Continuous (fun r : ℝ => r • theta) := continuous_id.smul continuous_const
  have hL := (ground_plasmaComparisonLocalTerm_contDiff_one hp w z hu hv).continuous.comp hline
  change Continuous (fun r : ℝ =>
    comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r + plasmaComparisonLocalTerm params u v (r • theta))
  exact hK.add hL

/-- Actual f*wprime cancels in the true physical comparison Hamiltonian derivative. -/
theorem ground_comparisonRayHamiltonian_hasDerivAt_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (comparisonRayHamiltonian params u v w z theta.1)
      (-extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
        (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
          (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta.1 r y) ^ 2) +
        plasmaComparisonCancellation params u v theta.1 r / 2) r := by
  have hK := ground_comparisonRayKineticHamiltonian_hasDerivAt_identity hp w z hu hv theta hr
  have hL := ground_plasmaComparisonLocalTerm_hasDerivAt_ray hp w z hu hv theta.1 r
  have hd := (hK.add hL).congr_deriv
    (g' := -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
      (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
        (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta.1 r y) ^ 2) +
      plasmaComparisonCancellation params u v theta.1 r / 2) (by ring)
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [comparisonRayHamiltonian, Pi.add_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- The literal derivative follows from genuine differentiability of the actual Phi. -/
theorem ground_comparisonRayHamiltonian_deriv_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    deriv (comparisonRayHamiltonian params u v w z theta.1) r =
      -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
        (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
          (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta.1 r y) ^ 2) +
        plasmaComparisonCancellation params u v theta.1 r / 2 :=
  (ground_comparisonRayHamiltonian_hasDerivAt_identity hp w z hu hv theta hr).deriv

/-- True nonnegative geometric energy and the derived nonpositive Gamma give derivative nonpositivity. -/
theorem ground_comparisonRayHamiltonian_deriv_nonpos {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    deriv (comparisonRayHamiltonian params u v w z theta.1) r ≤ 0 := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hds : 0 < extensionConstant (fractionalOrder params.alpha) :=
    extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2
  have hN : 0 ≤ (params.N : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hp.1
    linarith
  have hA : 0 ≤ extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r :=
    div_nonneg (mul_nonneg hds.le hN) hr.le
  have hI : 0 ≤ ∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
      (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta.1 r y) ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _) (sq_nonneg _)
  have hG := ground_plasmaComparisonCancellation_nonpos hp w z hu hv htheta hr
  rw [ground_comparisonRayHamiltonian_deriv_identity hp w z hu hv theta hr]
  have hgeom : -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
      (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
        (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta.1 r y) ^ 2) ≤ 0 := by
    calc
      _ = -(extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
        (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
          (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta.1 r y) ^ 2)) := by ring
      _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hA hI)
  linarith

/-- The actual comparison Phi is nonincreasing on the entire nonnegative radius interval. -/
theorem ground_comparisonRayHamiltonian_antitoneOn {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) :
    AntitoneOn (comparisonRayHamiltonian params u v w z theta.1) (Ici 0) := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (ground_comparisonRayHamiltonian_continuous hp w z hu hv htheta).continuousOn
  · intro r hr
    have hpos : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    exact (ground_comparisonRayHamiltonian_hasDerivAt_identity hp w z hu hv theta hpos).differentiableAt.differentiableWithinAt
  · intro r hr
    have hpos : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    exact ground_comparisonRayHamiltonian_deriv_nonpos hp w z hu hv theta hpos

/-- Actual radial symmetry and matching at the origin give the true negative square energy identity. -/
theorem ground_comparisonRayHamiltonian_origin_identity {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    comparisonRayHamiltonian params u v w z theta 0 =
      -(extensionConstant (fractionalOrder params.alpha) / 2) *
        ∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
          (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta 0 y) ^ 2 := by
  have htrace := plasmaComparisonTrace_origin hp w z hu hv
  have hlocal : plasmaComparisonLocalTerm params u v 0 = 0 := by
    rw [plasmaComparisonLocalTerm, htrace]
    simp
  have hR : ∀ y : ℝ, 0 < y → comparisonRaySpatialDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta 0 y = 0 := by
    intro y hy
    exact ground_centerMatchingComparison_deriv_ray_origin hp w z hu hv theta hy
  have hfinite := ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta 0
  have heq :
      (∫ y : ℝ in Ioi 0, comparisonRayEnergyHeightIntegrand params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta 0 y) =
      -(∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
        (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta 0 y) ^ 2) := by
    calc
      _ = ∫ y : ℝ in Ioi 0, -(y ^ (1 - params.alpha) *
          (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta 0 y) ^ 2) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        simp only [comparisonRayEnergyHeightIntegrand, hR y (mem_Ioi.mp hy), zero_pow (by norm_num : 2 ≠ 0)]
        ring
      _ = _ := integral_neg _
  simp only [comparisonRayHamiltonian, zero_smul, hlocal, add_zero,
    comparisonRayKineticHamiltonian, comparisonRayHeightEnergyIntegral]
  rw [heq]
  ring

/-- The actual origin value is nonpositive; no endpoint smoothness or height-zero value is asserted. -/
theorem ground_comparisonRayHamiltonian_origin_nonpos {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    comparisonRayHamiltonian params u v w z theta 0 ≤ 0 := by
  rw [ground_comparisonRayHamiltonian_origin_identity hp w z hu hv htheta]
  have hds : 0 < extensionConstant (fractionalOrder params.alpha) :=
    extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2
  have hI : 0 ≤ ∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
      (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta 0 y) ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _) (sq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hds.le (by norm_num))) hI

/-- The genuine origin sign and nonincrease give Phi<=0 at every nonnegative real radius. -/
theorem ground_comparisonRayHamiltonian_nonpos {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 ≤ r) :
    comparisonRayHamiltonian params u v w z theta.1 r ≤ 0 := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  exact le_trans ((ground_comparisonRayHamiltonian_antitoneOn hp w z hu hv theta)
    (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr (le_refl (0 : ℝ))) (show r ∈ Ici 0 from hr) hr)
    (ground_comparisonRayHamiltonian_origin_nonpos hp w z hu hv htheta)

end TfcTf000.P2Fractional
