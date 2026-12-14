import Conjectures.Tfc.Tf000.ReflectionCenter
import Conjectures.Tfc.Tf026.N07NewtonKernelDifferential
import Conjectures.Tfc.Tf026.N07NewtonKernelIntegralWeights
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Literal original weaker radial Newton integral-kernel exclusion

F041 / TF007 final corollary. The input is continuous and has only its stated
zeroth-order weight and actual Gamma integral equation. Center C2, the Jacobi
equation and all three original derivative weights are derived by the
preceding consumers. The final theorem constructs a unit axis from N>=3.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelIntegral

open TfcTf000.NewtonRepresentation TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelIntegralRegularity
open TfcTf000.NewtonKernelIntegralWeights TfcTf000.NewtonKernelDifferential
open TfcTf000.SmallSetInteraction TfcTf000.ReflectionCenter

/-- Original weaker kernel corollary on a genuine unit ray. The strict
source interval 0<sigma<N-2 and its actual gamma>N condition are retained. -/
theorem ground_integral_kernel_trivial_on_ray {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hsigma : 0 < sigma) (_hsigma_m : sigma < (params.N : ℝ) - 2)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hZ : WeightedContinuousVariation sigma Z)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    ∀ r ≥ 0, Z r = 0 := by
  have hz := ground_integral_variation_toWeightedC2 hu hN ha w hp2 theta hZ hsigma.le hgamma hIntegral
  have hODE := ground_integral_variation_jacobiEquation hu hN ha w hp2 theta hZ hsigma.le hgamma hIntegral
  have hzero := ground_weighted_jacobi_kernel_trivial hu hN ha w hp2 theta hz hODE
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using hzero r hr

/-- Literal original weak radial Gamma integral-kernel exclusion, without an
auxiliary unit-sphere witness or any derivative hypothesis in its interface. -/
theorem ground_integral_kernel_trivial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    {sigma : ℝ} {Z : ℝ → ℝ} (hsigma : 0 < sigma)
    (hsigma_m : sigma < (params.N : ℝ) - 2)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hZ : WeightedContinuousVariation sigma Z)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    ∀ r ≥ 0, Z r = 0 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  exact ground_integral_kernel_trivial_on_ray hu hN ha w hp2 theta hsigma hsigma_m hgamma hZ hIntegral

/-- Equality of the actual original continuous radial functions on the
unchanged Euclidean space follows from the same weak integral hypotheses. -/
theorem ground_integral_kernel_eq_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    {sigma : ℝ} {Z : ℝ → ℝ} (hsigma : 0 < sigma)
    (hsigma_m : sigma < (params.N : ℝ) - 2)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hZ : WeightedContinuousVariation sigma Z)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    (fun x : Space params.N => Z ‖x‖) = (fun _ => 0) := by
  funext x
  exact ground_integral_kernel_trivial hu hN ha w hp2 hsigma hsigma_m hgamma hZ hIntegral ‖x‖ (norm_nonneg x)

end TfcTf000.NewtonKernelIntegral
