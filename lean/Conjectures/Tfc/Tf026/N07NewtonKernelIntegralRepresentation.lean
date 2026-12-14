import Conjectures.Tfc.Tf026.N07NewtonConvolution
import Conjectures.Tfc.Tf026.N07NewtonKernelDensity
import Conjectures.Tfc.Tf026.N07NewtonKernelSpaces
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Signed Newton representation of the weaker integral Jacobi class

F041 / original final corollary. The input has only continuity, the original
zeroth-order weight and the literal Gamma-kernel integral equation. Its
positive-radius derivatives are derived from the all-radius shell formula.
No C2 regularity or derivative weights are assumed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelIntegralRepresentation

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadial TfcTf000.NewtonConvolution
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelDensity
open TfcTf000.SmallSetInteraction

/-- A measurable continuous even extension of the actual signed radial
density. Values on negative radii are auxiliary and change no spatial row. -/
def signedEvenDensity (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (Z : ℝ → ℝ) (r : ℝ) : ℝ :=
  signedRadialDensity params u theta Z |r|

theorem signedEvenDensity_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p < 2) (theta : UnitSphere params.N)
    {sigma : ℝ} {Z : ℝ → ℝ} (hZ : WeightedContinuousVariation sigma Z) :
    Continuous (signedEvenDensity params u theta Z) :=
  (signedRadialDensity_continuousOn hu hp2 theta hZ).comp_continuous continuous_abs
    (fun r => mem_Ici.mpr (abs_nonneg r))

theorem signedEvenDensity_moments_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) :
    IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * signedEvenDensity params u theta Z s) (Ioi 0) ∧
      IntegrableOn (fun s : ℝ => s * signedEvenDensity params u theta Z s) (Ioi 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hm := signedRadialDensity_moment_integrable hu hN ha w hp2 theta hZ hsigma
    (by linarith : 0 ≤ (params.N : ℝ) - 1)
    (by linarith : ((params.N : ℝ) - 1) + 1 <
      sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
  have ht := signedRadialDensity_moment_integrable hu hN ha w hp2 theta hZ hsigma
    (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith : (1 : ℝ) + 1 < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
  constructor
  · apply hm.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [signedEvenDensity, abs_of_pos (mem_Ioi.mp hs)]
  · apply ht.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [Real.rpow_one, signedEvenDensity, abs_of_pos (mem_Ioi.mp hs)]

/-- The original weak integral equation has the literal radial Newton
formula at every positive radius, with its actual Gamma coefficient. -/
theorem ground_integral_variation_eq_radialPotential {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x)
    {r : ℝ} (hr : 0 < r) :
    Z r = radialPotential params.N (signedEvenDensity params u theta Z) r := by
  have heq : signedSpatialDensity params u Z =
      fun y : Space params.N => signedEvenDensity params u theta Z ‖y‖ := by
    rw [signedSpatialDensity_eq_radial hu hN ha w theta Z]
    funext y
    simp only [signedEvenDensity, abs_of_nonneg (norm_nonneg y)]
  have hspace : Integrable (fun y : Space params.N => signedEvenDensity params u theta Z ‖y‖)
      (lebesgue params.N) := by
    rw [← heq]
    exact signedSpatialDensity_integrable hu hN ha w hp2 theta hZ hsigma hgamma
  have hlocal := signedSpatialDensity_locally_bounded hu hN ha w hp2 theta hZ (r • theta.1)
  rw [heq] at hlocal
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by
    simpa only [norm_positive_smul_sphere theta hr] using hr)
  have hrow := densityPotential_eq_radialPotential hN hspace hx hlocal
  rw [← heq, norm_positive_smul_sphere theta hr] at hrow
  have hZr := hIntegral (r • theta.1)
  rw [norm_positive_smul_sphere theta hr] at hZr
  exact hZr.trans hrow

/-- Genuine first derivative of the weak integral input at positive radii.
It is the signed integrated flux, not an extra regularity premise. -/
theorem ground_integral_variation_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (evenProfile Z) (radialSlope params.N (signedEvenDensity params u theta Z) r) r := by
  have hc := signedEvenDensity_continuous hu hp2 theta hZ
  obtain ⟨hm, ht⟩ := signedEvenDensity_moments_integrable hu hN ha w hp2 theta hZ hsigma hgamma
  apply (radialPotential_hasDerivAt hN hc.measurable hm ht hr hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  rw [evenProfile_of_nonneg Z hs0.le]
  exact ground_integral_variation_eq_radialPotential hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hs0

/-- Genuine second derivative at positive radii, still with no C2 or
derivative-weight input. Its coefficient is the original Jacobi density. -/
theorem ground_integral_variation_hasDerivAt_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (evenProfile Z))
      (-((params.N : ℝ) - 1) / r * radialSlope params.N (signedEvenDensity params u theta Z) r -
        signedEvenDensity params u theta Z r) r := by
  have hc := signedEvenDensity_continuous hu hp2 theta hZ
  have hm := (signedEvenDensity_moments_integrable hu hN ha w hp2 theta hZ hsigma hgamma).1
  apply (radialSlope_hasDerivAt hc.measurable hm hr hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hs).deriv

end TfcTf000.NewtonKernelIntegralRepresentation
