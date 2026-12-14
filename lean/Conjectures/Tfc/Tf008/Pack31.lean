import Conjectures.Tfc.Tf001.PotentialRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Tfc.Tf008.Pack16
import Conjectures.Tfc.Tf008.Pack24
import Conjectures.Tfc.Tf008.Pack27
import Conjectures.Tfc.Tf008.Pack28

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Derived signed Newton representation and variation mass coefficient

F041 / D1. The physical Jacobi equation and its regular-origin flux first
identify the scalar Newton derivative. The weighted zero limit removes the
only remaining constant. Absolute moments, spatial integrability and local
bounds are paid by the original source coefficient and actual variation
weight. The exact Gamma convolution, including the origin, and signed tail
coefficient are conclusions, never assumptions.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelRepresentation

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonConvolution TfcTf000.NewtonTail
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonSubcriticalTailInputs
open TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelDensity
open TfcTf000.NewtonKernelFlux TfcTf000.SmallSetInteraction

/-- The signed remainder uses absolute moments; positivity of the density
is not an input. -/
theorem signed_radialTail_scaled_tendsto_zero {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialTail rho r) atTop (𝓝 0) := by
  have hmabs : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * |rho s|) (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hmass.norm _ measurableSet_Ioi
    intro s hs
    change ‖s ^ ((N : ℝ) - 1) * rho s‖ = s ^ ((N : ℝ) - 1) * |rho s|
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs.le _),
      Real.norm_eq_abs]
  have htabs : IntegrableOn (fun s => s * |rho s|) (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun htail.norm _ measurableSet_Ioi
    intro s hs
    change ‖s * rho s‖ = s * |rho s|
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hs, Real.norm_eq_abs]
  have hlim := radialTail_scaled_tendsto_zero hN hmabs htabs (fun s _ => abs_nonneg (rho s))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg
    (r ^ ((N : ℝ) - 2) * radialTail rho r))) _ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
  calc
    ‖radialTail rho r‖ ≤ ∫ s in Ioi r, ‖s * rho s‖ := norm_integral_le_integral_norm _
    _ = radialTail (fun s => |rho s|) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change ‖s * rho s‖ = s * |rho s|
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hr.trans hs), Real.norm_eq_abs]

private theorem scaled_radialPotential_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    r ^ ((N : ℝ) - 2) * radialPotential N rho r =
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by
  have hp : r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, show ((N : ℝ) - 2) + (2 - (N : ℝ)) = 0 by ring,
      Real.rpow_zero]
  rw [radialPotential]
  calc
    _ = ((r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ))) * radialMass N rho r +
        r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by ring
    _ = _ := by rw [hp, one_mul]

/-- The signed scalar Newton integral has its actual mass coefficient. -/
theorem signed_radialPotential_scaled_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialPotential N rho r) atTop
      (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
  have hlim : Tendsto (fun r =>
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2))
      atTop (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
    simpa only [add_zero] using
      ((radialMass_tendsto_total hmass).add
        (signed_radialTail_scaled_tendsto_zero hN hmass htail)).div_const ((N : ℝ) - 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaled_radialPotential_eq hr).symm

/-- No prescribed far-field value is needed: the signed Newton integral
itself tends to zero. -/
theorem signed_radialPotential_tendsto_zero {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ))) :
    Tendsto (radialPotential N rho) atTop (𝓝 0) := by
  have hm : 0 < (N : ℝ) - 2 := by
    have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlim := (signed_radialPotential_scaled_tendsto hN hmass htail).mul
    (tendsto_rpow_neg_atTop hm)
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hp : r ^ ((N : ℝ) - 2) * r ^ (-((N : ℝ) - 2)) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  calc
    _ = (r ^ ((N : ℝ) - 2) * r ^ (-((N : ℝ) - 2))) * radialPotential N rho r := by ring
    _ = _ := by rw [hp, one_mul]

/-- Forgetting derivative bounds retains exactly the weak zeroth weight. -/
theorem weightedC2_toContinuous {m : ℝ} {z : ℝ → ℝ}
    (hz : WeightedC2Variation m z) : WeightedContinuousVariation m z := by
  refine ⟨hz.regular.continuous.continuousOn, ?_⟩
  obtain ⟨C, hC, hb⟩ := hz.bounded
  exact ⟨C, hC, fun r hr => (hb r hr).1⟩

/-- D1's scalar representation is derived from the differential equation.
The regular origin removes the flux constant, and the genuine weighted
zero limit removes the potential constant. -/
theorem jacobi_eq_radialPotential {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : WeightedC2Variation ((N : ℝ) - 2) z)
    (hODE : JacobiEquation (N : ℝ) a z)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * (a s * z s)) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * (a s * z s)) (Ioi (0 : ℝ))) :
    ∀ r > 0, z r = radialPotential N (fun s => a s * z s) r := by
  have hc : Continuous (fun s => a s * z s) := ha.mul hz.regular.continuous
  have hd : ∀ r > 0, HasDerivAt
      (fun s => z s - radialPotential N (fun t => a t * z t) s) 0 r := by
    intro r hr
    have h := ((hz.regular.differentiable (by norm_num) r).hasDerivAt).sub
      (radialPotential_hasDerivAt hN hc.measurable hmass htail hr hc.continuousAt)
    change HasDerivAt (fun s => z s - radialPotential N (fun t => a t * z t) s)
      (deriv z r - radialSlope N (fun s => a s * z s) r) r at h
    simpa only [jacobi_deriv_eq_radialSlope hN hz.regular hODE ha.continuousOn hr,
      sub_self] using h
  obtain ⟨c, hconst⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv)
  have hm : 0 < (N : ℝ) - 2 := by
    have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hzero : Tendsto (fun r => z r - radialPotential N (fun t => a t * z t) r)
      atTop (𝓝 0) := by
    simpa only [sub_zero] using (hz.tendsto_zero hm).1.sub
      (signed_radialPotential_tendsto_zero hN hmass htail)
  have hclim : Tendsto (fun r => z r - radialPotential N (fun t => a t * z t) r)
      atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hconst r hr).symm
  have hc0 : c = 0 := tendsto_nhds_unique hclim hzero
  intro r hr
  have he := hconst r hr
  rw [hc0] at he
  exact sub_eq_zero.mp he

/-- Both scalar moments needed by the signed representation are paid by the
actual admissible exponent gap; no moment premise reaches the source consumer. -/
theorem ground_jacobi_moments_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z) :
    IntegrableOn (fun r => r ^ ((params.N : ℝ) - 1) *
      signedRadialDensity params u theta z r) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun r => r * signedRadialDensity params u theta z r) (Ioi (0 : ℝ)) := by
  have hn : (3 : ℝ) ≤ params.N := by exact_mod_cast hN
  have hk := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hm : 0 ≤ (params.N : ℝ) - 2 := by linarith
  have hgamma : (params.N : ℝ) + 2 < (params.N : ℝ) - 2 +
      ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1) := by nlinarith
  refine ⟨signedRadialDensity_moment_integrable hu hN ha w hp2 theta (weightedC2_toContinuous hz) hm
    (by linarith) (by linarith), ?_⟩
  simpa only [Real.rpow_one] using signedRadialDensity_moment_integrable hu hN ha w hp2 theta
    (weightedC2_toContinuous hz) hm (d := 1) (by norm_num) (by linarith)

/-- Exact signed scalar Newton representation for the actual original ground. -/
theorem ground_jacobi_eq_radialPotential {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    ∀ r > 0, z r = radialPotential params.N (signedRadialDensity params u theta z) r := by
  obtain ⟨hmass, htail⟩ := ground_jacobi_moments_integrable hu hN ha w hp2 theta hz
  exact jacobi_eq_radialPotential hN (radialJacobiCoefficient_continuous hu hp2 theta)
    hz hODE hmass htail

/-- The whole literal Gamma convolution, including the origin, is a derived
identity. Regularity of the signed convolution is paid, not inserted. -/
theorem ground_jacobi_eq_densityPotential {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    ∀ x : Space params.N, z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u z) x := by
  have hn : (3 : ℝ) ≤ params.N := by exact_mod_cast hN
  have hk := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hgamma : (params.N : ℝ) < (params.N : ℝ) - 2 +
      ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1) := by nlinarith
  have hrho := signedSpatialDensity_integrable hu hN ha w hp2 theta (weightedC2_toContinuous hz)
    (by linarith) hgamma
  have hlocal := signedSpatialDensity_locally_bounded hu hN ha w hp2 theta (weightedC2_toContinuous hz)
  have hradial := signedSpatialDensity_eq_radial hu hN ha w theta z
  have heq : ∀ x : Space params.N, x ≠ 0 → z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u z) x := by
    intro x hx
    have hconv : densityPotential params.N 2 (signedSpatialDensity params u z) x =
        radialPotential params.N (signedRadialDensity params u theta z) ‖x‖ := by
      rw [hradial] at hrho ⊢
      rw [hradial] at hlocal
      exact densityPotential_eq_radialPotential hN hrho hx (hlocal x)
    exact (ground_jacobi_eq_radialPotential hu hN ha w hp2 theta hz hODE ‖x‖
      (norm_pos_iff.mpr hx)).trans hconv.symm
  have hcont := TfcTf000.PotentialRegularity.densityPotential_continuousAt
    (by omega : 1 ≤ params.N) (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) < params.N)
    hrho (hlocal (0 : Space params.N))
  have hray : Tendsto (fun r : ℝ => r • theta.1) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Space params.N)) := by
    have hcRay : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
    have hcAt : ContinuousAt (fun r : ℝ => r • theta.1) (0 : ℝ) := hcRay.continuousAt
    simpa only [zero_smul] using hcAt.tendsto.mono_left nhdsWithin_le_nhds
  have hconv0 : Tendsto (fun r : ℝ => z r) (𝓝[>] (0 : ℝ))
      (𝓝 (densityPotential params.N 2 (signedSpatialDensity params u z) 0)) := by
    apply (hcont.tendsto.comp hray).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hr]
      exact hr)
    simpa only [Function.comp_def, norm_positive_smul_sphere theta hr] using (heq _ hx).symm
  have hzero : z 0 = densityPotential params.N 2 (signedSpatialDensity params u z) 0 :=
    tendsto_nhds_unique (hz.regular.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) hconv0
  intro x
  by_cases hx : x = 0
  · subst x
    simpa only [norm_zero] using hzero
  · exact heq x hx

/-- The signed coefficient is fixed by the actual source, not prescribed. -/
def variationTailCoefficient (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ :=
  (∫ r in Ioi (0 : ℝ), r ^ ((params.N : ℝ) - 1) *
    signedRadialDensity params u theta z r) / ((params.N : ℝ) - 2)

/-- D1's leading variation coefficient exists as a consequence of the
actual differential equation and exact signed representation. -/
theorem ground_jacobi_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r => r ^ ((params.N : ℝ) - 2) * z r) atTop
      (𝓝 (variationTailCoefficient params u theta z)) := by
  obtain ⟨hmass, htail⟩ := ground_jacobi_moments_integrable hu hN ha w hp2 theta hz
  apply (signed_radialPotential_scaled_tendsto hN hmass htail).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [ground_jacobi_eq_radialPotential hu hN ha w hp2 theta hz hODE r hr]

/-- The signed leading derivative flux is derived directly from the equation;
no differentiation of a remainder is used. -/
theorem ground_jacobi_flux_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r => -r ^ ((params.N : ℝ) - 1) * deriv z r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), r ^ ((params.N : ℝ) - 1) *
        signedRadialDensity params u theta z r)) := by
  obtain ⟨hmass, _⟩ := ground_jacobi_moments_integrable hu hN ha w hp2 theta hz
  apply (radialMass_tendsto_total hmass).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hn : ((params.N - 1 : ℕ) : ℝ) = (params.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  rw [← hn, Real.rpow_natCast]
  exact (ground_jacobi_flux_eq_mass hu hN ha hp2 theta hz hODE hr.le).symm

end TfcTf000.NewtonKernelRepresentation
end S01

section S02
/-!
# Original subcritical profiles with a prescribed Newton tail coefficient

F027 / G4a. The actual Newton Volterra identity, actual reaction MVT bound
and actual first tails give a weighted-supremum contraction. All analytic
inputs are paid from original ground states. Equality on the actual tail
is returned to original AE equality through interior inverse Cauchy data.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonTailUniqueness

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint
open TfcTf000.NewtonInteriorIdentity TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalTailInputs

private theorem tail_kernel_nonneg {n r s : ℝ} (hn : 2 < n)
    (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ r ^ (2 - n) * s ^ (n - 1) - s := by
  have hs : 0 < s := hr.trans_le hrs
  have hpow := Real.rpow_le_rpow hr.le hrs (sub_pos.mpr hn).le
  have hpi : r ^ (2 - n) * r ^ (n - 2) = 1 := by
    rw [← Real.rpow_add hr, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
  have hrat : 1 ≤ r ^ (2 - n) * s ^ (n - 2) := by
    rw [← hpi]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
  have hsrow : s ^ (n - 1) = s ^ (n - 2) * s := by
    calc
      _ = s ^ ((n - 2) + 1) := by congr 1; ring
      _ = s ^ (n - 2) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hsrow]
  nlinarith

/-- Exact integration of the same nonnegative power kernel as G4.1.
This is proved from the two ordinary convergent improper power integrals. -/
private theorem tail_kernel_power {n a r : ℝ} (hn : 2 < n)
    (ha : n < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) ∧
      r ^ (n - 2) / (n - 2) *
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
          r ^ (n - a) / ((a - n) * (a - 2)) := by
  have hna : n - 1 - a < -1 := by linarith
  have h2a : 1 - a < -1 := by linarith
  have hI1 := integrableOn_Ioi_rpow_of_lt hna hr
  have hI2 := integrableOn_Ioi_rpow_of_lt h2a hr
  have heq : EqOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))
      (fun s : ℝ => r ^ (2 - n) * s ^ (n - 1 - a) - s ^ (1 - a)) (Ioi r) := by
    intro s hs
    have hs0 := hr.trans (mem_Ioi.mp hs)
    calc
      _ = r ^ (2 - n) * (s ^ (n - 1) * s ^ (-a)) - s ^ (1 : ℝ) * s ^ (-a) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0,
          show n - 1 + -a = n - 1 - a by ring, show (1 : ℝ) + -a = 1 - a by ring]
  have hI : IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) :=
    IntegrableOn.congr_fun ((hI1.const_mul (r ^ (2 - n))).sub hI2) heq.symm measurableSet_Ioi
  refine ⟨hI, ?_⟩
  have hInt : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
      r ^ (2 - n) * (-r ^ (n - a) / (n - a)) - (-r ^ (2 - a) / (2 - a)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => heq hs),
      integral_sub (hI1.const_mul _) hI2, integral_const_mul,
      integral_Ioi_rpow_of_lt hna hr, integral_Ioi_rpow_of_lt h2a hr,
      show n - 1 - a + 1 = n - a by ring, show (1 : ℝ) - a + 1 = 2 - a by ring]
  have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
    rw [← Real.rpow_add hr, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
  have hpa : r ^ (n - 2) * r ^ (2 - a) = r ^ (n - a) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [hInt]
  calc
    _ = (-(r ^ (n - 2) * r ^ (2 - n)) * r ^ (n - a) / (n - a) +
        (r ^ (n - 2) * r ^ (2 - a)) / (2 - a)) / (n - 2) := by ring
    _ = (-r ^ (n - a) / (n - a) + r ^ (n - a) / (2 - a)) / (n - 2) := by
      rw [hpi, hpa]
      ring
    _ = _ := by
      field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr ha).ne',
        (sub_neg.mpr ha).ne, (sub_neg.mpr (hn.trans ha)).ne,
        (sub_pos.mpr (hn.trans ha)).ne'] <;> ring

private theorem ground_pair_tail_bound {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) :
    ∃ C0 R0 : ℝ, 0 < C0 ∧ 0 < R0 ∧ ∀ r ≥ R0,
      0 < rayPotential params u1 theta1 r ∧ 0 < rayPotential params u2 theta2 r ∧
      rayPotential params u1 theta1 r ≤ C0 * r ^ (2 - (params.N : ℝ)) ∧
      rayPotential params u2 theta2 r ≤ C0 * r ^ (2 - (params.N : ℝ)) := by
  let C0 : ℝ := max (tailCoefficient params u1) (tailCoefficient params u2) + 1
  have hC0 : 0 < C0 := by
    dsimp only [C0]
    linarith [solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN,
      le_max_left (tailCoefficient params u1) (tailCoefficient params u2)]
  have hC1 : tailCoefficient params u1 < C0 := by
    dsimp only [C0]
    linarith [le_max_left (tailCoefficient params u1) (tailCoefficient params u2)]
  have hC2 : tailCoefficient params u2 < C0 := by
    dsimp only [C0]
    linarith [le_max_right (tailCoefficient params u1) (tailCoefficient params u2)]
  have he1 := (solution_potential_scaled_tendsto hu1.isSolution hu1.isAdmissible hN ha w1 theta1).eventually
    (eventually_lt_nhds hC1)
  have he2 := (solution_potential_scaled_tendsto hu2.isSolution hu2.isAdmissible hN ha w2 theta2).eventually
    (eventually_lt_nhds hC2)
  have he : ∀ᶠ r : ℝ in atTop, 0 < r ∧
      r ^ ((params.N : ℝ) - 2) * rayPotential params u1 theta1 r < C0 ∧
      r ^ ((params.N : ℝ) - 2) * rayPotential params u2 theta2 r < C0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), he1, he2] with r hr h1 h2
    exact ⟨hr, h1, h2⟩
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp he
  refine ⟨C0, R0, hC0, (hR0 R0 le_rfl).1, ?_⟩
  intro r hr
  have h := hR0 r hr
  have hpi : r ^ (2 - (params.N : ℝ)) * r ^ ((params.N : ℝ) - 2) = 1 := by
    rw [← Real.rpow_add h.1, show 2 - (params.N : ℝ) + ((params.N : ℝ) - 2) = 0 by ring,
      Real.rpow_zero]
  have hB1 := mul_le_mul_of_nonneg_left h.2.1.le (Real.rpow_nonneg h.1.le (2 - (params.N : ℝ)))
  have hB2 := mul_le_mul_of_nonneg_left h.2.2.le (Real.rpow_nonneg h.1.le (2 - (params.N : ℝ)))
  rw [← mul_assoc, hpi, one_mul] at hB1 hB2
  exact ⟨hu1.isSolution.potential_pos hu1.isAdmissible _, hu2.isSolution.potential_pos hu2.isAdmissible _,
    by simpa only [mul_comm] using hB1, by simpa only [mul_comm] using hB2⟩

/-- Same actual positive tail coefficient gives equality of the actual
potential rays on a genuine complete tail. There is no assumed Volterra,
reaction Lipschitz or bounded-scaled-tail condition in this consumer. -/
theorem ground_ray_eqOn_tail_of_tailCoefficient_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hell : tailCoefficient params u1 = tailCoefficient params u2) :
    ∃ R : ℝ, 0 < R ∧ EqOn (rayPotential params u1 theta1) (rayPotential params u2 theta2) (Ici R) := by
  let n : ℝ := params.N
  let k : ℝ := sourceDensityExponent params
  let a : ℝ := (n - 2) * k
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hk : 1 < k := (sourceDensityExponent_subcritical_bounds hu1.isAdmissible hN ha hp2).1
  have hna : n < a := by
    have h := (sourceDensityExponent_subcritical_bounds hu1.isAdmissible hN ha hp2).2
    change n + 2 < a at h
    linarith
  have hden : 0 < (a - n) * (a - 2) := mul_pos (sub_pos.mpr hna) (sub_pos.mpr (hn.trans hna))
  obtain ⟨C0, R0, hC0, hR0, hB⟩ := ground_pair_tail_bound hu1 hu2 hN ha w1 w2 theta1 theta2
  let L : ℝ := k * C0 ^ (k - 1)
  have hL : 0 < L := mul_pos (zero_lt_one.trans hk) (Real.rpow_pos_of_pos hC0 _)
  have ht : Tendsto (fun r : ℝ => L * r ^ (n - a) / ((a - n) * (a - 2))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hna)).const_mul L |>.div_const ((a - n) * (a - 2))
    simpa only [neg_sub, mul_zero, zero_div] using h
  have he : ∀ᶠ r : ℝ in atTop, R0 ≤ r ∧ L * r ^ (n - a) / ((a - n) * (a - 2)) < 1 := by
    filter_upwards [eventually_ge_atTop R0, ht.eventually (eventually_lt_nhds zero_lt_one)] with r hR hcon
    exact ⟨hR, hcon⟩
  obtain ⟨R, hRR, hcon⟩ := he.exists
  have hR : 0 < R := hR0.trans_le hRR
  let S : Set ℝ := (fun r : ℝ => r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖) '' Ici R
  have hS : S.Nonempty := ⟨_, ⟨R, mem_Ici.mpr le_rfl, rfl⟩⟩
  have hSb : BddAbove S := by
    refine ⟨2 * C0, ?_⟩
    rintro b ⟨r, hr, rfl⟩
    have hr0 := hR.trans_le hr
    have hBr := hB r (hRR.trans hr)
    have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
      rw [← Real.rpow_add hr0, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
    have hsum := norm_sub_le (rayPotential params u1 theta1 r) (rayPotential params u2 theta2 r)
    rw [Real.norm_of_nonneg hBr.1.le, Real.norm_of_nonneg hBr.2.1.le] at hsum
    calc
      _ ≤ r ^ (n - 2) * (rayPotential params u1 theta1 r + rayPotential params u2 theta2 r) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hr0.le _)
      _ ≤ r ^ (n - 2) * (C0 * r ^ (2 - n) + C0 * r ^ (2 - n)) :=
        mul_le_mul_of_nonneg_left (add_le_add hBr.2.2.1 hBr.2.2.2) (Real.rpow_nonneg hr0.le _)
      _ = 2 * C0 := by
        calc
          _ = 2 * C0 * (r ^ (n - 2) * r ^ (2 - n)) := by ring
          _ = _ := by rw [hpi]; ring
  let M : ℝ := sSup S
  have hMb : ∀ r ≥ R, r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ ≤ M :=
    fun r hr => le_csSup hSb ⟨r, hr, rfl⟩
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hR.le _) (norm_nonneg _)).trans (hMb R le_rfl)
  have hF : ∀ s ≥ R,
      ‖sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)‖ ≤
        L * M * s ^ (-a) := by
    intro s hs
    have hs0 := hR.trans_le hs
    have hBs := hB s (hRR.trans hs)
    have hpi : s ^ (2 - n) * s ^ (n - 2) = 1 := by
      rw [← Real.rpow_add hs0, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
    have hD := mul_le_mul_of_nonneg_left (hMb s hs) (Real.rpow_nonneg hs0.le (2 - n))
    rw [← mul_assoc, hpi, one_mul] at hD
    have hD' : ‖rayPotential params u1 theta1 s - rayPotential params u2 theta2 s‖ ≤ M * s ^ (2 - n) := by
      simpa only [mul_comm] using hD
    have hpow : (s ^ (2 - n)) ^ (k - 1) * s ^ (2 - n) = s ^ (-a) := by
      rw [← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
      congr 1
      dsimp only [a]
      ring
    have hLF := sourceReaction_norm_sub_le_power hu1.isAdmissible hp2 hBs.1 hBs.2.1 hBs.2.2.1 hBs.2.2.2
    calc
      _ ≤ (k * (C0 * s ^ (2 - n)) ^ (k - 1)) * ‖rayPotential params u1 theta1 s - rayPotential params u2 theta2 s‖ := hLF
      _ ≤ (k * (C0 * s ^ (2 - n)) ^ (k - 1)) * (M * s ^ (2 - n)) :=
        mul_le_mul_of_nonneg_left hD' (mul_nonneg (zero_lt_one.trans hk).le
          (Real.rpow_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg hs0.le _)) _))
      _ = L * M * s ^ (-a) := by
        rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hs0.le _)]
        dsimp only [L]
        calc
          _ = k * C0 ^ (k - 1) * M * ((s ^ (2 - n)) ^ (k - 1) * s ^ (2 - n)) := by ring
          _ = _ := by rw [hpow]
  have hcontract : ∀ r ≥ R,
      r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ ≤
        (L * R ^ (n - a) / ((a - n) * (a - 2))) * M := by
    intro r hr
    have hr0 := hR.trans_le hr
    have hi1 := ground_subcritical_volterra hu1 hN ha w1 hp2 theta1 hr0
    have hi2 := ground_subcritical_volterra hu2 hN ha w2 hp2 theta2 hr0
    have hpower := tail_kernel_power hn hna hr0
    have hdiff : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
        (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s))) =
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * sourceReaction params (rayPotential params u1 theta1 s)) -
          (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * sourceReaction params (rayPotential params u2 theta2 s)) := by
      simp only [mul_sub]
      exact integral_sub hi1.1 hi2.1
    have hV : rayPotential params u1 theta1 r - rayPotential params u2 theta2 r =
        -(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s))) / (n - 2) := by
      rw [hi1.2, hi2.2, hell, hdiff]
      ring
    have hmajor : IntegrableOn (fun s : ℝ => L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) (Ioi r) :=
      hpower.1.const_mul (L * M)
    have hJ : ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)))‖ ≤
        ∫ s in Ioi r, L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) := by
      apply norm_integral_le_of_norm_le hmajor
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s hs
      have hsr := mem_Ioi.mp hs
      have hker := tail_kernel_nonneg hn hr0 hsr.le
      calc
        _ = (r ^ (2 - n) * s ^ (n - 1) - s) *
          ‖sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)‖ := by
          rw [norm_mul, Real.norm_of_nonneg hker]
        _ ≤ (r ^ (2 - n) * s ^ (n - 1) - s) * (L * M * s ^ (-a)) :=
          mul_le_mul_of_nonneg_left (hF s (hr.trans hsr.le)) hker
        _ = _ := by ring
    have hpowR : r ^ (n - a) ≤ R ^ (n - a) :=
      Real.rpow_le_rpow_of_nonpos hR hr (sub_neg.mpr hna).le
    calc
      _ = (r ^ (n - 2) / (n - 2)) * ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)))‖ := by
        rw [hV, norm_div, norm_neg, Real.norm_of_nonneg (sub_pos.mpr hn).le]
        ring
      _ ≤ (r ^ (n - 2) / (n - 2)) *
          (∫ s in Ioi r, L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) :=
        mul_le_mul_of_nonneg_left hJ (div_nonneg (Real.rpow_nonneg hr0.le _) (sub_pos.mpr hn).le)
      _ = L * M * ((r ^ (n - 2) / (n - 2)) *
          (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) := by
        rw [integral_const_mul]
        ring
      _ = L * M * (r ^ (n - a) / ((a - n) * (a - 2))) := by rw [hpower.2]
      _ ≤ L * M * (R ^ (n - a) / ((a - n) * (a - 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpowR hden.le) (mul_nonneg hL.le hM)
      _ = _ := by ring
  have hMc : M ≤ (L * R ^ (n - a) / ((a - n) * (a - 2))) * M := by
    apply csSup_le hS
    rintro b ⟨r, hr, rfl⟩
    exact hcontract r hr
  have hMz : M = 0 := by nlinarith
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hw := Real.rpow_pos_of_pos (hR.trans_le hr) (n - 2)
  have hnorm : ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ = 0 := by
    have h := hMb r hr
    rw [hMz] at h
    nlinarith [norm_nonneg (rayPotential params u1 theta1 r - rayPotential params u2 theta2 r)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Exact original prescribed-tail uniqueness in the subcritical sector.
No shooting uniqueness, arbitrary successful-center uniqueness or all-ground
symmetry/existence is concluded. -/
theorem ground_eq_ae_subcritical_of_tailCoefficient_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hell : tailCoefficient params u1 = tailCoefficient params u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  obtain ⟨R, hR, hsame⟩ := ground_ray_eqOn_tail_of_tailCoefficient_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hell
  let r : ℝ := R + 1
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrR : R < r := by dsimp only [r]; linarith
  have hval : rayPotential params u1 theta1 r = rayPotential params u2 theta2 r := hsame hrR.le
  have hevent : rayPotential params u1 theta1 =ᶠ[𝓝 r] rayPotential params u2 theta2 := by
    filter_upwards [Ioi_mem_nhds hrR] with s hs
    exact hsame (mem_Ioi.mp hs).le
  have hd : deriv (rayPotential params u1 theta1) r = deriv (rayPotential params u2 theta2) r := hevent.deriv_eq
  have ht0 : 0 < rayPotential params u1 theta1 r := hu1.isSolution.potential_pos hu1.isAdmissible _
  have ht : sourceLevel params < rayPotential params u1 theta1 r := by
    simpa only [sourceLevel, if_pos hp2] using ht0
  have ht1 : rayPotential params u1 theta1 r < potential params u1 0 := ground_potential_center_gt hu1 hN ha w1 theta1 hr
  have ht2 : rayPotential params u1 theta1 r < potential params u2 0 := by
    rw [hval]
    exact ground_potential_center_gt hu2 hN ha w2 theta2 hr
  have hleft1 := ground_inverseRadius_left hu1 hN ha w1 theta1 hr.le
  have hleft2 : inverseRadius params u2 theta2 (rayPotential params u1 theta1 r) = r := by
    rw [hval]
    exact ground_inverseRadius_left hu2 hN ha w2 theta2 hr.le
  have hspeed : inverseSpeed params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseSpeed params u2 theta2 (rayPotential params u1 theta1 r) := by
    change -deriv (rayPotential params u1 theta1) (inverseRadius params u1 theta1 (rayPotential params u1 theta1 r)) =
      -deriv (rayPotential params u2 theta2) (inverseRadius params u2 theta2 (rayPotential params u1 theta1 r))
    rw [hleft1, hleft2, hd]
  have hstate : inverseState params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseState params u2 theta2 (rayPotential params u1 theta1 r) := by
    apply Prod.ext
    · change inverseRadius params u1 theta1 (rayPotential params u1 theta1 r) =
        inverseRadius params u2 theta2 (rayPotential params u1 theta1 r)
      rw [hleft1, hleft2]
    · change deriv (inverseRadius params u1 theta1) (rayPotential params u1 theta1 r) =
        deriv (inverseRadius params u2 theta2) (rayPotential params u1 theta1 r)
      rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
        (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv, hspeed]
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2 hstate

end TfcTf000.NewtonTailUniqueness
end S02
