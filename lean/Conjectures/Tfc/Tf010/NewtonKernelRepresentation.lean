import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf010.NewtonKernelCoefficient
import Conjectures.Tfc.Tf010.NewtonKernelDensity
import Conjectures.Tfc.Tf010.NewtonKernelSpaces
import Conjectures.Tfc.Tf010.NewtonTail
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Signed physical Jacobi flux from the regular origin

F041 / D1. The flux is obtained by differentiating the actual physical
Jacobi equation and integrating from the regular origin. No signed mass,
representation, derivative limit or asymptotic coefficient is an input.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelFlux

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelCoefficient

def physicalFlux (N : ℕ) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  -r ^ (N - 1) * deriv z r

/-- Direct signed flux differentiation of the physical Jacobi equation. -/
theorem jacobi_flux_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (physicalFlux N z) (r ^ (N - 1) * (a r * z r)) r := by
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hp : r ^ (N - 1) = r ^ (N - 1 - 1) * r := by
    have hnat : (N - 1 - 1) + 1 = N - 1 := by omega
    exact (congrArg (fun n : ℕ => r ^ n) hnat).symm.trans (pow_succ r (N - 1 - 1))
  have hEq : r * deriv (deriv z) r + ((N : ℝ) - 1) * deriv z r +
      r * (a r * z r) = 0 := by
    calc
      _ = r * (deriv (deriv z) r + ((N : ℝ) - 1) * deriv z r / r + a r * z r) := by
        field_simp [hr.ne'] <;> ring
      _ = 0 := by rw [hODE r hr, mul_zero]
  have h := (((hasDerivAt_id r).pow (N - 1)).neg.mul
    (hz.differentiable_deriv_two r).hasDerivAt)
  change HasDerivAt (physicalFlux N z) _ r at h
  apply h.congr_deriv
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, mul_one, hn]
  rw [hp]
  linear_combination -(r ^ (N - 1 - 1)) * hEq

/-- The exact regular-origin integral of the signed Jacobi density. -/
theorem jacobi_flux_eq_mass {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    (ha : ContinuousOn a (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    physicalFlux N z r = radialMass N (fun s => a s * z s) r := by
  have hpow : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
  have hcont : Continuous (physicalFlux N z) :=
    hpow.neg.mul (hz.continuous_deriv (by norm_num))
  have hsource : ContinuousOn (fun s : ℝ => s ^ (N - 1) * (a s * z s))
      (Icc (0 : ℝ) r) :=
    (hpow.continuousOn.mul (ha.mul hz.continuous.continuousOn)).mono
      (fun _ hs => mem_Ici.mpr hs.1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont.continuousOn
    (fun s hs => jacobi_flux_hasDerivAt hN hz hODE hs.1)
    (hsource.intervalIntegrable_of_Icc hr)
  have hzero : physicalFlux N z 0 = 0 := by
    simp only [physicalFlux, zero_pow (by omega : N - 1 ≠ 0), neg_zero, zero_mul]
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [radialMass, ← hn]
  simp_rw [Real.rpow_natCast]
  simpa only [hzero, sub_zero] using hFTC.symm

/-- The literal Newton slope is derived from the actual equation and regular
origin, before any integrability or representation assertion. -/
theorem jacobi_deriv_eq_radialSlope {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    (ha : ContinuousOn a (Ici (0 : ℝ))) {r : ℝ} (hr : 0 < r) :
    deriv z r = radialSlope N (fun s => a s * z s) r := by
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [radialSlope_eq_quotient hr, ← jacobi_flux_eq_mass hN hz hODE ha hr.le,
    physicalFlux, ← hn, Real.rpow_natCast]
  field_simp [(pow_pos hr (N - 1)).ne'] <;> ring

/-- D1's exact physical flux for an original ground and a member of the
actual weighted variation class. No flux or moment premise is inserted. -/
theorem ground_jacobi_flux_eq_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (hp2 : params.p < 2) (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 ≤ r) :
    -r ^ (params.N - 1) * deriv z r =
      radialMass params.N (fun s => radialJacobiCoefficient params u theta s * z s) r :=
  jacobi_flux_eq_mass hN hz.regular hODE
    (radialJacobiCoefficient_continuous hu hp2 theta).continuousOn hr

end TfcTf000.NewtonKernelFlux
end
end


section

/-!
# Derived signed Newton representation and variation mass coefficient

F041 / D1. The physical Jacobi equation and its regular-origin flux first
identify the scalar Newton derivative. The weighted zero limit removes the
only remaining constant. Absolute moments, spatial integrability and local
bounds are paid by the original source coefficient and actual variation
weight. The exact Gamma convolution, including the origin, and signed tail
coefficient are conclusions, never assumptions.
-/

noncomputable section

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
end
end
