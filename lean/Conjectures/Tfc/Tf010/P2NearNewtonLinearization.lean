import Conjectures.Tfc.Tf000.ReflectionCenter
import Conjectures.Tfc.Tf010.NearNewtonSpace
import Conjectures.Tfc.Tf010.NewtonCompact
import Conjectures.Tfc.Tf010.NewtonInterior
import Conjectures.Tfc.Tf010.NewtonKernelIntegralRegularity
import Conjectures.Tfc.Tf010.NewtonKernelRepresentation
import Conjectures.Tfc.Tf010.NewtonKernelSpaces
import Conjectures.Tfc.Tf010.NewtonMonotonicity
import Conjectures.Tfc.Tf010.NewtonReaction
import Conjectures.Tfc.Tf010.P2NearNewtonNonlinearMap
import Conjectures.Tfc.Tf010.P2NearNewtonScalar
import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual compact p2 signed Newton representation and Robin matching

F046 / TF009, kernel-map Section2. Actual compact signed threshold sources
pay all scalar/spatial integrability and local bounds. The generic signed
flux and even-C2-from-flux exports are reused at their literal hypotheses.
The original differential class requires C2 and decay0, not extra weighted
second derivatives. Its Robin condition and the weak integral class C2/ODE
are conclusions. The nonzero scaling-field residual/kernel exclusion is
separate and is not assumed in this module.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2NearNewtonJacobiRepresentation

open TfcTf000.P2NearNewtonScalar TfcTf000.P2Fractional TfcTf000.RadialBoundary
open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadial TfcTf000.NewtonConvolution
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelFlux
open TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelIntegralRegularity
open TfcTf000.SmallSetInteraction

/-- The actual compact-threshold Jacobi coefficient, not the low-p inverse. -/
def radialCoefficient (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  thresholdDerivative params.q (potential params u (r • theta.1))

/-- The physical scalar signed density. -/
def radialSource (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialCoefficient params u theta r * z r

private theorem compact_radial_density_data {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hc : Continuous rho) {R : ℝ} (hR : 0 < R) (hz : ∀ r ≥ R, rho r = 0) :
    Integrable (fun y : Space N => rho ‖y‖) (lebesgue N) ∧
    IntegrableOn (fun s : ℝ => s ^ ((N : ℝ)-1) * rho s) (Ioi 0) ∧
    IntegrableOn (fun s : ℝ => s * rho s) (Ioi 0) ∧
    (∀ x : Space N, ∃ delta > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x delta → ‖rho ‖y‖‖ ≤ K) := by
  have hf : Continuous (fun y : Space N => rho ‖y‖) := hc.comp continuous_norm
  have hs : HasCompactSupport (fun y : Space N => rho ‖y‖) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R)
    intro y hy
    have hr : R < ‖y‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    exact hz ‖y‖ hr.le
  have hi : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N) := by
    change Integrable (fun y : Space N => rho ‖y‖) volume
    exact hf.integrable_of_hasCompactSupport hs
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuous hf
  have hK0 : 0 ≤ K := (norm_nonneg (rho ‖(0 : Space N)‖)).trans (hK 0)
  have hl : ∀ x : Space N, ∃ delta > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x delta → ‖rho ‖y‖‖ ≤ K := by
    intro x
    exact ⟨1, by norm_num, K, hK0, Eventually.of_forall (fun y _ => hK y)⟩
  exact ⟨hi, radialDensity_mass_integrable hN hi,
    firstMoment_integrable hN hi (hl 0), hl⟩

private theorem compact_integral_flux {N : ℕ} (hN : 3 ≤ N) (theta : UnitSphere N)
    {rho Z : ℝ → ℝ} (hc : Continuous rho) {R : ℝ} (hR : 0 < R)
    (hz : ∀ r ≥ R, rho r = 0)
    (hIntegral : ∀ x : Space N, Z ‖x‖ = densityPotential N 2 (fun y => rho ‖y‖) x) :
    ∀ r > 0, HasDerivAt (evenProfile Z) (radialSlope N rho r) r := by
  obtain ⟨hi, hm, ht, hl⟩ := compact_radial_density_data hN hc hR hz
  have he : ∀ r > 0, Z r = radialPotential N rho r := by
    intro r hr
    have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hr]; exact hr)
    have hconv := densityPotential_eq_radialPotential hN hi hx (hl (r • theta.1))
    rw [norm_positive_smul_sphere theta hr] at hconv
    simpa only [norm_positive_smul_sphere theta hr] using
      (hIntegral (r • theta.1)).trans hconv
  intro r hr
  apply (radialPotential_hasDerivAt_of_mass hN hm hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  rw [evenProfile_of_nonneg Z (mem_Ioi.mp hs).le, he s (mem_Ioi.mp hs)]

theorem radialCoefficient_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hqUpper : params.q < 4)
    (theta : UnitSphere params.N) : Continuous (radialCoefficient params u theta) := by
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  exact (thresholdDerivative_continuous hu.isAdmissible.q_gt_two hqUpper).comp
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray)

theorem radialCoefficient_zero_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {r : ℝ} (hr : w.supportRadius ≤ r) : radialCoefficient params u theta r = 0 := by
  have hR := (TfcTf000.OriginalPositiveInverse.ground_support_p_eq_two w hu hp2).1
  have hr0 : 0 < r := hR.trans_le hr
  apply thresholdDerivative_of_le_one hu.isAdmissible.q_gt_two hqUpper
  apply ground_potential_le_one_exterior w hu hp2
  rwa [norm_positive_smul_sphere theta hr0]

private theorem source_data {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hN : 3 ≤ params.N)
    (hp2 : params.p = 2) (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {z : ℝ → ℝ} (hz : Continuous z) :
    Integrable (fun y : Space params.N => radialSource params u theta z ‖y‖) (lebesgue params.N) ∧
    IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ)-1) * radialSource params u theta z s) (Ioi 0) ∧
    IntegrableOn (fun s : ℝ => s * radialSource params u theta z s) (Ioi 0) ∧
    (∀ x : Space params.N, ∃ delta > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x delta →
        ‖radialSource params u theta z ‖y‖‖ ≤ K) := by
  apply compact_radial_density_data hN ((radialCoefficient_continuous hu hqUpper theta).mul hz)
    (TfcTf000.OriginalPositiveInverse.ground_support_p_eq_two w hu hp2).1
  intro r hr
  change radialCoefficient params u theta r * z r = 0
  rw [radialCoefficient_zero_exterior w hu hp2 hqUpper theta hr, zero_mul]

/-- The literal source class has only true C2 and decay0. Compactness of the
coefficient pays all moments; no stronger derivative weight is inserted. -/
theorem ground_jacobi_eq_radialPotential {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (params.N : ℝ) (radialCoefficient params u theta) z)
    (hzero : Tendsto z atTop (𝓝 0)) :
    ∀ r > 0, z r = radialPotential params.N (radialSource params u theta z) r := by
  obtain ⟨hi, hm, ht, hl⟩ := source_data w hu hN hp2 hqUpper theta hz.continuous
  have hc : Continuous (radialSource params u theta z) :=
    (radialCoefficient_continuous hu hqUpper theta).mul hz.continuous
  have hd : ∀ r > 0, HasDerivAt
      (fun s => z s - radialPotential params.N (radialSource params u theta z) s) 0 r := by
    intro r hr
    have h := ((hz.differentiable (by norm_num) r).hasDerivAt).sub
      (radialPotential_hasDerivAt_of_mass hN hm hr)
    change HasDerivAt (fun s => z s - radialPotential params.N (radialSource params u theta z) s)
      (deriv z r - radialSlope params.N (radialSource params u theta z) r) r at h
    have hdz := jacobi_deriv_eq_radialSlope hN hz hODE
      (radialCoefficient_continuous hu hqUpper theta).continuousOn hr
    have hsourceEq : (fun s : ℝ => radialCoefficient params u theta s * z s) =
        radialSource params u theta z := by
      funext s
      rfl
    rw [hsourceEq] at hdz
    rw [hdz, sub_self] at h
    exact h
  obtain ⟨c, hconst⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv)
  have hlim : Tendsto
      (fun r => z r - radialPotential params.N (radialSource params u theta z) r) atTop (𝓝 0) := by
    simpa only [sub_zero] using hzero.sub (signed_radialPotential_tendsto_zero hN hm ht)
  have hclim : Tendsto
      (fun r => z r - radialPotential params.N (radialSource params u theta z) r) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hconst r hr).symm
  have hc0 : c = 0 := tendsto_nhds_unique hclim hlim
  intro r hr
  have he := hconst r hr
  rw [hc0] at he
  exact sub_eq_zero.mp he

private theorem robin_of_radialPotential {N : ℕ} (hN : 3 ≤ N) {rho z : ℝ → ℝ}
    {R : ℝ} (hR : 0 < R) (hzero : ∀ r ≥ R, rho r = 0)
    (hvalue : z R = radialPotential N rho R)
    (hslope : deriv z R = radialSlope N rho R) :
    deriv z R + ((N : ℝ)-2)/R * z R = 0 := by
  have hm : (N : ℝ)-2 ≠ 0 := by
    have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have ht : radialTail rho R = 0 := by
    unfold radialTail
    calc
      (∫ s in Ioi R, s*rho s) = ∫ s in Ioi R, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        change s * rho s = 0
        rw [hzero s (mem_Ioi.mp hs).le, mul_zero]
      _ = 0 := integral_zero _ _
  have hp : R ^ (2-(N : ℝ)) / R = R ^ (1-(N : ℝ)) := by
    simpa only [Real.rpow_one, show (2-(N : ℝ))-1 = 1-(N : ℝ) by ring] using
      (Real.rpow_sub hR (2-(N : ℝ)) 1).symm
  rw [hslope, hvalue, radialSlope, radialPotential, ht, add_zero]
  calc
    _ = radialMass N rho R * (-R ^ (1-(N : ℝ)) + R ^ (2-(N : ℝ))/R) := by
      field_simp [hm, hR.ne'] <;> ring
    _ = 0 := by rw [hp, neg_add_cancel, mul_zero]

/-- Actual exterior decay/representation imposes Robin at the paid radius. -/
theorem ground_jacobi_robin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (params.N : ℝ) (radialCoefficient params u theta) z)
    (hzero : Tendsto z atTop (𝓝 0)) :
    deriv z w.supportRadius + ((params.N : ℝ)-2)/w.supportRadius * z w.supportRadius = 0 := by
  have hR := (TfcTf000.OriginalPositiveInverse.ground_support_p_eq_two w hu hp2).1
  apply robin_of_radialPotential (rho := radialSource params u theta z) hN hR
  · intro r hr
    change radialCoefficient params u theta r * z r = 0
    rw [radialCoefficient_zero_exterior w hu hp2 hqUpper theta hr, zero_mul]
  · exact ground_jacobi_eq_radialPotential w hu hN ha hp2 hqUpper theta hz hODE hzero _ hR
  · exact jacobi_deriv_eq_radialSlope hN hz hODE
      (radialCoefficient_continuous hu hqUpper theta).continuousOn hR

/-- The actual integral-space vector gains C2, center slope0, Jacobi equation
and Robin matching. No derivative/tail/H1 premise is hidden in the weak class. -/
theorem ground_integral_jacobi_regular {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {sigma : ℝ} {Z : ℝ → ℝ} (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 < sigma)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ = densityPotential params.N 2
      (signedDensity params.q (potential params u) (fun y => Z ‖y‖)) x) :
    ContDiff ℝ 2 (evenProfile Z) ∧ deriv (evenProfile Z) 0 = 0 ∧
    JacobiEquation (params.N : ℝ) (radialCoefficient params u theta) (evenProfile Z) ∧
    (deriv (evenProfile Z) w.supportRadius +
      ((params.N : ℝ)-2)/w.supportRadius * Z w.supportRadius = 0) := by
  let z : ℝ → ℝ := evenProfile Z
  have hzc : Continuous z :=
    hZ.continuous.comp_continuous continuous_abs (fun r => mem_Ici.mpr (abs_nonneg r))
  have hsource := source_data w hu hN hp2 hqUpper theta hzc
  have hR := (TfcTf000.OriginalPositiveInverse.ground_support_p_eq_two w hu hp2).1
  have hrad : signedDensity params.q (potential params u) (fun y => Z ‖y‖) =
      fun y => radialSource params u theta z ‖y‖ := by
    funext y
    have hp := TfcTf000.NewtonKernelDensity.ground_potential_eq_ray_norm hu hN ha w theta y
    simp only [signedDensity, radialSource, radialCoefficient,
      TfcTf000.NewtonInverseRadius.rayPotential] at hp ⊢
    rw [hp]
    rw [show z ‖y‖ = Z ‖y‖ from evenProfile_of_nonneg Z (norm_nonneg y)]
  have hInt : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (fun y => radialSource params u theta z ‖y‖) x := by
    intro x
    rw [← hrad]
    exact hIntegral x
  have hd : ∀ r > 0, HasDerivAt z (radialSlope params.N (radialSource params u theta z) r) r :=
    compact_integral_flux hN theta
      ((radialCoefficient_continuous hu hqUpper theta).mul hzc) hR
      (fun r hr => by
        change radialCoefficient params u theta r * z r = 0
        rw [radialCoefficient_zero_exterior w hu hp2 hqUpper theta hr, zero_mul]) hInt
  have hreg := evenProfile_contDiff_two_of_newton_flux (by omega : 1 ≤ params.N)
    hZ.continuous ((radialCoefficient_continuous hu hqUpper theta).mul hzc) hsource.2.1 hd
  have hODE : JacobiEquation (params.N : ℝ) (radialCoefficient params u theta) z := by
    intro r hr
    have hsecond : HasDerivAt (deriv z)
        (-((params.N : ℝ)-1)/r * radialSlope params.N (radialSource params u theta z) r -
          radialSource params u theta z r) r := by
      apply (TfcTf000.NewtonInterior.radialSlope_hasDerivAt_of_mass hsource.2.1 hr
        (((radialCoefficient_continuous hu hqUpper theta).mul hzc).continuousAt)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact (hd s (mem_Ioi.mp hs)).deriv
    rw [hsecond.deriv, (hd r hr).deriv]
    simp only [radialSource]
    ring
  have hlim : Tendsto z atTop (𝓝 0) := by
    apply (weighted_bound_tendsto_zero hsigma hZ.bounded).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (evenProfile_of_nonneg Z hr).symm
  refine ⟨hreg.1, hreg.2.1.deriv, hODE, ?_⟩
  have hb := ground_jacobi_robin w hu hN ha hp2 hqUpper theta hreg.1 hODE hlim
  simpa only [evenProfile_of_nonneg Z hR.le] using hb

/-- The actual Newton p2 ground potential is globally C2 on each unit ray.
The canonical continuous compact threshold density pays the center input. -/
theorem ground_potential_radial_regularity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N) :
    ContDiff ℝ 2 (fun r : ℝ => potential params u (r • theta.1)) ∧
    (∀ r > 0, HasDerivAt (deriv (fun s : ℝ => potential params u (s • theta.1)))
      (-((params.N : ℝ)-1)/r * deriv (fun s : ℝ => potential params u (s • theta.1)) r -
        threshold params.q (potential params u (r • theta.1))) r) := by
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let rho : ℝ → ℝ := fun r => threshold params.q (V r)
  have hV : Continuous V :=
    (hu.isSolution.potential_continuous hu.isAdmissible).comp (by fun_prop)
  have hrho : Continuous rho := (threshold_contDiff_one hu.isAdmissible.q_gt_two hqUpper).continuous.comp hV
  have hR := (TfcTf000.OriginalPositiveInverse.ground_support_p_eq_two w hu hp2).1
  have hzero : ∀ r ≥ w.supportRadius, rho r = 0 := by
    intro r hr
    apply threshold_of_le_one hu.isAdmissible.q_gt_two
    apply ground_potential_le_one_exterior w hu hp2
    rwa [norm_positive_smul_sphere theta (hR.trans_le hr)]
  have hrad : ∀ x : Space params.N, potential params u x = V ‖x‖ := by
    intro x
    simpa only [TfcTf000.NewtonInverseRadius.rayPotential] using
      TfcTf000.NewtonKernelDensity.ground_potential_eq_ray_norm hu hN ha w theta x
  have hInt : ∀ x : Space params.N, V ‖x‖ = densityPotential params.N 2 (fun y => rho ‖y‖) x := by
    intro x
    calc
      V ‖x‖ = potential params u x := (hrad x).symm
      _ = densityPotential params.N 2 (fun y => threshold params.q (potential params u y)) x := by
        change densityPotential params.N params.alpha (absPow params.p u) x =
          densityPotential params.N 2 (fun y => threshold params.q (potential params u y)) x
        unfold densityPotential
        rw [ha]
        apply integral_congr_ae
        filter_upwards [ground_density_ae_threshold w hu hp2] with y hy
        rw [hy]
      _ = densityPotential params.N 2 (fun y => rho ‖y‖) x := by
        congr 1
        funext y
        change threshold params.q (potential params u y) = threshold params.q (V ‖y‖)
        rw [hrad y]
  have hd := compact_integral_flux hN theta hrho hR hzero hInt
  have hm := (compact_radial_density_data hN hrho hR hzero).2.1
  have hreg := (evenProfile_contDiff_two_of_newton_flux (by omega : 1 ≤ params.N)
    hV.continuousOn hrho hm hd).1
  have heven : evenProfile V = V := by
    funext r
    change potential params u (|r| • theta.1) = potential params u (r • theta.1)
    apply ground_potential_same_norm w hu
    simp only [norm_smul, Real.norm_eq_abs, abs_abs]
  rw [heven] at hreg
  have hdV : ∀ r > 0, HasDerivAt V (radialSlope params.N rho r) r := by
    intro r hr
    simpa only [heven] using hd r hr
  refine ⟨hreg, ?_⟩
  intro r hr
  have hsecond : HasDerivAt (deriv V)
      (-((params.N : ℝ)-1)/r * radialSlope params.N rho r - rho r) r := by
    apply (TfcTf000.NewtonInterior.radialSlope_hasDerivAt_of_mass hm hr hrho.continuousAt).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (hdV s (mem_Ioi.mp hs)).deriv
  change HasDerivAt (deriv V)
    (-((params.N : ℝ)-1)/r * deriv V r - threshold params.q (V r)) r
  rw [(hdV r hr).deriv]
  exact hsecond

/-- The original ray C2 conclusion, without any supplied density regularity. -/
theorem ground_potential_contDiff_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N) :
    ContDiff ℝ 2 (fun r : ℝ => potential params u (r • theta.1)) :=
  (ground_potential_radial_regularity w hu hN ha hp2 hqUpper theta).1

end TfcTf000.P2NearNewtonJacobiRepresentation
end
end


section

/-!
# The actual fixed-threshold Newton scaling field

F046 / TF009, kernel-map Section2(2.3)-(2.4). The field is differentiated
from ONE original p2 Newton potential, with the threshold shift retained.
Its literal Jacobi equation and nonzero Robin residual are conclusions.
No differentiable family or physical dilation symmetry is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2NearNewtonScaling

open TfcTf000.P2NearNewtonScalar TfcTf000.P2NearNewtonJacobiRepresentation
open TfcTf000.P2Fractional TfcTf000.RadialBoundary TfcTf000.NewtonRepresentation

/-- Literal scaling field for the shifted interior potential. -/
def scalingJacobi (q : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 / (plasmaExponent q-1) * (V r-1) + r * deriv V r

/-- The actual first derivative, with no center expansion premise. -/
def scalingSlope (q : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 / (plasmaExponent q-1)+1) * deriv V r + r * deriv (deriv V) r

/-- Positive-part homogeneity remains true at EVERY real trial level. -/
theorem threshold_homogeneity {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) (t : ℝ) :
    thresholdDerivative q t * (t-1) = plasmaExponent q * threshold q t := by
  by_cases ht : t ≤ 1
  · rw [thresholdDerivative_of_le_one hq hqUpper ht, threshold_of_le_one hq ht]
    simp only [zero_mul, mul_zero]
  · have hb : 0 < t-1 := sub_pos.mpr (lt_of_not_ge ht)
    have hp : (t-1) ^ (plasmaExponent q-1) * (t-1) = (t-1) ^ plasmaExponent q := by
      calc
        _ = (t-1) ^ ((plasmaExponent q-1)+1) := by
          rw [Real.rpow_add hb, Real.rpow_one]
        _ = _ := by congr 1; ring
    simp only [thresholdDerivative, threshold, plasmaNonlinearity, max_eq_left hb.le]
    rw [mul_assoc, hp]

/-- The field's derivative is paid by actual global C2 of V. -/
theorem scalingJacobi_hasDerivAt {q : ℝ} {V : ℝ → ℝ}
    (hV : ContDiff ℝ 2 V) (r : ℝ) :
    HasDerivAt (scalingJacobi q V) (scalingSlope q V r) r := by
  have hVd := (hV.differentiable (by norm_num) r).hasDerivAt
  have hVdd := (hV.differentiable_deriv_two r).hasDerivAt
  have hd := ((hVd.sub_const 1).const_mul (2 / (plasmaExponent q-1))).add
    ((hasDerivAt_id r).mul hVdd)
  change HasDerivAt (scalingJacobi q V) _ r at hd
  apply hd.congr_deriv
  dsimp only [scalingSlope]
  simp only [id_eq]
  ring

private theorem scaling_algebra {n k c r t D E F A : ℝ} (hr : r ≠ 0)
    (hE : E = -(n-1)/r*D-F) (hHom : A*(t-1) = k*F) (hC : c*(k-1) = 2) :
    (c+2)*E+r*((n-1)/r^2*D-(n-1)/r*E-A*D) =
      -(n-1)/r*((c+1)*D+r*E)-A*(c*(t-1)+r*D) := by
  have he : E+(n-1)/r*D+F = 0 := by rw [hE]; ring
  calc
    _ = -(n-1)/r*((c+1)*D+r*E)-A*(c*(t-1)+r*D) +
        (c+2)*(E+(n-1)/r*D+F) + c*(A*(t-1)-k*F) + (c*(k-1)-2)*F := by
          field_simp [hr] <;> ring
    _ = _ := by simp only [he, hHom, hC, sub_self, mul_zero, zero_mul, add_zero]

/-- Differentiating the actual background equation is only needed on r>0;
no third derivative or expansion at the center is imposed. -/
private theorem background_third {n q : ℝ} {V : ℝ → ℝ}
    (hq : 2 < q) (hqUpper : q < 4) (hV : ContDiff ℝ 2 V)
    (hODE : ∀ r > 0, HasDerivAt (deriv V)
      (-(n-1)/r*deriv V r-threshold q (V r)) r)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv V))
      ((n-1)/r^2*deriv V r-(n-1)/r*deriv (deriv V) r-
        thresholdDerivative q (V r)*deriv V r) r := by
  have hquot : HasDerivAt (fun s : ℝ => -(n-1)/s) ((n-1)/r^2) r := by
    have h := (hasDerivAt_const r (-(n-1))).div (hasDerivAt_id r) hr.ne'
    change HasDerivAt (fun s : ℝ => -(n-1)/s) _ r at h
    apply h.congr_deriv
    simp only [id_eq]
    ring
  have hF := (threshold_hasDerivAt hq hqUpper (V r)).comp r
    (hV.differentiable (by norm_num) r).hasDerivAt
  have h := (hquot.mul (hV.differentiable_deriv_two r).hasDerivAt).sub hF
  have hd : HasDerivAt (fun s => -(n-1)/s*deriv V s-threshold q (V s))
      ((n-1)/r^2*deriv V r-(n-1)/r*deriv (deriv V) r-
        thresholdDerivative q (V r)*deriv V r) r := by
    change HasDerivAt (fun s : ℝ => -(n-1)/s*deriv V s-threshold q (V s)) _ r at h
    apply h.congr_deriv
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (hODE s (mem_Ioi.mp hs)).deriv

/-- The scaling field solves the true threshold Jacobi equation, including
positive radii outside the support, where both F and Fprime are zero. -/
theorem ground_scalingSlope_hasDerivAt {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (scalingSlope params.q (fun s : ℝ => potential params u (s • theta.1)))
      (-((params.N : ℝ)-1)/r *
        scalingSlope params.q (fun s : ℝ => potential params u (s • theta.1)) r -
        radialCoefficient params u theta r *
          scalingJacobi params.q (fun s : ℝ => potential params u (s • theta.1)) r) r := by
  let V : ℝ → ℝ := fun s => potential params u (s • theta.1)
  have hreg := ground_potential_radial_regularity w hu hN ha hp2 hqUpper theta
  have hV : ContDiff ℝ 2 V := hreg.1
  have hODE : ∀ s > 0, HasDerivAt (deriv V)
      (-((params.N : ℝ)-1)/s*deriv V s-threshold params.q (V s)) s := hreg.2
  have hk : 1 < plasmaExponent params.q := by
    unfold plasmaExponent
    apply (lt_div_iff₀ (sub_pos.mpr hu.isAdmissible.q_gt_two)).2
    linarith
  have hC : (2 / (plasmaExponent params.q-1))*(plasmaExponent params.q-1) = 2 :=
    div_mul_cancel₀ 2 (sub_pos.mpr hk).ne'
  have hthird := background_third hu.isAdmissible.q_gt_two hqUpper hV hODE hr
  have hVd := (hV.differentiable_deriv_two r).hasDerivAt
  have h := (hVd.const_mul (2 / (plasmaExponent params.q-1)+1)).add
    ((hasDerivAt_id r).mul hthird)
  change HasDerivAt (scalingSlope params.q V) _ r at h
  apply h.congr_deriv
  change _ = -((params.N : ℝ)-1)/r * scalingSlope params.q V r -
    thresholdDerivative params.q (V r)*scalingJacobi params.q V r
  dsimp only [scalingSlope, scalingJacobi]
  calc
    _ = (2 / (plasmaExponent params.q-1)+2)*deriv (deriv V) r +
        r*((((params.N : ℝ)-1)/r^2)*deriv V r -
          ((params.N : ℝ)-1)/r*deriv (deriv V) r -
          thresholdDerivative params.q (V r)*deriv V r) := by
          simp only [id_eq]
          ring
    _ = _ := scaling_algebra hr.ne' (hODE r hr).deriv
      (threshold_homogeneity hu.isAdmissible.q_gt_two hqUpper (V r)) hC

/-- Literal fixed-threshold residual (2.4), retaining its nonzero scalar. -/
theorem ground_scaling_robin_residual {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N) :
    scalingSlope params.q (fun s : ℝ => potential params u (s • theta.1)) w.supportRadius +
      ((params.N : ℝ)-2)/w.supportRadius *
        scalingJacobi params.q (fun s : ℝ => potential params u (s • theta.1)) w.supportRadius =
      -2*((params.N : ℝ)-2)/((plasmaExponent params.q-1)*w.supportRadius) := by
  let V : ℝ → ℝ := fun s => potential params u (s • theta.1)
  have hp2le : 2 ≤ params.p := hp2.ge
  have hb := TfcTf000.NewtonCompact.ground_compact_boundary hu w hp2le theta
  have hR : 0 < w.supportRadius := hb.1
  have hv : V w.supportRadius = 1 := by
    simpa only [V, TfcTf000.NewtonCompact.compactLevel, if_pos hp2] using hb.2
  have hd : deriv V w.supportRadius = -((params.N : ℝ)-2)/w.supportRadius := by
    simpa only [V, TfcTf000.NewtonCompact.compactLevel, if_pos hp2, mul_one] using
      TfcTf000.NewtonCompact.ground_compact_boundary_flux hu hN ha w hp2le theta
  have hf : threshold params.q (V w.supportRadius) = 0 := by
    rw [hv]
    exact threshold_of_le_one hu.isAdmissible.q_gt_two le_rfl
  have hdd : deriv (deriv V) w.supportRadius =
      -((params.N : ℝ)-1)/w.supportRadius*deriv V w.supportRadius := by
    have h : HasDerivAt (deriv V)
        (-((params.N : ℝ)-1)/w.supportRadius*deriv V w.supportRadius-
          threshold params.q (V w.supportRadius)) w.supportRadius :=
      (ground_potential_radial_regularity w hu hN ha hp2 hqUpper theta).2 _ hR
    simpa only [hf, sub_zero] using h.deriv
  have hk : 1 < plasmaExponent params.q := by
    unfold plasmaExponent
    apply (lt_div_iff₀ (sub_pos.mpr hu.isAdmissible.q_gt_two)).2
    linarith
  change scalingSlope params.q V w.supportRadius +
    ((params.N : ℝ)-2)/w.supportRadius*scalingJacobi params.q V w.supportRadius = _
  dsimp only [scalingSlope, scalingJacobi]
  rw [hdd, hv, hd]
  field_simp [hR.ne', (sub_pos.mpr hk).ne'] <;> ring

end TfcTf000.P2NearNewtonScaling
end
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual integrated radial Jacobi obstructions

F041 / D6. Both signed moments, both differentiated expressions and both
endpoint conditions are paid by original-ground and weighted Jacobi inputs.
The two zero integral constraints are conclusions, never tangent-family or
Nehari/Pohozaev constraint premises. Positivity of a nonzero normalized
Jacobi solution is a separate unpaid D5 obligation.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelObstruction

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonDifferentiation TfcTf000.NewtonOriginal
open TfcTf000.NewtonTail TfcTf000.NewtonMonotonicity TfcTf000.NewtonSubcriticalTailInputs
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelRepresentation

/-- Literal source Wronskian, retaining its physical orientation. -/
def jacobiWronskian (n : ℝ) (V D z E : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (n - 1) * (D r * z r - V r * E r)

/-- Literal source bilinear Pohozaev expression. -/
def jacobiBilinearPohozaev (n : ℝ) (V D F z E : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ n * (D r * E r + F r * z r) +
    (n - 2) / 2 * r ^ (n - 1) * (z r * D r + V r * E r)

/-- The Wronskian identity follows directly from the two actual ODEs. -/
theorem jacobiWronskian_hasDerivAt {n r f a : ℝ} {V D z E : ℝ → ℝ}
    (hr : 0 < r) (hV : HasDerivAt V (D r) r)
    (hD : HasDerivAt D (-(n - 1) / r * D r - f) r)
    (hz : HasDerivAt z (E r) r)
    (hE : HasDerivAt E (-(n - 1) / r * E r - a * z r) r) :
    HasDerivAt (jacobiWronskian n V D z E)
      (r ^ (n - 1) * (V r * a - f) * z r) r := by
  have hp := Real.hasDerivAt_rpow_const (x := r) (p := n - 1) (Or.inl hr.ne')
  have hd := hp.mul ((hD.mul hz).sub (hV.mul hE))
  change HasDerivAt (jacobiWronskian n V D z E) _ r at hd
  apply hd.congr_deriv
  dsimp only [jacobiWronskian, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  have hpow : r ^ ((n - 1) - 1) = r ^ (n - 1) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  rw [hpow]
  field_simp [hr.ne'] <;> ring

/-- The independent bilinear Pohozaev identity uses F'(V)V' from the genuine
fixed source derivative. It does not assume a vanishing integrated moment. -/
theorem jacobiBilinearPohozaev_hasDerivAt {n r a : ℝ} {V D F z E : ℝ → ℝ}
    (hr : 0 < r) (hV : HasDerivAt V (D r) r)
    (hD : HasDerivAt D (-(n - 1) / r * D r - F r) r)
    (hF : HasDerivAt F (a * D r) r)
    (hz : HasDerivAt z (E r) r)
    (hE : HasDerivAt E (-(n - 1) / r * E r - a * z r) r) :
    HasDerivAt (jacobiBilinearPohozaev n V D F z E)
      (r ^ (n - 1) * ((n - (n - 2) / 2) * F r -
        (n - 2) / 2 * V r * a) * z r) r := by
  have hp := Real.hasDerivAt_rpow_const (x := r) (p := n) (Or.inl hr.ne')
  have hp1 := Real.hasDerivAt_rpow_const (x := r) (p := n - 1) (Or.inl hr.ne')
  have hd := (hp.mul ((hD.mul hE).add (hF.mul hz))).add
    ((hp1.const_mul ((n - 2) / 2)).mul ((hz.mul hD).add (hV.mul hE)))
  change HasDerivAt (jacobiBilinearPohozaev n V D F z E) _ r at hd
  apply hd.congr_deriv
  dsimp only [jacobiBilinearPohozaev, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  have hpow : r ^ n = r ^ (n - 1) * r := by
    calc
      _ = r ^ ((n - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
  have hpow1 : r ^ ((n - 1) - 1) = r ^ (n - 1) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  rw [hpow, hpow1]
  field_simp [hr.ne'] <;> ring

/-- The first literal moment density in D6. -/
def jacobiXIntegrand (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta r) * z r

/-- The second literal moment density in D6. -/
def jacobiUIntegrand (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ ((params.N : ℝ) - 1) * rayPotential params u theta r *
    radialJacobiCoefficient params u theta r * z r

/-- Both actual moments are absolutely convergent. Original radial mass,
the actual potential's center bound, and the finite variation weight pay this. -/
theorem ground_jacobi_moment_integrability {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z) :
    IntegrableOn (jacobiXIntegrand params u theta z) (Ioi (0 : ℝ)) ∧
      IntegrableOn (jacobiUIntegrand params u theta z) (Ioi (0 : ℝ)) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  obtain ⟨C, hC, hb⟩ := hz.bounded
  have hzbound : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ‖z r‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpw := Real.one_le_rpow (by linarith : 1 ≤ 1 + r) (by linarith : 0 ≤ (params.N : ℝ) - 2)
    rw [Real.norm_eq_abs]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hpw (abs_nonneg (z r))).trans (hb r hr.le).1
  have hFm : IntegrableOn (fun r : ℝ => r ^ ((params.N : ℝ) - 1) *
      sourceReaction params (rayPotential params u theta r)) (Ioi (0 : ℝ)) := by
    apply (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w).congr_fun
      ?_ measurableSet_Ioi
    intro r hr
    exact congrArg (fun y : ℝ => r ^ ((params.N : ℝ) - 1) * y)
      (ground_density_eq_reaction hu w theta hr (Or.inl hp2))
  have hXi := hFm.mul_bdd hz.regular.continuous.aestronglyMeasurable.restrict hzbound
  have hZm := (ground_jacobi_moments_integrable hu hN ha w hp2 theta hz).1
  have hray : Continuous (rayPotential params u theta) := by
    have hc : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
    exact (hu.isSolution.potential_continuous hu.isAdmissible).comp hc
  have hVbound : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ‖rayPotential params u theta r‖ ≤ potential params u 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖potential params u (r • theta.1)‖ ≤ potential params u 0
    rw [Real.norm_of_nonneg (hu.isSolution.potential_pos hu.isAdmissible _).le]
    have hle := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
      (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr hr.le) hr.le
    simpa only [rayPotential, zero_smul] using hle
  have hUi := hZm.bdd_mul hray.aestronglyMeasurable.restrict hVbound
  refine ⟨hXi, hUi.congr (Eventually.of_forall ?_)⟩
  intro r
  dsimp only [signedRadialDensity, jacobiUIntegrand]
  ring

/-- Actual physical Wronskian. -/
def actualJacobiWronskian (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ → ℝ :=
  jacobiWronskian (params.N : ℝ) (rayPotential params u theta)
    (deriv (rayPotential params u theta)) z (deriv z)

/-- Actual physical bilinear Pohozaev expression. -/
def actualJacobiBilinearPohozaev (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ → ℝ :=
  jacobiBilinearPohozaev (params.N : ℝ) (rayPotential params u theta)
    (deriv (rayPotential params u theta)) (sourceReaction params ∘ rayPotential params u theta)
    z (deriv z)

private theorem actual_differential_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rayPotential params u theta) (deriv (rayPotential params u theta) r) r ∧
    HasDerivAt (deriv (rayPotential params u theta))
      (-((params.N : ℝ) - 1) / r * deriv (rayPotential params u theta) r -
        sourceReaction params (rayPotential params u theta r)) r ∧
    HasDerivAt (sourceReaction params ∘ rayPotential params u theta)
      (radialJacobiCoefficient params u theta r * deriv (rayPotential params u theta) r) r ∧
    HasDerivAt z (deriv z r) r ∧
    HasDerivAt (deriv z) (-((params.N : ℝ) - 1) / r * deriv z r -
      radialJacobiCoefficient params u theta r * z r) r := by
  have hV := (ground_potential_hasDerivAt hu hN ha w theta hr).differentiableAt.hasDerivAt
  have hD := ground_hasDerivAt_deriv_reaction hu hN ha w theta hr (Or.inl hp2)
  have hsl := ground_potential_above_sourceLevel hu hN ha w theta hr (Or.inl hp2)
  have hF := ((sourceReaction_hasDerivAt hu.isAdmissible hsl).differentiableAt.hasDerivAt).comp r hV
  have hZ := (hz.regular.differentiable (by norm_num) r).hasDerivAt
  have hE := (hz.regular.differentiable_deriv_two r).hasDerivAt
  have hj := hODE r hr
  have he : deriv (deriv z) r = -((params.N : ℝ) - 1) / r * deriv z r -
      radialJacobiCoefficient params u theta r * z r := by
    dsimp only [JacobiEquation] at hODE
    change deriv (deriv z) r + ((params.N : ℝ) - 1) * deriv z r / r +
      radialJacobiCoefficient params u theta r * z r = 0 at hj
    linear_combination hj
  exact ⟨hV, hD, hF, hZ, by rwa [he] at hE⟩

/-- Literal source W'=r^(N-1)(VF'-F)Z on every positive physical radius. -/
theorem ground_actualJacobiWronskian_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (actualJacobiWronskian params u theta z)
      (jacobiUIntegrand params u theta z r - jacobiXIntegrand params u theta z r) r := by
  obtain ⟨hV, hD, hF, hZ, hE⟩ := actual_differential_inputs hu hN ha w hp2 theta hz hODE hr
  apply (jacobiWronskian_hasDerivAt hr hV hD hZ hE).congr_deriv
  dsimp only [jacobiUIntegrand, jacobiXIntegrand]
  ring

/-- Literal source Q' on every positive physical radius. -/
theorem ground_actualJacobiBilinearPohozaev_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (actualJacobiBilinearPohozaev params u theta z)
      (((params.N : ℝ) - ((params.N : ℝ) - 2) / 2) * jacobiXIntegrand params u theta z r -
        ((params.N : ℝ) - 2) / 2 * jacobiUIntegrand params u theta z r) r := by
  obtain ⟨hV, hD, hF, hZ, hE⟩ := actual_differential_inputs hu hN ha w hp2 theta hz hODE hr
  apply (jacobiBilinearPohozaev_hasDerivAt hr hV hD hF hZ hE).congr_deriv
  dsimp only [jacobiUIntegrand, jacobiXIntegrand, Function.comp_apply]
  ring

private theorem mixed_terms_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r * z r)
      atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 1) * rayPotential params u theta r * deriv z r)
      atTop (𝓝 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hVz := ((solution_potential_flux_tendsto hu.isSolution hu.isAdmissible hN ha w theta).neg).mul
    (hz.tendsto_zero (by linarith)).1
  have hZV := ((ground_jacobi_flux_tendsto hu hN ha w hp2 theta hz hODE).neg).mul
    (ground_ray_tendsto_zero hu w theta)
  simp only [mul_zero] at hVz hZV
  refine ⟨hVz.congr' (Eventually.of_forall ?_), hZV.congr' (Eventually.of_forall ?_)⟩
  · intro r
    change -(-r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r) * z r =
      r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r * z r
    ring
  · intro r
    ring

private theorem center_endpoints {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z) :
    (ContinuousAt (actualJacobiWronskian params u theta z) 0 ∧
      actualJacobiWronskian params u theta z 0 = 0) ∧
    (ContinuousAt (actualJacobiBilinearPohozaev params u theta z) 0 ∧
      actualJacobiBilinearPohozaev params u theta z 0 = 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hcRay : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hV : ContinuousAt (rayPotential params u theta) 0 :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hcRay).continuousAt
  have hD : ContinuousAt (deriv (rayPotential params u theta)) 0 :=
    (ground_hasDerivAt_deriv_center_reaction hu hN ha w theta).continuousAt
  have hZ := hz.regular.continuous.continuousAt (x := (0 : ℝ))
  have hE := (hz.regular.continuous_deriv (by norm_num)).continuousAt (x := (0 : ℝ))
  have hsl : sourceLevel params < rayPotential params u theta 0 := by
    simpa only [rayPotential, zero_smul] using ground_center_above_sourceLevel hu hN ha w theta
  have hF := (sourceReaction_hasDerivAt hu.isAdmissible hsl).continuousAt.comp hV
  have hp : ContinuousAt (fun r : ℝ => r ^ (params.N : ℝ)) 0 :=
    continuousAt_id.rpow_const (Or.inr hu.isAdmissible.N_pos_real.le)
  have hp1 : ContinuousAt (fun r : ℝ => r ^ ((params.N : ℝ) - 1)) 0 :=
    continuousAt_id.rpow_const (Or.inr (by linarith))
  refine ⟨⟨hp1.mul ((hD.mul hZ).sub (hV.mul hE)), ?_⟩,
    ⟨(hp.mul ((hD.mul hE).add (hF.mul hZ))).add
      ((hp1.const_mul (((params.N : ℝ) - 2) / 2)).mul ((hZ.mul hD).add (hV.mul hE))), ?_⟩⟩
  · simp only [actualJacobiWronskian, jacobiWronskian,
      Real.zero_rpow (by linarith : (params.N : ℝ) - 1 ≠ 0), zero_mul]
  · simp only [actualJacobiBilinearPohozaev, jacobiBilinearPohozaev,
      Real.zero_rpow hu.isAdmissible.N_pos_real.ne',
      Real.zero_rpow (by linarith : (params.N : ℝ) - 1 ≠ 0), zero_mul, mul_zero, zero_add]

/-- The actual Wronskian endpoint at infinity is paid by both genuine flux
limits and the already proved potential/variation decay. -/
theorem ground_actualJacobiWronskian_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (actualJacobiWronskian params u theta z) atTop (𝓝 0) := by
  obtain ⟨hfirst, hsecond⟩ := mixed_terms_tendsto_zero hu hN ha w hp2 theta hz hODE
  have hd := hfirst.sub hsecond
  simp only [sub_zero] at hd
  apply hd.congr'
  exact Eventually.of_forall (fun r => by
    dsimp only [actualJacobiWronskian, jacobiWronskian]
    ring)

/-- All three terms in the actual bilinear Pohozaev endpoint vanish. This
uses the original strict source decay mk>N+2, not an endpoint assumption. -/
theorem ground_actualJacobiBilinearPohozaev_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (actualJacobiBilinearPohozaev params u theta z) atTop (𝓝 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hg := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hneg : Tendsto (fun r : ℝ => r ^ (2 - (params.N : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hn)
  have hkin := (((solution_potential_flux_tendsto hu.isSolution hu.isAdmissible hN ha w theta).neg).mul
    ((ground_jacobi_flux_tendsto hu hN ha w hp2 theta hz hODE).neg)).mul hneg
  simp only [mul_zero] at hkin
  have hkinetic : Tendsto (fun r : ℝ => r ^ (params.N : ℝ) *
      deriv (rayPotential params u theta) r * deriv z r) atTop (𝓝 0) := by
    apply hkin.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpw : r ^ ((params.N : ℝ) - 1) * r ^ ((params.N : ℝ) - 1) *
        r ^ (2 - (params.N : ℝ)) = r ^ (params.N : ℝ) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    change (-(-r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r) *
      -(-r ^ ((params.N : ℝ) - 1) * deriv z r)) * r ^ (2 - (params.N : ℝ)) = _
    calc
      _ = (r ^ ((params.N : ℝ) - 1) * r ^ ((params.N : ℝ) - 1) *
          r ^ (2 - (params.N : ℝ))) * deriv (rayPotential params u theta) r * deriv z r := by ring
      _ = _ := by rw [hpw]
  have hpower : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) -
      ((params.N : ℝ) - 2) * sourceDensityExponent params)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith :
      0 < ((params.N : ℝ) - 2) * sourceDensityExponent params - (params.N : ℝ))
  have hsrc := ((ground_sourceReaction_scaled_tendsto hu hN ha w hp2 theta).mul hpower).mul
    (hz.tendsto_zero (by linarith)).1
  simp only [mul_zero, zero_mul] at hsrc
  have hsource : Tendsto (fun r : ℝ => r ^ (params.N : ℝ) *
      sourceReaction params (rayPotential params u theta r) * z r) atTop (𝓝 0) := by
    apply hsrc.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpw : r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) *
        r ^ ((params.N : ℝ) - ((params.N : ℝ) - 2) * sourceDensityExponent params) =
        r ^ (params.N : ℝ) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    calc
      _ = (r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) *
          r ^ ((params.N : ℝ) - ((params.N : ℝ) - 2) * sourceDensityExponent params)) *
          sourceReaction params (rayPotential params u theta r) * z r := by ring
      _ = _ := by rw [hpw]
  obtain ⟨hfirst, hsecond⟩ := mixed_terms_tendsto_zero hu hN ha w hp2 theta hz hODE
  have hmixed := (hfirst.add hsecond).const_mul (((params.N : ℝ) - 2) / 2)
  simp only [zero_add, mul_zero] at hmixed
  have hd := (hkinetic.add hsource).add hmixed
  simp only [zero_add] at hd
  apply hd.congr'
  exact Eventually.of_forall (fun r => by
    dsimp only [actualJacobiBilinearPohozaev, jacobiBilinearPohozaev, Function.comp_apply]
    ring)

/-- Both exact D6 signed moments vanish, with no assumed linearized
constraint or neighboring ground-state family. -/
theorem ground_jacobi_integral_obstructions {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    (∫ r in Ioi (0 : ℝ), jacobiXIntegrand params u theta z r) = 0 ∧
      (∫ r in Ioi (0 : ℝ), jacobiUIntegrand params u theta z r) = 0 := by
  obtain ⟨hX, hU⟩ := ground_jacobi_moment_integrability hu hN ha w hp2 theta hz
  obtain ⟨hW0, hQ0⟩ := center_endpoints hu hN ha w hp2 theta hz
  have hIW := integral_Ioi_of_hasDerivAt_of_tendsto hW0.1.continuousWithinAt
    (fun r hr => ground_actualJacobiWronskian_hasDerivAt hu hN ha w hp2 theta hz hODE hr)
    (hU.sub hX) (ground_actualJacobiWronskian_tendsto_zero hu hN ha w hp2 theta hz hODE)
  rw [hW0.2, sub_zero, integral_sub hU hX] at hIW
  have hIQ := integral_Ioi_of_hasDerivAt_of_tendsto hQ0.1.continuousWithinAt
    (fun r hr => ground_actualJacobiBilinearPohozaev_hasDerivAt hu hN ha w hp2 theta hz hODE hr)
    ((hX.const_mul ((params.N : ℝ) - ((params.N : ℝ) - 2) / 2)).sub
      (hU.const_mul (((params.N : ℝ) - 2) / 2)))
    (ground_actualJacobiBilinearPohozaev_tendsto_zero hu hN ha w hp2 theta hz hODE)
  rw [hQ0.2, sub_zero, integral_sub
      (hX.const_mul ((params.N : ℝ) - ((params.N : ℝ) - 2) / 2))
      (hU.const_mul (((params.N : ℝ) - 2) / 2)), integral_const_mul, integral_const_mul] at hIQ
  have heq : (∫ r in Ioi (0 : ℝ), jacobiUIntegrand params u theta z r) =
      (∫ r in Ioi (0 : ℝ), jacobiXIntegrand params u theta z r) := sub_eq_zero.mp hIW
  rw [heq] at hIQ
  constructor
  · linarith
  · rw [heq]
    linarith

end TfcTf000.NewtonKernelObstruction
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual physical Jacobi Cauchy uniqueness away from the origin

F041 / D1 and D5. This is a time-dependent linear IVP for the literal
physical Jacobi equation. Coefficient bounds are derived on compact
positive-radius intervals. It is not boundary-value uniqueness, a shooting
family, or an assumed kernel exclusion.
-/

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TfcTf000.NewtonKernelIVP

open TfcTf000.NewtonKernelSpaces

def jacobiState (z : ℝ → ℝ) (r : ℝ) : ℝ × ℝ := (z r, deriv z r)

def jacobiField (n : ℝ) (a : ℝ → ℝ) (r : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, -(n - 1) / r * y.2 - a r * y.1)

/-- State Lipschitz regularity is uniform on the actual compact positive
radius interval and requires no derivative of the time coefficient. -/
theorem jacobiField_lipschitzWith_on_interval {n eps U : ℝ} {a : ℝ → ℝ}
    (hn : 1 ≤ n) (heps : 0 < eps) (ha : ContinuousOn a (Icc eps U)) :
    ∃ K : ℝ≥0, ∀ r ∈ Icc eps U, LipschitzWith K (jacobiField n a r) := by
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let C : ℝ := |C0| + 1
  let B : ℝ := (n - 1) / eps
  have hC : 0 ≤ C := by dsimp only [C]; linarith [abs_nonneg C0]
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hn) heps.le
  let K : ℝ≥0 := ⟨1 + B + C, by linarith⟩
  refine ⟨K, ?_⟩
  intro r hr
  have hr0 : 0 < r := heps.trans_le hr.1
  have hcoef : ‖a r‖ ≤ C := (hC0 r hr).trans (by dsimp only [C]; linarith [le_abs_self C0])
  have hquot : (n - 1) / r ≤ B :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hn) heps hr.1
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hfst : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have hsnd : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  have hqnorm : ‖-(n - 1) / r‖ = (n - 1) / r := by
    rw [norm_div, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn),
      Real.norm_eq_abs, abs_of_pos hr0]
  have hsecond : ‖-(n - 1) / r * x.2 - a r * x.1 -
      (-(n - 1) / r * y.2 - a r * y.1)‖ ≤ (B + C) * ‖x - y‖ := by
    calc
      _ = ‖(-(n - 1) / r) * (x.2 - y.2) + (-a r) * (x.1 - y.1)‖ := by congr 1; ring
      _ ≤ ‖(-(n - 1) / r) * (x.2 - y.2)‖ + ‖(-a r) * (x.1 - y.1)‖ := norm_add_le _ _
      _ = ((n - 1) / r) * ‖x.2 - y.2‖ + ‖a r‖ * ‖x.1 - y.1‖ := by
        rw [norm_mul, norm_mul, hqnorm, norm_neg]
      _ ≤ B * ‖x - y‖ + C * ‖x - y‖ := add_le_add
        (mul_le_mul hquot hsnd (norm_nonneg _) hB)
        (mul_le_mul hcoef hfst (norm_nonneg _) hC)
      _ = _ := by ring
  change max ‖x.2 - y.2‖ ‖-(n - 1) / r * x.2 - a r * x.1 -
    (-(n - 1) / r * y.2 - a r * y.1)‖ ≤ (K : ℝ) * ‖x - y‖
  apply max_le
  · change ‖x.2 - y.2‖ ≤ (1 + B + C) * ‖x - y‖
    nlinarith [norm_nonneg (x - y)]
  · apply hsecond.trans
    change (B + C) * ‖x - y‖ ≤ (1 + B + C) * ‖x - y‖
    nlinarith [norm_nonneg (x - y)]

/-- The state derivative is obtained from the actual second-order equation. -/
theorem jacobiState_hasDerivAt {n : ℝ} {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation n a z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (jacobiState z) (jacobiField n a r (jacobiState z r)) r := by
  have he : deriv (deriv z) r = -(n - 1) / r * deriv z r - a r * z r := by
    have h := hODE r hr
    linear_combination h
  apply (((hz.differentiable (by norm_num) r).hasDerivAt).prodMk
    (hz.differentiable_deriv_two r).hasDerivAt).congr_deriv
  ext <;> simp only [jacobiState, jacobiField, he]

/-- A zero value and derivative at one positive radius force zero at every
positive radius. The original equation is the only ODE premise. -/
theorem jacobi_eq_zero_of_cauchy_zero {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z)
    {r0 : ℝ} (hr0 : 0 < r0) (hz0 : z r0 = 0) (hd0 : deriv z r0 = 0) :
    ∀ r ≥ 0, z r = 0 := by
  have hpos : ∀ r > 0, z r = 0 := by
    intro r hr
    let eps : ℝ := min r r0 / 2
    let U : ℝ := max r r0 + 1
    have hmin : 0 < min r r0 := lt_min hr hr0
    have heps : 0 < eps := half_pos hmin
    have hrmem : r ∈ Icc eps U := by
      dsimp only [eps, U]
      constructor <;> linarith [min_le_left r r0, le_max_left r r0]
    have hr0mem : r0 ∈ Ioo eps U := by
      dsimp only [eps, U]
      constructor <;> linarith [min_le_right r r0, le_max_right r r0]
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    obtain ⟨K, hK⟩ := jacobiField_lipschitzWith_on_interval hn heps ha.continuousOn
    have hd : ∀ t ∈ Ioo eps U,
        HasDerivAt (jacobiState z) (jacobiField (N : ℝ) a t (jacobiState z t)) t :=
      fun t ht => jacobiState_hasDerivAt hz hODE (heps.trans ht.1)
    have heq : EqOn (jacobiState z) (fun _ => (0 : ℝ × ℝ)) (Icc eps U) := by
      apply ODE_solution_unique_of_mem_Icc (s := fun _ => (univ : Set (ℝ × ℝ)))
        (fun t ht => (hK t ⟨ht.1.le, ht.2.le⟩).lipschitzOnWith) hr0mem
        (hz.continuous.prodMk (hz.continuous_deriv (by norm_num))).continuousOn hd
        (fun _ _ => mem_univ _) continuousOn_const _ (fun _ _ => mem_univ _) _
      · intro t ht
        simpa only [jacobiField, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero,
          Prod.mk_zero_zero] using
          (hasDerivAt_const t (0 : ℝ × ℝ))
      · simp only [jacobiState, hz0, hd0, Prod.mk_zero_zero]
    exact congrArg Prod.fst (heq hrmem)
  have hcenter : z 0 = 0 := by
    have hlim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hpos r hr).symm
    exact tendsto_nhds_unique (hz.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) hlim
  intro r hr
  rcases eq_or_lt_of_le hr with (hr | hr)
  · simpa only [← hr] using hcenter
  · exact hpos r hr

/-- Every interior zero of a nonzero regular Jacobi variation is transverse. -/
theorem jacobi_deriv_ne_zero_at_zero {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z)
    (hnonzero : ∃ s ≥ 0, z s ≠ 0) {r : ℝ} (hr : 0 < r) (hzr : z r = 0) :
    deriv z r ≠ 0 := by
  intro hd
  obtain ⟨s, hs, hzs⟩ := hnonzero
  exact hzs (jacobi_eq_zero_of_cauchy_zero hN ha hz hODE hr hzr hd s hs)

end TfcTf000.NewtonKernelIVP
end
end


section

/-!
# Actual compact p2 Newton radial kernel exclusion

F046 / TF009, kernel-map Section2. The paid generic Wronskian identity
transports its genuine center value0 to the actual support boundary. The
literal nonzero scaling residual and actual exterior Robin condition pay
zero Cauchy data; generic linear IVP uniqueness then excludes the kernel.
The continuous weighted integral class gains its regularity from the actual
compact signed source, without H1, derivative weights or a supplied cap.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2NearNewtonKernel

open TfcTf000.P2NearNewtonScalar TfcTf000.P2NearNewtonJacobiRepresentation TfcTf000.P2NearNewtonScaling
open TfcTf000.P2Fractional TfcTf000.RadialBoundary TfcTf000.NewtonRepresentation TfcTf000.NewtonKernelSpaces
open TfcTf000.NearNewtonSpace TfcTf000.SmallSetInteraction TfcTf000.NewtonKernelObstruction

/-- The center factor and true continuity pay zero Wronskian. This generic
consumer has only literal ODE derivatives, not a ground/kernel premise. -/
private theorem wronskian_zero_at_radius {N : ℕ} (hN : 3 ≤ N)
    {S D a z : ℝ → ℝ} (hS : Continuous S) (hD : Continuous D)
    (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z)
    (hSd : ∀ r > 0, HasDerivAt S (D r) r)
    (hDd : ∀ r > 0, HasDerivAt D (-((N : ℝ)-1)/r*D r-a r*S r) r)
    {R : ℝ} (hR : 0 < R) : jacobiWronskian (N : ℝ) S D z (deriv z) R = 0 := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn : 0 < (N : ℝ)-1 := by linarith
  let W : ℝ → ℝ := jacobiWronskian (N : ℝ) S D z (deriv z)
  have hWc : Continuous W := by
    exact (Real.continuous_rpow_const hn.le).mul
      ((hD.mul hz.continuous).sub (hS.mul (hz.continuous_deriv (by norm_num))))
  have hW0 : W 0 = 0 := by
    simp only [W, jacobiWronskian, Real.zero_rpow hn.ne', zero_mul]
  have hd : ∀ r > 0, HasDerivAt W 0 r := by
    intro r hr
    have he : HasDerivAt (deriv z)
        (-((N : ℝ)-1)/r*deriv z r-a r*z r) r := by
      apply (hz.differentiable_deriv_two r).hasDerivAt.congr_deriv
      linear_combination hODE r hr
    have hw := jacobiWronskian_hasDerivAt (f := a r*S r) (a := a r)
      hr (hSd r hr) (hDd r hr) (hz.differentiable (by norm_num) r).hasDerivAt he
    apply hw.congr_deriv
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := W)
    (f' := fun _ => (0 : ℝ)) hR.le hWc.continuousOn
      (fun r hr => hd r hr.1) (intervalIntegrable_const)
  simpa only [intervalIntegral.integral_zero, hW0, sub_zero] using hFTC.symm

/-- Original C2 and actual decay suffice. The boundary kernel is excluded,
not assumed or replaced by Cauchy uniqueness alone. -/
theorem ground_jacobi_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (params.N : ℝ) (radialCoefficient params u theta) z)
    (hzero : Tendsto z atTop (𝓝 0)) : ∀ r ≥ 0, z r = 0 := by
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let S : ℝ → ℝ := scalingJacobi params.q V
  let D : ℝ → ℝ := scalingSlope params.q V
  have hV : ContDiff ℝ 2 V := ground_potential_contDiff_two w hu hN ha hp2 hqUpper theta
  have hVd : Continuous (deriv V) := hV.continuous_deriv (by norm_num)
  have hVd1 : ContDiff ℝ 1 (deriv V) := hV.deriv'
  have hVdd : Continuous (deriv (deriv V)) := hVd1.continuous_deriv_one
  have hS : Continuous S := by
    exact (continuous_const.mul (hV.continuous.sub continuous_const)).add
      (continuous_id.mul hVd)
  have hD : Continuous D := by
    exact (continuous_const.mul hVd).add (continuous_id.mul hVdd)
  have hR := (TfcTf000.OriginalPositiveInverse.ground_support_p_eq_two w hu hp2).1
  have hW := wronskian_zero_at_radius hN hS hD hz hODE
    (fun r _ => scalingJacobi_hasDerivAt hV r)
    (fun r hr => ground_scalingSlope_hasDerivAt w hu hN ha hp2 hqUpper theta hr) hR
  have hinner : D w.supportRadius*z w.supportRadius-
      S w.supportRadius*deriv z w.supportRadius = 0 := by
    exact (mul_eq_zero.mp hW).resolve_left (Real.rpow_pos_of_pos hR _).ne'
  have hb := ground_jacobi_robin w hu hN ha hp2 hqUpper theta hz hODE hzero
  have hp : (D w.supportRadius+((params.N : ℝ)-2)/w.supportRadius*S w.supportRadius)*
      z w.supportRadius = 0 := by
    calc
      _ = D w.supportRadius*z w.supportRadius-S w.supportRadius*deriv z w.supportRadius +
          S w.supportRadius*(deriv z w.supportRadius+
            ((params.N : ℝ)-2)/w.supportRadius*z w.supportRadius) := by ring
      _ = 0 := by rw [hinner, hb, mul_zero, add_zero]
  have hk : 1 < plasmaExponent params.q := by
    unfold plasmaExponent
    apply (lt_div_iff₀ (sub_pos.mpr hu.isAdmissible.q_gt_two)).2
    linarith
  have hNr : (3 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hN
  have hm : (params.N : ℝ)-2 ≠ 0 := by linarith
  have hres : D w.supportRadius+((params.N : ℝ)-2)/w.supportRadius*S w.supportRadius ≠ 0 := by
    change scalingSlope params.q V w.supportRadius+
      ((params.N : ℝ)-2)/w.supportRadius*scalingJacobi params.q V w.supportRadius ≠ 0
    rw [ground_scaling_robin_residual w hu hN ha hp2 hqUpper theta]
    exact div_ne_zero (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hm)
      (mul_ne_zero (sub_pos.mpr hk).ne' hR.ne')
  have hzR : z w.supportRadius = 0 := (mul_eq_zero.mp hp).resolve_left hres
  have hdR : deriv z w.supportRadius = 0 := by
    simpa only [hzR, mul_zero, add_zero] using hb
  exact TfcTf000.NewtonKernelIVP.jacobi_eq_zero_of_cauchy_zero hN
    (radialCoefficient_continuous hu hqUpper theta) hz hODE hR hzR hdR

/-- Literal original regular radial C2/center-slope/decay class. No derivative
weight, H1, tail coefficient or Robin hypothesis is added. -/
theorem ground_radial_kernel_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N) {Z : ℝ → ℝ}
    (hZ : ContDiff ℝ 2 (fun x : Space params.N => Z ‖x‖))
    (hOrigin : deriv (evenProfile Z) 0 = 0)
    (hODE : JacobiEquation (params.N : ℝ) (radialCoefficient params u theta) (evenProfile Z))
    (hzero : Tendsto Z atTop (𝓝 0)) : ∀ r ≥ 0, Z r = 0 := by
  have heven : Tendsto (evenProfile Z) atTop (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (evenProfile_of_nonneg Z hr).symm
  have heq := ground_jacobi_eq_zero w hu hN ha hp2 hqUpper theta
    (evenProfile_contDiff hZ theta) hODE heven
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using heq r hr

/-- The literal continuous integral-space class obtains C2 and Robin from
its signed compact threshold density, and is therefore zero. -/
theorem ground_integral_kernel_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {sigma : ℝ} {Z : ℝ → ℝ} (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 < sigma)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ = densityPotential params.N 2
      (signedDensity params.q (potential params u) (fun y => Z ‖y‖)) x) :
    ∀ r ≥ 0, Z r = 0 := by
  have hreg := ground_integral_jacobi_regular w hu hN ha hp2 hqUpper theta hZ hsigma hIntegral
  have hz : Tendsto (evenProfile Z) atTop (𝓝 0) := by
    apply (weighted_bound_tendsto_zero hsigma hZ.bounded).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (evenProfile_of_nonneg Z hr).symm
  have heq := ground_jacobi_eq_zero w hu hN ha hp2 hqUpper theta hreg.1 hreg.2.2.1 hz
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using heq r hr

/-- Exact kernel exclusion on the inherited real weighted Banach space.
The unit ray and the weak integral hypotheses are constructed, not supplied. -/
theorem ground_weighted_kernel_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) {sigma : ℝ} (hsigma : 0 < sigma)
    (W : WeightedRadial params.N sigma)
    (hIntegral : ∀ x : Space params.N, physical sigma W x = densityPotential params.N 2
      (signedDensity params.q (potential params u) (physical sigma W)) x) : W = 0 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨TfcTf000.ReflectionCenter.axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using TfcTf000.ReflectionCenter.axis_norm i⟩
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  let Z : ℝ → ℝ := fun r => physical sigma W (r • theta.1)
  have hZc : Continuous Z := (physical_continuous sigma W).comp (by fun_prop)
  have hZ : WeightedContinuousVariation sigma Z := by
    refine ⟨hZc.continuousOn, ‖W‖, norm_nonneg W, ?_⟩
    intro r hr
    have hn : ‖r • theta.1‖ = r := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, htheta, mul_one]
    simpa only [Z, weight, hn] using weighted_abs_le_norm sigma W (r • theta.1)
  have hrepr : ∀ x : Space params.N, Z ‖x‖ = physical sigma W x := by
    intro x
    apply physical_radial sigma W
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), htheta, mul_one]
  have heq : (fun y : Space params.N => Z ‖y‖) = physical sigma W := funext hrepr
  have hInt : ∀ x : Space params.N, Z ‖x‖ = densityPotential params.N 2
      (signedDensity params.q (potential params u) (fun y => Z ‖y‖)) x := by
    intro x
    rw [heq, hrepr x]
    exact hIntegral x
  have hzero := ground_integral_kernel_eq_zero w hu hN ha hp2 hqUpper theta hZ hsigma hInt
  apply physical_injective sigma
  funext x
  simp only [physical_zero, Pi.zero_apply]
  rw [← hrepr x]
  exact hzero ‖x‖ (norm_nonneg x)

end TfcTf000.P2NearNewtonKernel
end
end


section

/-!
# Actual compact p2 Newton linearization and its real bounded inverse

F046 / TF009, kernel-map Section4. The physical derivative supplies the
literal compact signed Jacobi integral equation. The new p2 weak kernel
excludes eigenvalue1; the Fredholm theorem on a real Banach space yields
Id-DT as an actual continuous linear equivalence. No C2, tail, compactness,
kernel-triviality or invertibility premise is added to an original ground.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.P2NearNewtonLinearization

open TfcTf000.NearNewtonSpace TfcTf000.P2NearNewtonScalar TfcTf000.P2NearNewtonNonlinearMap
open TfcTf000.P2NearNewtonKernel TfcTf000.RadialBoundary TfcTf000.SmallSetInteraction

/-- A fixed vector supplies the exact weak signed integral class, so the
actual compact p2 kernel applies without new regularity hypotheses. -/
theorem ground_newton_derivative_fixedPoint_eq_zero
    {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (hd : (params.N : ℝ) < d) (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u)
    (Z : WeightedRadial params.N sigma)
    (hfix : nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z = Z) : Z = 0 := by
  have heq := physical_nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two
    hqUpper sigma hs d (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z
  rw [hfix, hV] at heq
  apply ground_weighted_kernel_eq_zero w hu hN ha hp2 hqUpper hs Z
  intro x
  change physical sigma Z x = densityPotential params.N 2
    (fun y => thresholdDerivative params.q (potential params u y)*physical sigma Z y) x
  exact congrFun heq x

/-- The original compact derivative has no eigenvalue1; the real Fredholm theorem proves an actual operator unit without an inverse premise. -/
theorem ground_newton_linearization_isUnit
    {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (hd : (params.N : ℝ) < d) (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u) :
    IsUnit (1 - nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V) := by
  let K : WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
    nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V
  have hcompact : IsCompactOperator K := nonlinearDerivative_isCompactOperator
    hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ V
  rcases hcompact.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with heig | hres
  · obtain ⟨Z, hZ⟩ := heig.exists_hasEigenvector
    have hfix : K Z = Z := by
      simpa only [ContinuousLinearMap.coe_coe, one_smul] using hZ.apply_eq_smul
    have hz : Z = 0 := ground_newton_derivative_fixedPoint_eq_zero w hu hN ha hp2 hqUpper
      sigma hs d hd hσ V hV Z hfix
    exact False.elim (hZ.2 hz)
  · change IsUnit (1 - K)
    simpa only [map_one] using spectrum.mem_resolventSet_iff.mp hres

/-- The bounded inverse is the inverse of a genuine real CLM equivalence. -/
theorem ground_newton_linearization_equiv
    {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (hd : (params.N : ℝ) < d) (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u) :
    ∃ E : WeightedRadial params.N sigma ≃L[ℝ] WeightedRadial params.N sigma,
      ∀ Z, E Z = Z - nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
        (by norm_num : 0 < (2 : ℝ))
        (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z := by
  let K : WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
    nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V
  have hunit : IsUnit (1 - K) :=
    ground_newton_linearization_isUnit w hu hN ha hp2 hqUpper sigma hs d hd hσ V hV
  have hbij : Function.Bijective (1 - K : WeightedRadial params.N sigma →L[ℝ]
      WeightedRadial params.N sigma) := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let E := ContinuousLinearEquiv.ofBijective (1 - K)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨E, ?_⟩
  intro Z
  change (1 - K) Z = Z - K Z
  simp only [ContinuousLinearMap.sub_apply, one_apply_eq_self]

end TfcTf000.P2NearNewtonLinearization
end
end
end
