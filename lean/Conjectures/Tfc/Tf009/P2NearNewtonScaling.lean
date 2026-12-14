import Conjectures.Tfc.Tf009.NewtonCompact
import Conjectures.Tfc.Tf009.NewtonInterior
import Conjectures.Tfc.Tf009.NewtonKernelIntegralRegularity
import Conjectures.Tfc.Tf009.NewtonKernelRepresentation
import Conjectures.Tfc.Tf009.P2NearNewtonScalar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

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
