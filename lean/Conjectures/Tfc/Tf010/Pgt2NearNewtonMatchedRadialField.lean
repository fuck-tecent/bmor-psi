import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf010.NewtonCenterSecond
import Conjectures.Tfc.Tf010.NewtonCompact
import Conjectures.Tfc.Tf010.NewtonInterior
import Conjectures.Tfc.Tf010.NewtonKernelIntegralRegularity
import Conjectures.Tfc.Tf010.Pgt2NearNewtonGroundProfile
import Conjectures.Tfc.Tf010.Pgt2NearNewtonMatchedProfileJet
import Conjectures.Tfc.Tf010.Pgt2NearNewtonTrialKernel
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.RadialBoundary TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation
open TfcTf000.NewtonConvolution TfcTf000.NewtonDifferentiation TfcTf000.NewtonInterior
open TfcTf000.NewtonKernelSpaces
open TfcTf000.SmallSetInteraction
def perturbationDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N) : Profile params.N :=
  (Metric.ball (0 : Space params.N) 1).indicator
    (fun x => (interiorProfile (params := params) w x) ^ (params.p - 1) * eta x)

def radialPerturbationDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  perturbationDensity (params := params) w eta (r • theta.1)

def perturbationNewtonRay {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  densityPotential params.N 2 (perturbationDensity (params := params) w eta)
    (r • theta.1)

theorem original_perturbationDensity_continuous {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0) :
    Continuous (perturbationDensity (params := params) w eta) := by
  let f : Profile params.N := fun x =>
    (interiorProfile (params := params) w x) ^ (params.p - 1) * eta x
  have hf : ContinuousOn f (Metric.closedBall (0 : Space params.N) 1) :=
    ((interiorProfile_continuousOn w hu hp).rpow_const
      (fun _ _ => Or.inr (by linarith : 0 ≤ params.p - 1))).mul hEta
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  change Continuous ((Metric.ball (0 : Space params.N) 1).indicator f)
  apply continuous_indicator
  · intro x hx
    have hx1 : ‖x‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using
        (Metric.frontier_ball_subset_sphere hx)
    have heq : eta x = eta theta.1 :=
      hRad x theta.1 hx1.le htheta.le (hx1.trans htheta.symm)
    dsimp only [f]
    rw [heq, hZero, mul_zero]
  · exact hf.mono Metric.closure_ball_subset_closedBall

theorem original_perturbationDensity_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1)) :
    Integrable (perturbationDensity (params := params) w eta) (lebesgue params.N) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by
    unfold lebesgue
    infer_instance
  let f : Profile params.N := fun x =>
    (interiorProfile (params := params) w x) ^ (params.p - 1) * eta x
  have hf : ContinuousOn f (Metric.closedBall (0 : Space params.N) 1) :=
    ((interiorProfile_continuousOn w hu hp).rpow_const
      (fun _ _ => Or.inr (by linarith : 0 ≤ params.p - 1))).mul hEta
  have hclosed : IntegrableOn f (Metric.closedBall (0 : Space params.N) 1)
      (lebesgue params.N) :=
    ContinuousOn.integrableOn_compact (μ := lebesgue params.N)
      (isCompact_closedBall (0 : Space params.N) 1) hf
  have hball : IntegrableOn f (Metric.ball (0 : Space params.N) 1)
      (lebesgue params.N) := hclosed.mono_set Metric.ball_subset_closedBall
  change Integrable ((Metric.ball (0 : Space params.N) 1).indicator f) (lebesgue params.N)
  exact (MeasureTheory.integrable_indicator_iff (f := f) (μ := lebesgue params.N)
    measurableSet_ball).mpr hball

theorem original_perturbationDensity_eq_radial {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N}
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (x : Space params.N) :
    perturbationDensity (params := params) w eta x =
      radialPerturbationDensity (params := params) w eta theta ‖x‖ := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hn : ‖‖x‖ • theta.1‖ = ‖x‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
      htheta, mul_one]
  by_cases hx1 : ‖x‖ < 1
  · have hxball : x ∈ Metric.ball (0 : Space params.N) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx1
    have htball : ‖x‖ • theta.1 ∈ Metric.ball (0 : Space params.N) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hx1
    have hW : interiorProfile (params := params) w x =
        interiorProfile (params := params) w (‖x‖ • theta.1) :=
      interiorProfile_radial w hu hn.symm
    have hEtaEq : eta x = eta (‖x‖ • theta.1) :=
      hRad x (‖x‖ • theta.1) hx1.le (by rw [hn]; exact hx1.le) hn.symm
    simp only [radialPerturbationDensity, perturbationDensity,
      indicator_of_mem hxball, indicator_of_mem htball]
    exact congrArg₂ (fun a b : ℝ => a ^ (params.p - 1) * b) hW hEtaEq
  · have hxball : x ∉ Metric.ball (0 : Space params.N) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx1
    have htball : ‖x‖ • theta.1 ∉ Metric.ball (0 : Space params.N) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hx1
    simp only [radialPerturbationDensity, perturbationDensity,
      indicator_of_notMem hxball, indicator_of_notMem htball]

theorem original_directionKernel_eq_densityPotential {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1)) (x : Space params.N) :
    rieszConstant params.N 2 *
        bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta x =
      densityPotential params.N 2 (perturbationDensity (params := params) w eta) x := by
  have haN : (2 : ℝ) < (params.N : ℝ) := by
    exact_mod_cast (by omega : 2 < params.N)
  have heq : (fun y : Space params.N => rieszKernel params.N 2 (x - y) *
      perturbationDensity (params := params) w eta y) =
      (fun y : Space params.N => rieszConstant params.N 2 *
        (Metric.ball (0 : Space params.N) 1).indicator
          (fun z => ‖x - z‖ ^ (2 - (params.N : ℝ)) *
            (interiorProfile (params := params) w z) ^ (params.p - 1) * eta z) y) := by
    funext y
    rw [rieszKernel_eq_norm_rpow haN]
    by_cases hy : y ∈ Metric.ball (0 : Space params.N) 1
    · simp only [perturbationDensity, indicator_of_mem hy]
      ring
    · simp only [perturbationDensity, indicator_of_notMem hy, mul_zero]
  change rieszConstant params.N 2 *
      bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta x =
    ∫ y : Space params.N, rieszKernel params.N 2 (x - y) *
      perturbationDensity (params := params) w eta y ∂lebesgue params.N
  rw [heq, integral_const_mul, integral_indicator measurableSet_ball]
  rfl

theorem original_directionKernel_eq_radialPotential {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) {x : Space params.N} (hx : x ≠ 0) :
    rieszConstant params.N 2 *
        bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta x =
      radialPotential params.N (radialPerturbationDensity (params := params) w eta theta) ‖x‖ := by
  let rho : ℝ → ℝ := radialPerturbationDensity (params := params) w eta theta
  have hI : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N) :=
    MeasureTheory.Integrable.congr (original_perturbationDensity_integrable w hu hp hEta)
      (Eventually.of_forall fun y => original_perturbationDensity_eq_radial w hu hp hRad theta y)
  let f : Profile params.N := fun y =>
    (interiorProfile (params := params) w y) ^ (params.p - 1) * eta y
  have hf : ContinuousOn f (Metric.closedBall (0 : Space params.N) 1) :=
    ((interiorProfile_continuousOn w hu hp).rpow_const
      (fun _ _ => Or.inr (by linarith : 0 ≤ params.p - 1))).mul hEta
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space params.N) 1).bddAbove_image hf.norm
  have hb (y : Space params.N) : ‖perturbationDensity (params := params) w eta y‖ ≤ max B 0 := by
    by_cases hy : y ∈ Metric.ball (0 : Space params.N) 1
    · change ‖(Metric.ball (0 : Space params.N) 1).indicator f y‖ ≤ max B 0
      rw [indicator_of_mem hy]
      exact (hB ⟨y, Metric.ball_subset_closedBall hy, rfl⟩).trans (le_max_left _ _)
    · simp only [perturbationDensity, indicator_of_notMem hy, norm_zero]
      exact le_max_right _ _
  have hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K := by
    refine ⟨1, zero_lt_one, max B 0, le_max_right _ _, ?_⟩
    exact Eventually.of_forall fun y _ => by
      change ‖radialPerturbationDensity (params := params) w eta theta ‖y‖‖ ≤ max B 0
      rw [← original_perturbationDensity_eq_radial w hu hp hRad theta y]
      exact hb y
  have hConv := densityPotential_eq_radialPotential hN hI hx hlocal
  have hDensityEq : perturbationDensity (params := params) w eta =
      (fun y : Space params.N => rho ‖y‖) := by
    funext y
    exact original_perturbationDensity_eq_radial w hu hp hRad theta y
  rw [← hDensityEq] at hConv
  exact (original_directionKernel_eq_densityPotential w hu hp hN hEta x).trans hConv

theorem original_perturbationNewtonRay_hasDerivAt {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (perturbationNewtonRay (params := params) w eta theta)
      (radialSlope params.N (radialPerturbationDensity (params := params) w eta theta) r) r := by
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let rho : ℝ → ℝ := radialPerturbationDensity (params := params) w eta theta
  have hI : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N) :=
    MeasureTheory.Integrable.congr (original_perturbationDensity_integrable w hu hp hEta)
      (Eventually.of_forall fun y => original_perturbationDensity_eq_radial w hu hp hRad theta y)
  have hm := radialDensity_mass_integrable hN hI
  have heq : P =ᶠ[𝓝 r] radialPotential params.N rho := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ‖s • theta.1‖ = s := norm_positive_smul_sphere theta hs0
    have hsne : s • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hs0)
    calc
      P s = rieszConstant params.N 2 *
          bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta
            (s • theta.1) :=
        (original_directionKernel_eq_densityPotential w hu hp hN hEta (s • theta.1)).symm
      _ = radialPotential params.N rho ‖s • theta.1‖ :=
        original_directionKernel_eq_radialPotential w hu hp hN hEta hRad theta hsne
      _ = radialPotential params.N rho s := by rw [hn]
  have hraw := (radialPotential_hasDerivAt_of_mass hN hm hr).congr_of_eventuallyEq heq
  rw [hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.of_isLittleOTVS hraw.hasFDerivAt.isLittleOTVS

theorem original_perturbationNewtonRay_even_contDiffTwo {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0) :
    ContDiff ℝ 2 (evenProfile (perturbationNewtonRay (params := params) w eta theta)) ∧
      HasDerivAt (evenProfile (perturbationNewtonRay (params := params) w eta theta)) 0 0 ∧
      HasDerivAt (deriv (evenProfile (perturbationNewtonRay (params := params) w eta theta)))
        (-radialPerturbationDensity (params := params) w eta theta 0 / (params.N : ℝ)) 0 := by
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let sigma : Profile params.N := perturbationDensity (params := params) w eta
  let rho : ℝ → ℝ := radialPerturbationDensity (params := params) w eta theta
  have hSigma : Continuous sigma := original_perturbationDensity_continuous w hu hp hEta hRad theta hZero
  have hI : Integrable sigma (lebesgue params.N) := original_perturbationDensity_integrable w hu hp hEta
  have hRadialI : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N) :=
    MeasureTheory.Integrable.congr hI
      (Eventually.of_forall fun y => original_perturbationDensity_eq_radial w hu hp hRad theta y)
  have hm := radialDensity_mass_integrable hN hRadialI
  have hRay : Continuous (fun r : ℝ => r • theta.1) :=
    continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => theta.1))
  have hRho : Continuous rho := hSigma.comp hRay
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space params.N) 1).bddAbove_image hSigma.continuousOn.norm
  have hb (y : Space params.N) : ‖sigma y‖ ≤ max B 0 := by
    by_cases hy : y ∈ Metric.ball (0 : Space params.N) 1
    · exact (hB ⟨y, Metric.ball_subset_closedBall hy, rfl⟩).trans (le_max_left _ _)
    · change ‖(Metric.ball (0 : Space params.N) 1).indicator
        (fun z => (interiorProfile (params := params) w z) ^ (params.p - 1) * eta z) y‖ ≤ max B 0
      rw [indicator_of_notMem hy, norm_zero]
      exact le_max_right _ _
  have hPotential : Continuous (densityPotential params.N 2 sigma) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply TfcTf000.PotentialRegularity.densityPotential_continuousAt
      (by omega : 1 ≤ params.N) (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast (by omega : 2 < params.N)) hI
    refine ⟨1, zero_lt_one, max B 0, le_max_right _ _, ?_⟩
    exact Eventually.of_forall fun y _ => hb y
  have hP : Continuous P := hPotential.comp hRay
  have hd : ∀ r > 0, HasDerivAt (evenProfile P) (radialSlope params.N rho r) r := by
    intro r hr
    have heq : evenProfile P =ᶠ[𝓝 r] P := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact evenProfile_of_nonneg P (mem_Ioi.mp hs).le
    have hraw := (original_perturbationNewtonRay_hasDerivAt w hu hp hN hEta hRad theta hr).congr_of_eventuallyEq heq
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hraw.hasFDerivAt.isLittleOTVS
  exact TfcTf000.NewtonKernelIntegralRegularity.evenProfile_contDiff_two_of_newton_flux
    (by omega : 1 ≤ params.N) hP.continuousOn hRho hm hd

theorem original_perturbationNewtonRay_second_deriv {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (perturbationNewtonRay (params := params) w eta theta))
      (-((params.N : ℝ) - 1) / r *
          deriv (perturbationNewtonRay (params := params) w eta theta) r -
        radialPerturbationDensity (params := params) w eta theta r) r := by
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let rho : ℝ → ℝ := radialPerturbationDensity (params := params) w eta theta
  have hSigma := original_perturbationDensity_continuous w hu hp hEta hRad theta hZero
  have hRay : Continuous (fun r : ℝ => r • theta.1) :=
    continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => theta.1))
  have hRho : Continuous rho := hSigma.comp hRay
  have hI : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N) :=
    MeasureTheory.Integrable.congr (original_perturbationDensity_integrable w hu hp hEta)
      (Eventually.of_forall fun y => original_perturbationDensity_eq_radial w hu hp hRad theta y)
  have hm := radialDensity_mass_integrable hN hI
  have hSlope := radialSlope_hasDerivAt_of_mass hm hr hRho.continuousAt
  have heq : deriv P =ᶠ[𝓝 r] radialSlope params.N rho := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (original_perturbationNewtonRay_hasDerivAt w hu hp hN hEta hRad theta
      (mem_Ioi.mp hs)).deriv
  have hvalue : deriv P r = radialSlope params.N rho r :=
    (original_perturbationNewtonRay_hasDerivAt w hu hp hN hEta hRad theta hr).deriv
  change HasDerivAt (deriv P) (-((params.N : ℝ) - 1) / r * deriv P r - rho r) r
  rw [hvalue]
  have hraw := hSlope.congr_of_eventuallyEq heq
  rw [hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.of_isLittleOTVS hraw.hasFDerivAt.isLittleOTVS

theorem original_perturbationNewtonRay_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 1 ≤ r) :
    perturbationNewtonRay (params := params) w eta theta r =
      radialMass params.N (radialPerturbationDensity (params := params) w eta theta) 1 /
        ((params.N : ℝ) - 2) * r ^ (2 - (params.N : ℝ)) := by
  let rho : ℝ → ℝ := radialPerturbationDensity (params := params) w eta theta
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hn : ‖r • theta.1‖ = r := norm_positive_smul_sphere theta hr0
  have hrne : r • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr0)
  have hValue : perturbationNewtonRay (params := params) w eta theta r =
      radialPotential params.N rho r := by
    calc
      _ = rieszConstant params.N 2 *
          bareDirectionKernel params.N 2 params.p (interiorProfile (params := params) w) eta
            (r • theta.1) :=
        (original_directionKernel_eq_densityPotential w hu hp hN hEta (r • theta.1)).symm
      _ = radialPotential params.N rho ‖r • theta.1‖ :=
        original_directionKernel_eq_radialPotential w hu hp hN hEta hRad theta hrne
      _ = radialPotential params.N rho r := by rw [hn]
  have hI : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N) :=
    MeasureTheory.Integrable.congr (original_perturbationDensity_integrable w hu hp hEta)
      (Eventually.of_forall fun y => original_perturbationDensity_eq_radial w hu hp hRad theta y)
  have hm := radialDensity_mass_integrable hN hI
  have hz : ∀ s > (1 : ℝ), rho s = 0 := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hns : ‖s • theta.1‖ = s := norm_positive_smul_sphere theta hs0
    have hout : s • theta.1 ∉ Metric.ball (0 : Space params.N) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hns]
      exact not_lt.mpr hs.le
    change (Metric.ball (0 : Space params.N) 1).indicator
      (fun z => (interiorProfile (params := params) w z) ^ (params.p - 1) * eta z)
      (s • theta.1) = 0
    exact indicator_of_notMem hout _
  have hMass := TfcTf000.NewtonCompact.radialMass_eq_of_zero_outside hm zero_lt_one hz hr
  have hTail := TfcTf000.NewtonCompact.radialTail_eq_zero_of_zero_outside hz hr
  rw [hValue, radialPotential, hMass, hTail, add_zero]
  ring

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.BoundaryScalar TfcTf000.RadialBoundary TfcTf000.NewtonRepresentation
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonInterior TfcTf000.NewtonCompact
theorem original_ground_hasDerivAt_deriv_exterior {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : w.supportRadius < r) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r) r := by
  have hR : 0 < w.supportRadius :=
    w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hr0 : 0 < r := hR.trans hr
  let rho : ℝ → ℝ := fun s => |w.radial s| ^ params.p
  have hpn : params.p ≠ 0 := by linarith
  have hz : rho =ᶠ[𝓝 r] (fun _ : ℝ => 0) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    dsimp only [rho]
    rw [w.radial_zero_outside hu.isAdmissible hu.isSolution hp hs,
      abs_zero, Real.zero_rpow hpn]
  have hc : ContinuousAt rho r :=
    ContinuousAt.congr_of_eventuallyEq
      (f := fun _ : ℝ => (0 : ℝ)) (g := rho) continuousAt_const hz
  have hzero : rho r = 0 := by
    dsimp only [rho]
    rw [w.radial_zero_outside hu.isAdmissible hu.isSolution hp hr,
      abs_zero, Real.zero_rpow hpn]
  have hslope := radialSlope_hasDerivAt_of_mass
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hr0 hc
  have heq : (deriv (fun t : ℝ => potential params u (t • theta.1))) =ᶠ[𝓝 r]
      TfcTf000.NewtonRadial.radialSlope params.N rho := by
    filter_upwards [Ioi_mem_nhds hr0] with s hs
    exact (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hs).deriv
  have hfirst := (solution_potential_hasDerivAt
    hu.isSolution hu.isAdmissible hN ha w theta hr0).deriv
  have hcoef : -((params.N : ℝ) - 1) / r * TfcTf000.NewtonRadial.radialSlope params.N rho r - rho r =
      -((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r := by
    rw [hfirst, hzero, sub_zero]
  have hraw := (hslope.congr_of_eventuallyEq heq).congr_deriv hcoef
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hraw.hasFDerivAt.isLittleOTVS.congr_left fun s => by rfl


theorem original_ground_second_deriv_left_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (deriv (deriv (fun r : ℝ => potential params u (r • theta.1))))
      (𝓝[<] w.supportRadius)
      (𝓝 (-((params.N : ℝ) - 1) / w.supportRadius *
        deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius -
        (jumpValue params.p params.q) ^ params.p)) := by
  have hR : 0 < w.supportRadius :=
    w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL : 0 < jumpValue params.p params.q :=
    TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hp0 : 0 ≤ params.p := by linarith
  have htrace : Tendsto w.radial (𝓝[<] w.supportRadius)
      (𝓝 (jumpValue params.p params.q)) := by
    simpa only [(w.jump_law_of_groundState hu hp).2.1] using w.tendsto_innerTrace hR
  have hdensity : Tendsto (fun r : ℝ => |w.radial r| ^ params.p)
      (𝓝[<] w.supportRadius) (𝓝 ((jumpValue params.p params.q) ^ params.p)) := by
    have h := ((continuous_abs.tendsto (jumpValue params.p params.q)).comp htrace).rpow_const
      (Or.inr hp0)
    simpa only [Function.comp_apply, abs_of_pos hL] using h
  have hC : ContinuousAt (fun r : ℝ => -((params.N : ℝ) - 1) / r) w.supportRadius :=
    continuousAt_const.div continuousAt_id hR.ne'
  have hV := solution_potential_deriv_continuousAt
    hu.isSolution hu.isAdmissible hN ha w theta hR
  have hterm : Tendsto (fun r : ℝ => -((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r - |w.radial r| ^ params.p)
      (𝓝[<] w.supportRadius)
      (𝓝 (-((params.N : ℝ) - 1) / w.supportRadius *
        deriv (fun t : ℝ => potential params u (t • theta.1)) w.supportRadius -
        (jumpValue params.p params.q) ^ params.p)) := by
    simpa only [Pi.mul_apply, Pi.sub_apply] using
      (hC.continuousWithinAt.tendsto.mul hV.continuousWithinAt.tendsto).sub hdensity
  have hpositive : Ioi (0 : ℝ) ∈ 𝓝[<] w.supportRadius :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hR)
  have hbelow : Iio w.supportRadius ∈ 𝓝[<] w.supportRadius := self_mem_nhdsWithin
  apply hterm.congr'
  filter_upwards [hpositive, hbelow] with r hr0 hrR
  exact (ground_potential_hasDerivAt_deriv_interior hu hN ha w theta hr0 (Or.inr hrR)).deriv.symm


theorem original_ground_second_deriv_right_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (deriv (deriv (fun r : ℝ => potential params u (r • theta.1))))
      (𝓝[>] w.supportRadius)
      (𝓝 (-((params.N : ℝ) - 1) / w.supportRadius *
        deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius)) := by
  have hR : 0 < w.supportRadius :=
    w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hC : ContinuousAt (fun r : ℝ => -((params.N : ℝ) - 1) / r) w.supportRadius :=
    continuousAt_const.div continuousAt_id hR.ne'
  have hV := solution_potential_deriv_continuousAt
    hu.isSolution hu.isAdmissible hN ha w theta hR
  have hterm : Tendsto (fun r : ℝ => -((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r)
      (𝓝[>] w.supportRadius)
      (𝓝 (-((params.N : ℝ) - 1) / w.supportRadius *
        deriv (fun t : ℝ => potential params u (t • theta.1)) w.supportRadius)) := by
    simpa only [Pi.mul_apply] using
      hC.continuousWithinAt.tendsto.mul hV.continuousWithinAt.tendsto
  have habove : Ioi w.supportRadius ∈ 𝓝[>] w.supportRadius := self_mem_nhdsWithin
  apply hterm.congr'
  filter_upwards [habove] with r hr
  exact (original_ground_hasDerivAt_deriv_exterior hu hp hN ha w theta hr).deriv.symm


theorem original_ground_deriv_hasDerivWithinAt_left {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : WeakRadialWitness u) (theta : UnitSphere params.N) :
    HasDerivWithinAt (deriv (fun r : ℝ => potential params u (r • theta.1)))
      (-((params.N : ℝ) - 1) / w.supportRadius *
        deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius -
        (jumpValue params.p params.q) ^ params.p)
      (Iic w.supportRadius) w.supportRadius := by
  have hR : 0 < w.supportRadius :=
    w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hdiff : DifferentiableOn ℝ
      (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (Ioo (0 : ℝ) w.supportRadius) := by
    intro r hr
    exact (ground_potential_hasDerivAt_deriv_interior hu hN ha w theta hr.1
      (Or.inr hr.2)).differentiableAt.differentiableWithinAt
  have hcont := solution_potential_deriv_continuousAt
    hu.isSolution hu.isAdmissible hN ha w theta hR
  have hpositive : Ioi (0 : ℝ) ∈ 𝓝[<] w.supportRadius :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hR)
  have hbelow : Iio w.supportRadius ∈ 𝓝[<] w.supportRadius := self_mem_nhdsWithin
  have hnear : Ioo (0 : ℝ) w.supportRadius ∈ 𝓝[<] w.supportRadius := by
    filter_upwards [hpositive, hbelow] with r hr0 hrR
    exact ⟨hr0, hrR⟩
  have hraw := hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont.continuousWithinAt hnear
    (original_ground_second_deriv_left_tendsto hu hp hN ha w theta)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply HasFDerivWithinAt.of_isLittleOTVS
  exact hraw.hasFDerivWithinAt.isLittleOTVS.congr_left fun s => by
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]


theorem original_ground_deriv_hasDerivWithinAt_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : WeakRadialWitness u) (theta : UnitSphere params.N) :
    HasDerivWithinAt (deriv (fun r : ℝ => potential params u (r • theta.1)))
      (-((params.N : ℝ) - 1) / w.supportRadius *
        deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius)
      (Ici w.supportRadius) w.supportRadius := by
  have hR : 0 < w.supportRadius :=
    w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hdiff : DifferentiableOn ℝ
      (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (Ioi w.supportRadius) := by
    intro r hr
    exact (original_ground_hasDerivAt_deriv_exterior hu hp hN ha w theta hr).differentiableAt.differentiableWithinAt
  have hcont := solution_potential_deriv_continuousAt
    hu.isSolution hu.isAdmissible hN ha w theta hR
  have hraw := hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont.continuousWithinAt
    (show Ioi w.supportRadius ∈ 𝓝[>] w.supportRadius from self_mem_nhdsWithin)
    (original_ground_second_deriv_right_tendsto hu hp hN ha w theta)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply HasFDerivWithinAt.of_isLittleOTVS
  exact hraw.hasFDerivWithinAt.isLittleOTVS.congr_left fun s => by
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.NewtonRepresentation
open TfcTf000.NewtonRadial TfcTf000.NewtonDifferentiation TfcTf000.NewtonConvolution
open TfcTf000.NewtonInterior TfcTf000.NewtonCompact TfcTf000.NewtonCenter TfcTf000.NewtonCenterSecond
open TfcTf000.NewtonKernelSpaces

def matchedNewtonRay {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  originalEulerianPotentialJet (params := params) w eta theta.1 (r • theta.1)

def matchedNewtonInnerTrace {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) : ℝ :=
  profileRadiusLogJet params.N params.alpha params.p
      (interiorProfile (params := params) w) eta theta.1 *
      deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius +
    params.p * (jumpValue params.p params.q) ^ params.p * w.supportRadius *
      deriv (perturbationNewtonRay (params := params) w eta theta) 1 -
    profileRadiusLogJet params.N params.alpha params.p
      (interiorProfile (params := params) w) eta theta.1 * w.supportRadius *
      (-((params.N : ℝ) - 1) / w.supportRadius *
        deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius -
        (jumpValue params.p params.q) ^ params.p)

def matchedNewtonOuterTrace {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) : ℝ :=
  profileRadiusLogJet params.N params.alpha params.p
      (interiorProfile (params := params) w) eta theta.1 *
      deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius +
    params.p * (jumpValue params.p params.q) ^ params.p * w.supportRadius *
      deriv (perturbationNewtonRay (params := params) w eta theta) 1 -
    profileRadiusLogJet params.N params.alpha params.p
      (interiorProfile (params := params) w) eta theta.1 * w.supportRadius *
      (-((params.N : ℝ) - 1) / w.supportRadius *
        deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius)

theorem original_eulerian_eq_matchedNewtonRay {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (x : Space params.N) :
    originalEulerianPotentialJet (params := params) w eta theta.1 x =
      matchedNewtonRay (params := params) w eta theta ‖x‖ := by
  let R : ℝ := w.supportRadius
  let W : Profile params.N := interiorProfile (params := params) w
  let A : Profile params.N := bareDirectionKernel params.N 2 params.p W eta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  by_cases hx : x = 0
  · subst x
    simp only [matchedNewtonRay, norm_zero, zero_smul]
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hn : ‖‖x‖ • theta.1‖ = ‖x‖ := norm_positive_smul_sphere theta hx0
    have hy : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hx0)
    have hV : potential params u x = potential params u (‖x‖ • theta.1) := by
      rw [TfcTf000.NewtonOriginal.solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
        TfcTf000.NewtonOriginal.solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hy, hn]
    have hRx : R⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hR.ne') hx
    have hRy : R⁻¹ • (‖x‖ • theta.1) ≠ 0 := smul_ne_zero (inv_ne_zero hR.ne') hy
    have hscaledNorm : ‖R⁻¹ • x‖ = ‖R⁻¹ • (‖x‖ • theta.1)‖ := by
      rw [norm_smul, norm_smul, hn]
    have hAx := original_directionKernel_eq_radialPotential w hu hp hN hEta hRad theta hRx
    have hAy := original_directionKernel_eq_radialPotential w hu hp hN hEta hRad theta hRy
    have hC : 0 < rieszConstant params.N 2 :=
      rieszConstant_pos (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast (by omega : 2 < params.N))
    have hA : A (R⁻¹ • x) = A (R⁻¹ • (‖x‖ • theta.1)) := by
      change rieszConstant params.N 2 * A (R⁻¹ • x) = _ at hAx
      change rieszConstant params.N 2 * A (R⁻¹ • (‖x‖ • theta.1)) = _ at hAy
      rw [hscaledNorm] at hAx
      have heq : rieszConstant params.N 2 * A (R⁻¹ • x) =
          rieszConstant params.N 2 * A (R⁻¹ • (‖x‖ • theta.1)) := hAx.trans hAy.symm
      nlinarith
    have hDx := original_potential_dilation_deriv_eq w hu hN ha theta x
    have hDy := original_potential_dilation_deriv_eq w hu hN ha theta (‖x‖ • theta.1)
    rw [hn] at hDy
    have hD : deriv (fun s : ℝ => potential params u (s • x)) 1 =
        deriv (fun s : ℝ => potential params u (s • (‖x‖ • theta.1))) 1 :=
      hDx.trans hDy.symm
    change originalEulerianPotentialJet (params := params) w eta theta.1 x =
      originalEulerianPotentialJet (params := params) w eta theta.1 (‖x‖ • theta.1)
    dsimp only [originalEulerianPotentialJet]
    change 2 * profileRadiusLogJet params.N params.alpha params.p W eta theta.1 *
        potential params u x + rieszConstant params.N 2 *
        (jumpValue params.p params.q) ^ params.p * R ^ 2 * params.p * A (R⁻¹ • x) -
        profileRadiusLogJet params.N params.alpha params.p W eta theta.1 *
          deriv (fun s : ℝ => potential params u (s • x)) 1 = _
    rw [hV, hA, hD]

theorem original_matchedNewtonRay_expression {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 ≤ r) :
    matchedNewtonRay (params := params) w eta theta r =
      2 * profileRadiusLogJet params.N params.alpha params.p
          (interiorProfile (params := params) w) eta theta.1 *
          potential params u (r • theta.1) +
        params.p * (jumpValue params.p params.q) ^ params.p * w.supportRadius ^ 2 *
          perturbationNewtonRay (params := params) w eta theta (r / w.supportRadius) -
        profileRadiusLogJet params.N params.alpha params.p
          (interiorProfile (params := params) w) eta theta.1 * r *
          deriv (fun s : ℝ => potential params u (s • theta.1)) r := by
  let R : ℝ := w.supportRadius
  let W : Profile params.N := interiorProfile (params := params) w
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p W eta theta.1
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let A : Profile params.N := bareDirectionKernel params.N 2 params.p W eta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hn : ‖r • theta.1‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, htheta, mul_one]
  have hD := original_potential_dilation_deriv_eq w hu hN ha theta (r • theta.1)
  rw [hn] at hD
  have hscale : R⁻¹ • (r • theta.1) = (r / R) • theta.1 := by
    rw [smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hShape := original_directionKernel_eq_densityPotential w hu hp hN hEta
    ((r / R) • theta.1)
  change rieszConstant params.N 2 * A ((r / R) • theta.1) = P (r / R) at hShape
  have hTerm : rieszConstant params.N 2 * (jumpValue params.p params.q) ^ params.p *
      R ^ 2 * params.p * A ((r / R) • theta.1) =
      params.p * (jumpValue params.p params.q) ^ params.p * R ^ 2 * P (r / R) := by
    calc
      _ = (params.p * (jumpValue params.p params.q) ^ params.p * R ^ 2) *
          (rieszConstant params.N 2 * A ((r / R) • theta.1)) := by ring
      _ = _ := by rw [hShape]
  change 2 * d * potential params u (r • theta.1) +
      rieszConstant params.N 2 * (jumpValue params.p params.q) ^ params.p * R ^ 2 * params.p *
        A (R⁻¹ • (r • theta.1)) -
      d * deriv (fun s : ℝ => potential params u (s • (r • theta.1))) 1 = _
  rw [hscale, hTerm, hD]
  ring

theorem original_matchedNewtonRay_continuous {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (theta : UnitSphere params.N) :
    Continuous (matchedNewtonRay (params := params) w eta theta) := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hRay : Continuous (fun r : ℝ => r • theta.1) :=
    continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => theta.1))
  exact (originalEulerianPotentialJet_continuous w hu hp hN ha hEta htheta).comp hRay

theorem original_matchedNewtonRay_hasDerivWithinAt_left {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) :
    HasDerivWithinAt (matchedNewtonRay (params := params) w eta theta)
      (matchedNewtonInnerTrace (params := params) w eta theta)
      (Iic w.supportRadius) w.supportRadius := by
  let R : ℝ := w.supportRadius
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let C : ℝ := params.p * (jumpValue params.p params.q) ^ params.p * R ^ 2
  let b : ℝ := -((params.N : ℝ) - 1) / R * deriv V R - (jumpValue params.p params.q) ^ params.p
  let E : ℝ → ℝ := fun s => 2 * d * V s + C * P (s / R) - d * s * deriv V s
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hVraw := solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hR
  have hV : HasDerivAt V (deriv V R) R := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hVraw.congr_deriv hVraw.deriv.symm).hasFDerivAt.isLittleOTVS
  have hPraw := original_perturbationNewtonRay_hasDerivAt w hu hp hN hEta hRad theta zero_lt_one
  have hP : HasDerivAt P (deriv P 1) 1 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hPraw.congr_deriv hPraw.deriv.symm).hasFDerivAt.isLittleOTVS
  have hScale : HasDerivAt (fun s : ℝ => s / R) R⁻¹ R := by
    have hraw := (hasDerivAt_id R).div_const R
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hraw.congr_deriv (by simp only [one_div])).hasFDerivAt.isLittleOTVS
  have hComp := hP.comp_of_eq (h := fun s : ℝ => s / R) R hScale
    (by simp only [div_self hR.ne'])
  have hVp : HasDerivWithinAt (deriv V) b (Iic R) R :=
    original_ground_deriv_hasDerivWithinAt_left hu hp hN ha w theta
  have hraw := ((hV.hasDerivWithinAt.const_mul (2 * d)).add
    (hComp.hasDerivWithinAt.const_mul C)).sub
    (((hasDerivAt_id R).hasDerivWithinAt.mul hVp).const_mul d)
  have hCoef : 2 * d * deriv V R + C * (deriv P 1 * R⁻¹) -
      d * (1 * deriv V R + R * b) = matchedNewtonInnerTrace (params := params) w eta theta := by
    dsimp only [matchedNewtonInnerTrace, C, b, d, R, V, P]
    field_simp [hR.ne']
    <;> ring
  have hE : HasDerivWithinAt E (matchedNewtonInnerTrace (params := params) w eta theta)
      (Iic R) R := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    apply HasFDerivWithinAt.of_isLittleOTVS
    exact (hraw.congr_deriv hCoef).hasFDerivWithinAt.isLittleOTVS.congr_left fun s => by
      simp only [E, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_def]
      ring
  have heq : matchedNewtonRay (params := params) w eta theta =ᶠ[𝓝[Iic R] R] E := by
    have hPos : ∀ᶠ s : ℝ in 𝓝[Iic R] R, 0 < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hR)
    filter_upwards [hPos] with s hs
    exact original_matchedNewtonRay_expression w hu hp hN ha hEta theta hs.le
  have hValue : matchedNewtonRay (params := params) w eta theta R = E R :=
    original_matchedNewtonRay_expression w hu hp hN ha hEta theta hR.le
  have hTransport := hE.congr_of_eventuallyEq heq hValue
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact HasFDerivWithinAt.of_isLittleOTVS hTransport.hasFDerivWithinAt.isLittleOTVS

theorem original_matchedNewtonRay_hasDerivWithinAt_right {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) :
    HasDerivWithinAt (matchedNewtonRay (params := params) w eta theta)
      (matchedNewtonOuterTrace (params := params) w eta theta)
      (Ici w.supportRadius) w.supportRadius := by
  let R : ℝ := w.supportRadius
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let C : ℝ := params.p * (jumpValue params.p params.q) ^ params.p * R ^ 2
  let b : ℝ := -((params.N : ℝ) - 1) / R * deriv V R
  let E : ℝ → ℝ := fun s => 2 * d * V s + C * P (s / R) - d * s * deriv V s
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hVraw := solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hR
  have hV : HasDerivAt V (deriv V R) R := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hVraw.congr_deriv hVraw.deriv.symm).hasFDerivAt.isLittleOTVS
  have hPraw := original_perturbationNewtonRay_hasDerivAt w hu hp hN hEta hRad theta zero_lt_one
  have hP : HasDerivAt P (deriv P 1) 1 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hPraw.congr_deriv hPraw.deriv.symm).hasFDerivAt.isLittleOTVS
  have hScale : HasDerivAt (fun s : ℝ => s / R) R⁻¹ R := by
    have hraw := (hasDerivAt_id R).div_const R
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      (hraw.congr_deriv (by simp only [one_div])).hasFDerivAt.isLittleOTVS
  have hComp := hP.comp_of_eq (h := fun s : ℝ => s / R) R hScale
    (by simp only [div_self hR.ne'])
  have hVp : HasDerivWithinAt (deriv V) b (Ici R) R :=
    original_ground_deriv_hasDerivWithinAt_right hu hp hN ha w theta
  have hraw := ((hV.hasDerivWithinAt.const_mul (2 * d)).add
    (hComp.hasDerivWithinAt.const_mul C)).sub
    (((hasDerivAt_id R).hasDerivWithinAt.mul hVp).const_mul d)
  have hCoef : 2 * d * deriv V R + C * (deriv P 1 * R⁻¹) -
      d * (1 * deriv V R + R * b) = matchedNewtonOuterTrace (params := params) w eta theta := by
    dsimp only [matchedNewtonOuterTrace, C, b, d, R, V, P]
    field_simp [hR.ne']
    <;> ring
  have hE : HasDerivWithinAt E (matchedNewtonOuterTrace (params := params) w eta theta)
      (Ici R) R := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    apply HasFDerivWithinAt.of_isLittleOTVS
    exact (hraw.congr_deriv hCoef).hasFDerivWithinAt.isLittleOTVS.congr_left fun s => by
      simp only [E, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_def]
      ring
  have heq : matchedNewtonRay (params := params) w eta theta =ᶠ[𝓝[Ici R] R] E := by
    have hPos : ∀ᶠ s : ℝ in 𝓝[Ici R] R, 0 < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hR)
    filter_upwards [hPos] with s hs
    exact original_matchedNewtonRay_expression w hu hp hN ha hEta theta hs.le
  have hValue : matchedNewtonRay (params := params) w eta theta R = E R :=
    original_matchedNewtonRay_expression w hu hp hN ha hEta theta hR.le
  have hTransport := hE.congr_of_eventuallyEq heq hValue
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact HasFDerivWithinAt.of_isLittleOTVS hTransport.hasFDerivWithinAt.isLittleOTVS

private theorem matchedNewtonTrace_jump {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N) (theta : UnitSphere params.N) :
    matchedNewtonOuterTrace (params := params) w eta theta -
        matchedNewtonInnerTrace (params := params) w eta theta =
      -profileRadiusLogJet params.N params.alpha params.p
          (interiorProfile (params := params) w) eta theta.1 * w.supportRadius *
        (jumpValue params.p params.q) ^ params.p := by
  dsimp only [matchedNewtonOuterTrace, matchedNewtonInnerTrace]
  ring

theorem original_matchedNewtonRay_normal_jump {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : eta theta.1 =
      matchedProfileDerivative (params := params) w eta theta.1 theta.1) :
    0 < -deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius ∧
      matchedNewtonOuterTrace (params := params) w eta theta -
          matchedNewtonInnerTrace (params := params) w eta theta =
        -(jumpValue params.p params.q) ^ params.p *
          matchedNewtonRay (params := params) w eta theta w.supportRadius /
          (-deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius) := by
  let R : ℝ := w.supportRadius
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hM : 0 < (params.N : ℝ) - 2 := by
    have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
    linarith
  have hLevel := ground_compact_level_pos hu w hp.le theta
  have hFlux := ground_compact_boundary_flux hu hN ha w hp.le theta
  have hOmega : 0 < -deriv V R := by
    rw [hFlux]
    have hPositive : 0 < ((params.N : ℝ) - 2) * compactLevel params / R :=
      div_pos (mul_pos hM hLevel) hR
    simpa only [neg_mul, neg_div, neg_neg, R] using hPositive
  refine ⟨hOmega, ?_⟩
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hNorm : ‖R • theta.1‖ = R := norm_positive_smul_sphere theta hR
  have hBoundary := original_matched_kernel_eulerian_boundary w hu hp ha htheta hZero hKernel
  have hD := original_potential_dilation_deriv_eq w hu hN ha theta (R • theta.1)
  rw [hNorm] at hD
  have hValue : matchedNewtonRay (params := params) w eta theta R = -d * R * deriv V R := by
    change originalEulerianPotentialJet (params := params) w eta theta.1 (R • theta.1) = _
    rw [hBoundary, hD]
    ring
  rw [matchedNewtonTrace_jump, hValue]
  change -d * R * (jumpValue params.p params.q) ^ params.p =
    -(jumpValue params.p params.q) ^ params.p * (-d * R * deriv V R) / (-deriv V R)
  have hNonzero : deriv V R ≠ 0 := neg_ne_zero.mp hOmega.ne'
  field_simp [hNonzero]
  <;> ring

private theorem original_potential_exterior_logderiv {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) {r : ℝ} (hr : w.supportRadius ≤ r) :
    deriv (fun s : ℝ => potential params u (s • theta.1)) r =
      -((params.N : ℝ) - 2) / r * potential params u (r • theta.1) := by
  let R : ℝ := w.supportRadius
  let m : ℝ := (params.N : ℝ) - 2
  let V : ℝ → ℝ := fun s => potential params u (s • theta.1)
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hr0 : 0 < r := hR.trans_le hr
  change deriv V r = -m / r * V r
  by_cases hEq : r = R
  · subst r
    have hValue : V R = compactLevel params := (ground_compact_boundary hu w hp.le theta).2
    have hFlux : deriv V R = -m * compactLevel params / R :=
      ground_compact_boundary_flux hu hN ha w hp.le theta
    rw [hFlux, hValue]
    ring
  · have hrStrict : R < r := lt_of_le_of_ne hr (Ne.symm hEq)
    have hRatioRaw := (hasDerivAt_const r R).div (hasDerivAt_id r) hr0.ne'
    have hRatio : HasDerivAt (fun s : ℝ => R / s) (-R / r ^ 2) r := by
      have hRatioCoefficient : (0 * id r - R * 1) / (id r) ^ 2 = -R / r ^ 2 := by
        simp only [id_def, zero_mul, mul_one, zero_sub]
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      exact (hRatioRaw.congr_deriv hRatioCoefficient).hasFDerivAt.isLittleOTVS.congr_left
        fun s => by rfl
    have hRaw := (hRatio.rpow_const (p := m) (Or.inl (div_pos hR hr0).ne')).const_mul
      (compactLevel params)
    have hValue : V r = compactLevel params * (R / r) ^ m :=
      ground_compact_exterior hu hN ha w hp.le theta hr
    have hPower : (R / r) ^ m = (R / r) ^ (m - 1) * (R / r) := by
      have h := Real.rpow_add (div_pos hR hr0) (m - 1) (1 : ℝ)
      rw [sub_add_cancel, Real.rpow_one] at h
      exact h
    have hCoefficient : compactLevel params *
        (-R / r ^ 2 * m * (R / r) ^ (m - 1)) = -m / r * V r := by
      rw [hValue, hPower]
      field_simp [hr0.ne']
      <;> ring
    have hExpanded : HasDerivAt (fun s : ℝ => compactLevel params * (R / s) ^ m)
        (-m / r * V r) r := by
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
        simp only [Pi.mul_apply, Function.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_def]
    have heq : V =ᶠ[𝓝 r] (fun s : ℝ => compactLevel params * (R / s) ^ m) := by
      filter_upwards [Ioi_mem_nhds hrStrict] with s hs
      exact ground_compact_exterior hu hN ha w hp.le theta (mem_Ioi.mp hs).le
    exact (hExpanded.congr_of_eventuallyEq heq).deriv

theorem original_matchedNewtonRay_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N)
    {r : ℝ} (hr : w.supportRadius ≤ r) :
    matchedNewtonRay (params := params) w eta theta r =
      matchedNewtonRay (params := params) w eta theta w.supportRadius *
        (w.supportRadius / r) ^ ((params.N : ℝ) - 2) := by
  let R : ℝ := w.supportRadius
  let m : ℝ := (params.N : ℝ) - 2
  let V : ℝ → ℝ := fun s => potential params u (s • theta.1)
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let C : ℝ := params.p * (jumpValue params.p params.q) ^ params.p * R ^ 2
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hr0 : 0 < r := hR.trans_le hr
  have hRatio : 1 ≤ r / R := (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hr)
  have hV : V r = compactLevel params * (R / r) ^ m :=
    ground_compact_exterior hu hN ha w hp.le theta hr
  have hV0 : V R = compactLevel params := (ground_compact_boundary hu w hp.le theta).2
  have hD : deriv V r = -m / r * V r :=
    original_potential_exterior_logderiv w hu hp hN ha theta hr
  have hD0 : deriv V R = -m / R * V R :=
    original_potential_exterior_logderiv w hu hp hN ha theta (le_refl w.supportRadius)
  have hPr0 : P (r / R) =
      radialMass params.N (radialPerturbationDensity (params := params) w eta theta) 1 / m *
        (r / R) ^ (2 - (params.N : ℝ)) :=
    original_perturbationNewtonRay_exterior w hu hp hN hEta hRad theta hRatio
  have hP1 : P 1 =
      radialMass params.N (radialPerturbationDensity (params := params) w eta theta) 1 / m := by
    have h := original_perturbationNewtonRay_exterior w hu hp hN hEta hRad theta
      (le_refl (1 : ℝ))
    simpa only [P, m, Real.one_rpow, mul_one] using h
  have hExponent : (2 : ℝ) - (params.N : ℝ) = -m := by dsimp only [m]; ring
  have hPower : (r / R) ^ (2 - (params.N : ℝ)) = (R / r) ^ m := by
    rw [hExponent, Real.rpow_neg_eq_inv_rpow, inv_div]
  have hPr : P (r / R) = P 1 * (R / r) ^ m := by rw [hPr0, hPower, hP1]
  have hExpression : matchedNewtonRay (params := params) w eta theta r =
      2 * d * V r + C * P (r / R) - d * r * deriv V r :=
    original_matchedNewtonRay_expression w hu hp hN ha hEta theta hr0.le
  have hExpression0 : matchedNewtonRay (params := params) w eta theta R =
      2 * d * V R + C * P 1 - d * R * deriv V R := by
    have h := original_matchedNewtonRay_expression w hu hp hN ha hEta theta hR.le
    change matchedNewtonRay (params := params) w eta theta R =
      2 * d * V R + C * P (R / R) - d * R * deriv V R at h
    simpa only [div_self hR.ne'] using h
  change matchedNewtonRay (params := params) w eta theta r =
    matchedNewtonRay (params := params) w eta theta R * (R / r) ^ m
  rw [hExpression, hExpression0, hD, hD0, hPr, hV, hV0]
  field_simp [hR.ne', hr0.ne']
  <;> ring

theorem original_matchedNewtonRay_exterior_hasDerivAt {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N)
    {r : ℝ} (hr : w.supportRadius < r) :
    HasDerivAt (matchedNewtonRay (params := params) w eta theta)
      (-((params.N : ℝ) - 2) / r * matchedNewtonRay (params := params) w eta theta r) r := by
  let R : ℝ := w.supportRadius
  let m : ℝ := (params.N : ℝ) - 2
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hr0 : 0 < r := hR.trans hr
  have hRatioRaw := (hasDerivAt_const r R).div (hasDerivAt_id r) hr0.ne'
  have hRatio : HasDerivAt (fun s : ℝ => R / s) (-R / r ^ 2) r := by
    have hRatioCoefficient : (0 * id r - R * 1) / (id r) ^ 2 = -R / r ^ 2 := by
      simp only [id_def, zero_mul, mul_one, zero_sub]
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRatioRaw.congr_deriv hRatioCoefficient).hasFDerivAt.isLittleOTVS.congr_left
      fun s => by rfl
  have hRaw := (hRatio.rpow_const (p := m) (Or.inl (div_pos hR hr0).ne')).const_mul (Z R)
  have hValue : Z r = Z R * (R / r) ^ m :=
    original_matchedNewtonRay_exterior w hu hp hN ha hEta hRad theta hr.le
  have hPower : (R / r) ^ m = (R / r) ^ (m - 1) * (R / r) := by
    have h := Real.rpow_add (div_pos hR hr0) (m - 1) (1 : ℝ)
    rw [sub_add_cancel, Real.rpow_one] at h
    exact h
  have hCoefficient : Z R * (-R / r ^ 2 * m * (R / r) ^ (m - 1)) =
      -m / r * Z r := by
    rw [hValue, hPower]
    field_simp [hr0.ne']
    <;> ring
  have hExpanded : HasDerivAt (fun s : ℝ => Z R * (R / s) ^ m) (-m / r * Z r) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [Pi.mul_apply, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_def]
  have heq : Z =ᶠ[𝓝 r] (fun s : ℝ => Z R * (R / s) ^ m) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact original_matchedNewtonRay_exterior w hu hp hN ha hEta hRad theta (mem_Ioi.mp hs).le
  exact hExpanded.congr_of_eventuallyEq heq

theorem original_matchedNewtonRay_tendsto_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) :
    Tendsto (matchedNewtonRay (params := params) w eta theta) atTop (𝓝 0) := by
  let R : ℝ := w.supportRadius
  let m : ℝ := (params.N : ℝ) - 2
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let A : ℝ := Z R * R ^ m
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hM : 0 < m := by
    have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
    dsimp only [m]
    linarith
  have hLimit : Tendsto (fun r : ℝ => A * r ^ (-m)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hM).const_mul A
  have heq : (fun r : ℝ => A * r ^ (-m)) =ᶠ[atTop] Z := by
    filter_upwards [eventually_gt_atTop R] with r hr
    have hr0 : 0 < r := hR.trans hr
    have hValue : Z r = Z R * (R / r) ^ m :=
      original_matchedNewtonRay_exterior w hu hp hN ha hEta hRad theta hr.le
    rw [hValue, Real.div_rpow hR.le hr0.le, Real.rpow_neg hr0.le]
    dsimp only [A]
    ring
  exact Tendsto.congr' heq hLimit

theorem original_matchedNewtonRay_hasDerivAt_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0) :
    HasDerivAt (matchedNewtonRay (params := params) w eta theta) 0 0 := by
  let R : ℝ := w.supportRadius
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let Q : ℝ → ℝ := evenProfile P
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let C : ℝ := params.p * (jumpValue params.p params.q) ^ params.p * R ^ 2
  let E : ℝ → ℝ := fun r => 2 * d * V r + C * Q (r / R) - d * r * deriv V r
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hV : HasDerivAt V 0 0 :=
    solution_potential_hasDerivAt_zero hu.isSolution hu.isAdmissible hN ha w theta.1
  have hVz : deriv V 0 = 0 :=
    solution_potential_deriv_zero hu.isSolution hu.isAdmissible hN ha w theta.1
  obtain ⟨ell, hEll, hTrace, hVp⟩ := ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
  have hQ : HasDerivAt Q 0 0 :=
    (original_perturbationNewtonRay_even_contDiffTwo w hu hp hN hEta hRad theta hZero).2.1
  have hScale : HasDerivAt (fun r : ℝ => r / R) R⁻¹ 0 := by
    have hRaw := (hasDerivAt_id (0 : ℝ)).div_const R
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hScaleCoefficient : (1 : ℝ) / R = R⁻¹ := by simp only [one_div]
    exact (hRaw.congr_deriv hScaleCoefficient).hasFDerivAt.isLittleOTVS.congr_left
      fun r => by rfl
  have hComp := hQ.comp_of_eq (h := fun r : ℝ => r / R) 0 hScale (by simp only [zero_div])
  have hRaw := ((hV.const_mul (2 * d)).add (hComp.const_mul C)).sub
    (((hasDerivAt_id (0 : ℝ)).mul hVp).const_mul d)
  have hCoefficient : 2 * d * 0 + C * (0 * R⁻¹) -
      d * (1 * deriv V 0 + 0 * (-ell / (params.N : ℝ))) = 0 := by
    rw [hVz]
    ring
  have hE : HasDerivAt E 0 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun r => by
      simp only [E, Q, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, id_def]
      <;> ring
  have hOn : ∀ r ∈ Ici (0 : ℝ), Z r = E r := by
    intro r hr
    have hr0 : 0 ≤ r := mem_Ici.mp hr
    have hRatio : 0 ≤ r / R := div_nonneg hr0 hR.le
    have hExpression : Z r = 2 * d * V r + C * P (r / R) - d * r * deriv V r :=
      original_matchedNewtonRay_expression w hu hp hN ha hEta theta hr0
    rw [hExpression]
    dsimp only [E, Q]
    rw [evenProfile_of_nonneg P hRatio]
  have hRight : HasDerivWithinAt Z 0 (Ici (0 : ℝ)) 0 :=
    hE.hasDerivWithinAt.congr_of_mem hOn (show (0 : ℝ) ∈ Ici (0 : ℝ) from
      (show (0 : ℝ) ≤ 0 from le_rfl))
  have hEven : ∀ r : ℝ, Z (-r) = Z r := by
    intro r
    have hn : ‖(-r) • theta.1‖ = ‖r • theta.1‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_neg]
    have hx := original_eulerian_eq_matchedNewtonRay w hu hp hN ha hEta hRad theta
      ((-r) • theta.1)
    have hy := original_eulerian_eq_matchedNewtonRay w hu hp hN ha hEta hRad theta
      (r • theta.1)
    change Z (-r) = Z ‖(-r) • theta.1‖ at hx
    change Z r = Z ‖r • theta.1‖ at hy
    exact hx.trans ((congrArg Z hn).trans hy.symm)
  have hNeg : HasDerivAt (fun r : ℝ => -r) (-1) 0 := by
    have hRawNeg := (hasDerivAt_id (0 : ℝ)).neg
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact hRawNeg.hasFDerivAt.isLittleOTVS.congr_left fun r => by
      simp only [Pi.neg_apply, id_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hMaps : MapsTo (fun r : ℝ => -r) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := by
    intro r hr
    exact neg_nonneg.mpr (mem_Iic.mp hr)
  have hReflected := hRight.comp_of_eq (h := fun r : ℝ => -r) 0
    hNeg.hasDerivWithinAt hMaps (by simp only [neg_zero])
  have hReflectedCoefficient : (0 : ℝ) * (-1) = 0 := by simp only [zero_mul]
  have hLeft : HasDerivWithinAt Z 0 (Iic (0 : ℝ)) 0 := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    apply HasFDerivWithinAt.of_isLittleOTVS
    exact (hReflected.congr_deriv hReflectedCoefficient).hasFDerivWithinAt.isLittleOTVS.congr_left
      fun r => by
        simp only [Function.comp_apply, neg_zero, hEven,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hUnion : Ici (0 : ℝ) ∪ Iic (0 : ℝ) = (univ : Set ℝ) := by
    ext r
    constructor
    · intro _
      exact mem_univ r
    · intro _
      rcases le_total (0 : ℝ) r with hr | hr
      · exact Or.inl hr
      · exact Or.inr hr
  apply (hRight.union hLeft).hasDerivAt
  rw [hUnion]
  exact univ_mem

end TfcTf000.Pgt2NearNewton
end
end
