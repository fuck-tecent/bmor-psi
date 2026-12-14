import Conjectures.Tfc.Tf004.EndpointProfile
import Conjectures.Tfc.Tf010.AlphaZeroBallFinitePart
import Conjectures.Tfc.Tf010.NewtonCenterSecond
import Conjectures.Tfc.Tf010.Pgt2NearNewtonGroundProfile
import Conjectures.Tfc.Tf010.Pgt2NearNewtonTrialInverse
import Conjectures.Tfc.Tf010.Pgt2NearNewtonTrialTestJet
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.NewtonRepresentation
open TfcTf000.Endpoint (unitBall)
def euclideanSphereMeasure (N : ℕ) (R : ℝ) : Measure (Space N) :=
  ENNReal.ofReal (R ^ (N - 1)) •
    Measure.map (fun theta : UnitSphere N => R • theta.1) (angularMeasure N)

def radialDilationIntegrand (N : ℕ) (q qdot : ℝ → ℝ)
    (phi : Space N → ℝ) (R : ℝ) (y : Space N) : ℝ :=
  q ‖y‖ * ((N : ℝ) * phi (R • y) + (fderiv ℝ phi (R • y)) (R • y)) +
    ‖y‖ * qdot ‖y‖ * phi (R • y)

def radialRayPrimitive (N : ℕ) (q : ℝ → ℝ)
    (phi : Space N → ℝ) (R : ℝ) (theta : UnitSphere N) (s : ℝ) : ℝ :=
  s ^ N * q s * phi (R • (s • theta.1))

theorem euclideanSphereMeasure_testIntegral {N : ℕ} {R : ℝ}
    (hR : 0 < R) {phi : Space N → ℝ} (hphi : Continuous phi) :
    Integrable phi (euclideanSphereMeasure N R) ∧
      (∫ x, phi x ∂euclideanSphereMeasure N R) =
        R ^ (N - 1) * ∫ theta : UnitSphere N, phi (R • theta.1) ∂angularMeasure N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : IsFiniteMeasure (angularMeasure N) := by unfold angularMeasure; infer_instance
  have hmap : Continuous (fun theta : UnitSphere N => R • theta.1) :=
    (continuous_const_smul (T := Space N) R).comp continuous_subtype_val
  have hangular : Integrable (fun theta : UnitSphere N => phi (R • theta.1))
      (angularMeasure N) :=
    (hphi.comp hmap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : Integrable phi
      (Measure.map (fun theta : UnitSphere N => R • theta.1) (angularMeasure N)) :=
    (integrable_map_measure hphi.aestronglyMeasurable hmap.measurable.aemeasurable).mpr hangular
  constructor
  · exact hI.smul_measure ENNReal.ofReal_ne_top
  · unfold euclideanSphereMeasure
    rw [integral_smul_measure,
      integral_map_of_stronglyMeasurable hmap.measurable hphi.stronglyMeasurable,
      ENNReal.toReal_ofReal (pow_nonneg hR.le (N - 1))]
    rfl

theorem radialDilationRows_integrable {N : ℕ} {q qdot : ℝ → ℝ}
    (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (hqdot : ContinuousOn qdot (Icc (0 : ℝ) 1))
    {phi : Space N → ℝ} (hphi : ContDiff ℝ 1 phi) (R : ℝ) :
    IntegrableOn (fun y : Space N => q ‖y‖ *
      ((N : ℝ) * phi (R • y) + (fderiv ℝ phi (R • y)) (R • y)))
      (unitBall N) (lebesgue N) ∧
    IntegrableOn (fun y : Space N => ‖y‖ * qdot ‖y‖ * phi (R • y))
      (unitBall N) (lebesgue N) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  let K : Set (Space N) := Metric.closedBall 0 1
  have hnormMap : MapsTo (fun y : Space N => ‖y‖) K (Icc (0 : ℝ) 1) := by
    intro y hy
    refine ⟨norm_nonneg _, ?_⟩
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hy
  have hqc : ContinuousOn (fun y : Space N => q ‖y‖) K :=
    hq.comp continuous_norm.continuousOn hnormMap
  have hdc : ContinuousOn (fun y : Space N => qdot ‖y‖) K :=
    hqdot.comp continuous_norm.continuousOn hnormMap
  have hRmap : Continuous (fun y : Space N => R • y) :=
    continuous_const_smul (T := Space N) R
  have hpc : Continuous (fun y : Space N => phi (R • y)) := hphi.continuous.comp hRmap
  have hgc : Continuous (fun y : Space N => (fderiv ℝ phi (R • y)) (R • y)) :=
    ((hphi.continuous_fderiv one_ne_zero).comp hRmap).clm_apply hRmap
  have hA : ContinuousOn (fun y : Space N => q ‖y‖ *
      ((N : ℝ) * phi (R • y) + (fderiv ℝ phi (R • y)) (R • y))) K :=
    hqc.mul ((continuous_const.mul hpc).add hgc).continuousOn
  have hC : ContinuousOn (fun y : Space N => ‖y‖ * qdot ‖y‖ * phi (R • y)) K :=
    (continuous_norm.continuousOn.mul hdc).mul hpc.continuousOn
  have hsub : unitBall N ⊆ K := Metric.ball_subset_closedBall
  exact ⟨(hA.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub,
    (hC.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub⟩

private theorem radialRayPrimitive_hasDerivAt {N : ℕ} (hN : 1 ≤ N)
    {q qdot : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hq : HasDerivAt q (qdot s) s)
    {phi : Space N → ℝ} (hphi : ContDiff ℝ 1 phi)
    (R : ℝ) (theta : UnitSphere N) :
    HasDerivAt (radialRayPrimitive N q phi R theta)
      (s ^ (N - 1) * radialDilationIntegrand N q qdot phi R (s • theta.1)) s := by
  have hnorm : ‖s • theta.1‖ = s := norm_positive_smul_sphere theta hs
  have hcomm (t : ℝ) : t • (R • theta.1) = R • (t • theta.1) := by
    rw [smul_smul, smul_smul, mul_comm]
  have hline : HasDerivAt (fun t : ℝ => t • (R • theta.1)) (R • theta.1) s := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const (R • theta.1)
  have hF := (hphi.differentiable_one (s • (R • theta.1))).hasFDerivAt
  have hphiD0 : HasDerivAt (fun t : ℝ => phi (t • (R • theta.1)))
      ((fderiv ℝ phi (s • (R • theta.1))) (R • theta.1)) s := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (hF.comp_hasDerivAt s hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun t => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [hcomm s] at hphiD0
  have hphiD : HasDerivAt (fun t : ℝ => phi (R • (t • theta.1)))
      ((fderiv ℝ phi (R • (s • theta.1))) (R • theta.1)) s :=
    hphiD0.congr_of_eventuallyEq (Eventually.of_forall (fun t => congrArg phi (hcomm t).symm))
  have hpow : s ^ N = s ^ (N - 1) * s := by
    calc
      s ^ N = s ^ ((N - 1) + 1) := congrArg (fun n : ℕ => s ^ n) (Nat.sub_add_cancel hN).symm
      _ = s ^ (N - 1) * s := pow_succ _ _
  have hEval : (fderiv ℝ phi (R • (s • theta.1))) (R • (s • theta.1)) =
      s * (fderiv ℝ phi (R • (s • theta.1))) (R • theta.1) := by
    let A : Space N →L[ℝ] ℝ := fderiv ℝ phi (R • (s • theta.1))
    change A (R • (s • theta.1)) = s * A (R • theta.1)
    rw [← hcomm s, map_smul, smul_eq_mul]
  change HasDerivAt (fun t : ℝ => t ^ N * q t * phi (R • (t • theta.1))) _ s
  have hd := (((hasDerivAt_id s).pow N).mul hq).mul hphiD
  apply hd.congr_deriv
  simp only [id_eq, Pi.pow_apply, Pi.mul_apply, mul_one]
  unfold radialDilationIntegrand
  rw [hnorm, hpow, hEval]
  ring

private theorem radialDilation_row_FTC {N : ℕ} (hN : 1 ≤ N)
    {q qdot : ℝ → ℝ} (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (hqdot : ContinuousOn qdot (Icc (0 : ℝ) 1))
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt q (qdot s) s)
    {phi : Space N → ℝ} (hphi : ContDiff ℝ 1 phi)
    (R : ℝ) (theta : UnitSphere N) :
    (∫ s in Ioi (0 : ℝ), s ^ (N - 1) *
      (unitBall N).indicator (radialDilationIntegrand N q qdot phi R) (s • theta.1)) =
      q 1 * phi (R • theta.1) := by
  let k : ℝ → ℝ := fun s => s ^ (N - 1) *
    radialDilationIntegrand N q qdot phi R (s • theta.1)
  have htNorm : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hn (s : ℝ) (hs : 0 ≤ s) : ‖s • theta.1‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs, htNorm, mul_one]
  have hpoint : Continuous (fun s : ℝ => R • (s • theta.1)) :=
    (continuous_const_smul (T := Space N) R).comp
      (show Continuous (fun s : ℝ => s • theta.1) from
        continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => theta.1)))
  have hpn : Continuous (fun s : ℝ => ‖s • theta.1‖) :=
    (continuous_id.smul continuous_const).norm
  have hmap : MapsTo (fun s : ℝ => ‖s • theta.1‖) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro s hs
    change ‖s • theta.1‖ ∈ Icc (0 : ℝ) 1
    rw [hn s hs.1]
    exact hs
  have hqc : ContinuousOn (fun s : ℝ => q ‖s • theta.1‖) (Icc (0 : ℝ) 1) :=
    hq.comp hpn.continuousOn hmap
  have hqdc : ContinuousOn (fun s : ℝ => qdot ‖s • theta.1‖) (Icc (0 : ℝ) 1) :=
    hqdot.comp hpn.continuousOn hmap
  have hpc : Continuous (fun s : ℝ => phi (R • (s • theta.1))) := hphi.continuous.comp hpoint
  have hgc : Continuous (fun s : ℝ =>
      (fderiv ℝ phi (R • (s • theta.1))) (R • (s • theta.1))) :=
    ((hphi.continuous_fderiv one_ne_zero).comp hpoint).clm_apply hpoint
  have hk : ContinuousOn k (Icc (0 : ℝ) 1) := by
    exact (continuous_id.pow (N - 1)).continuousOn.mul
      ((hqc.mul ((continuous_const.mul hpc).add hgc).continuousOn).add
        ((hpn.continuousOn.mul hqdc).mul hpc.continuousOn))
  have hH : ContinuousOn (radialRayPrimitive N q phi R theta) (Icc (0 : ℝ) 1) :=
    ((continuous_id.pow N).continuousOn.mul hq).mul hpc.continuousOn
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (radialRayPrimitive N q phi R theta) (k s) s := by
    intro s hs
    exact radialRayPrimitive_hasDerivAt hN hs.1 (hderiv s hs) hphi R theta
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) hH hd
    (hk.intervalIntegrable_of_Icc (show (0 : ℝ) ≤ 1 by norm_num))
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    integral_Ioc_eq_integral_Ioo] at hFTC
  have hN0 : N ≠ 0 := Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hval : (∫ s in Ioo (0 : ℝ) 1, k s) = q 1 * phi (R • theta.1) := by
    simpa only [radialRayPrimitive, one_pow, one_smul, zero_pow hN0, zero_mul,
      sub_zero, one_mul] using hFTC
  calc
    _ = ∫ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator k s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change s ^ (N - 1) * (unitBall N).indicator
        (radialDilationIntegrand N q qdot phi R) (s • theta.1) =
        (Ioo (0 : ℝ) 1).indicator k s
      have hs0 : 0 < s := Set.mem_Ioi.mp hs
      by_cases hs1 : s < 1
      · have hb : s • theta.1 ∈ unitBall N := by
          simpa only [unitBall, Metric.mem_ball, dist_zero_right, hn s hs0.le] using hs1
        rw [indicator_of_mem hb, indicator_of_mem (show s ∈ Ioo (0 : ℝ) 1 from ⟨hs0, hs1⟩)]
      · have hb : s • theta.1 ∉ unitBall N := by
          simpa only [unitBall, Metric.mem_ball, dist_zero_right, hn s hs0.le] using hs1
        have hi : s ∉ Ioo (0 : ℝ) 1 := fun h => hs1 h.2
        rw [indicator_of_notMem hb, indicator_of_notMem hi, mul_zero]
    _ = ∫ s in Ioo (0 : ℝ) 1, k s := by
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (show Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) from fun s hs => hs.1)]
    _ = _ := hval

theorem radialDilation_sphere_integrationByParts {N : ℕ} (hN : 1 ≤ N)
    {q qdot : ℝ → ℝ} (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (hqdot : ContinuousOn qdot (Icc (0 : ℝ) 1))
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt q (qdot s) s)
    {phi : Space N → ℝ} (hphi : ContDiff ℝ 1 phi) (R : ℝ) :
    (∫ y in unitBall N, radialDilationIntegrand N q qdot phi R y ∂lebesgue N) =
      q 1 * ∫ theta : UnitSphere N, phi (R • theta.1) ∂angularMeasure N := by
  have hrows := radialDilationRows_integrable hq hqdot hphi R
  have hbulk : IntegrableOn (radialDilationIntegrand N q qdot phi R)
      (unitBall N) (lebesgue N) := by
    convert hrows.1.add hrows.2 using 1 <;> rfl
  have hf : Integrable ((unitBall N).indicator (radialDilationIntegrand N q qdot phi R))
      (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff
      (f := radialDilationIntegrand N q qdot phi R) (μ := lebesgue N)
      measurableSet_ball).mpr hbulk
  calc
    _ = ∫ y, (unitBall N).indicator (radialDilationIntegrand N q qdot phi R) y ∂lebesgue N :=
      (integral_indicator measurableSet_ball).symm
    _ = ∫ theta : UnitSphere N,
        (∫ s in Ioi (0 : ℝ), s ^ (N - 1) *
          (unitBall N).indicator (radialDilationIntegrand N q qdot phi R) (s • theta.1))
        ∂angularMeasure N := TfcTf000.AlphaZero.integral_eq_angular_polar hN hf
    _ = ∫ theta : UnitSphere N, q 1 * phi (R • theta.1) ∂angularMeasure N :=
      integral_congr_ae (Eventually.of_forall (radialDilation_row_FTC hN hq hqdot hderiv hphi R))
    _ = _ := integral_const_mul _ _

theorem radialDilation_sphere_split {N : ℕ} (hN : 1 ≤ N)
    {q qdot : ℝ → ℝ} (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (hqdot : ContinuousOn qdot (Icc (0 : ℝ) 1))
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt q (qdot s) s)
    {phi : Space N → ℝ} (hphi : ContDiff ℝ 1 phi) (R : ℝ) :
    (∫ y in unitBall N, q ‖y‖ * ((N : ℝ) * phi (R • y) +
      (fderiv ℝ phi (R • y)) (R • y)) ∂lebesgue N) =
      q 1 * (∫ theta : UnitSphere N, phi (R • theta.1) ∂angularMeasure N) -
        ∫ y in unitBall N, ‖y‖ * qdot ‖y‖ * phi (R • y) ∂lebesgue N := by
  have hrows := radialDilationRows_integrable hq hqdot hphi R
  have hsum : (∫ y in unitBall N, radialDilationIntegrand N q qdot phi R y ∂lebesgue N) =
      (∫ y in unitBall N, q ‖y‖ * ((N : ℝ) * phi (R • y) +
        (fderiv ℝ phi (R • y)) (R • y)) ∂lebesgue N) +
      (∫ y in unitBall N, ‖y‖ * qdot ‖y‖ * phi (R • y) ∂lebesgue N) := by
    exact integral_add hrows.1 hrows.2
  have h := radialDilation_sphere_integrationByParts hN hq hqdot hderiv hphi R
  linarith

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation

def newtonInnerDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (theta : UnitSphere params.N) (s : ℝ) : ℝ :=
  trialDensity params.p params.q
      (potential params u ((w.supportRadius * s) • theta.1)) /
    (jumpValue params.p params.q) ^ params.p

def newtonInnerDensityDerivative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (theta : UnitSphere params.N) (s : ℝ) : ℝ :=
  w.supportRadius * deriv (trialDensity params.p params.q)
      (potential params u ((w.supportRadius * s) • theta.1)) *
    deriv (fun t : ℝ => potential params u (t • theta.1)) (w.supportRadius * s) /
      (jumpValue params.p params.q) ^ params.p

private theorem newtonRay_hasDerivAt_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun t : ℝ => potential params u (t • theta.1))
      (deriv (fun t : ℝ => potential params u (t • theta.1)) r) r := by
  rcases eq_or_lt_of_le hr with hzero | hrpos
  · have hr0 : r = 0 := hzero.symm
    subst r
    have hd := TfcTf000.NewtonCenter.solution_potential_hasDerivAt_zero
      hu.isSolution hu.isAdmissible hN ha w theta.1
    exact hd.congr_deriv hd.deriv.symm
  · have hd := TfcTf000.NewtonDifferentiation.ground_potential_hasDerivAt
      hu hN ha w theta hrpos
    exact hd.congr_deriv hd.deriv.symm

private theorem newtonRay_deriv_continuousAt_nonneg {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 ≤ r) :
    ContinuousAt (deriv (fun t : ℝ => potential params u (t • theta.1))) r := by
  rcases eq_or_lt_of_le hr with hzero | hrpos
  · have hr0 : r = 0 := hzero.symm
    subst r
    obtain ⟨L, hL, hlim, hd⟩ :=
      TfcTf000.NewtonCenterSecond.ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
    exact hd.continuousAt
  · exact TfcTf000.NewtonDifferentiation.solution_potential_deriv_continuousAt
      hu.isSolution hu.isAdmissible hN ha w theta hrpos

theorem newtonInnerDensity_continuousOn {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (theta : UnitSphere params.N) :
    ContinuousOn (newtonInnerDensity (params := params) w theta) (Icc (0 : ℝ) 1) := by
  intro s hs
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hx : ‖(w.supportRadius * s) • theta.1‖ ≤ w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR.le hs.1),
      htheta, mul_one]
    nlinarith [hs.2]
  have ht : boundaryNonlinearity params.p params.q (trialLower params.p params.q) <
      potential params u ((w.supportRadius * s) • theta.1) :=
    (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le
      (ground_potential_ge_level_closed w hu hp hx)
  have hline : Continuous (fun t : ℝ => (w.supportRadius * t) • theta.1) := by
    fun_prop
  have hV : ContinuousAt (fun t : ℝ =>
      potential params u ((w.supportRadius * t) • theta.1)) s :=
    (hu.isSolution.potential_continuous hu.isAdmissible).continuousAt.comp
      hline.continuousAt
  change ContinuousWithinAt (fun t : ℝ =>
    trialDensity params.p params.q (potential params u ((w.supportRadius * t) • theta.1)) /
      (jumpValue params.p params.q) ^ params.p) (Icc (0 : ℝ) 1) s
  have hDensity : ContinuousAt (fun t : ℝ => trialDensity params.p params.q
      (potential params u ((w.supportRadius * t) • theta.1))) s :=
    (trialDensity_contDiffAt hp hu.isAdmissible.q_gt_p ht).continuousAt.comp
      (f := fun t : ℝ => potential params u ((w.supportRadius * t) • theta.1)) hV
  exact (hDensity.div_const ((jumpValue params.p params.q) ^ params.p)).continuousWithinAt

theorem newtonInnerDensityDerivative_continuousOn {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) :
    ContinuousOn (newtonInnerDensityDerivative (params := params) w theta) (Icc (0 : ℝ) 1) := by
  intro s hs
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hx : ‖(w.supportRadius * s) • theta.1‖ ≤ w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR.le hs.1),
      htheta, mul_one]
    nlinarith [hs.2]
  have ht : boundaryNonlinearity params.p params.q (trialLower params.p params.q) <
      potential params u ((w.supportRadius * s) • theta.1) :=
    (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le
      (ground_potential_ge_level_closed w hu hp hx)
  have hline : Continuous (fun t : ℝ => (w.supportRadius * t) • theta.1) := by
    fun_prop
  have hV : ContinuousAt (fun t : ℝ =>
      potential params u ((w.supportRadius * t) • theta.1)) s :=
    (hu.isSolution.potential_continuous hu.isAdmissible).continuousAt.comp
      hline.continuousAt
  have hD : ContinuousAt (deriv (trialDensity params.p params.q))
      (potential params u ((w.supportRadius * s) • theta.1)) :=
    ((trialDensity_contDiffAt hp hu.isAdmissible.q_gt_p ht).derivWithin
      (m := 0) (by simp)).continuousAt
  have hscale : ContinuousAt (fun t : ℝ => w.supportRadius * t) s := by
    fun_prop
  have hRay : ContinuousAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (w.supportRadius * s) :=
    newtonRay_deriv_continuousAt_nonneg hu hN ha w theta (mul_nonneg hR.le hs.1)
  change ContinuousWithinAt (fun t : ℝ =>
    w.supportRadius * deriv (trialDensity params.p params.q)
        (potential params u ((w.supportRadius * t) • theta.1)) *
      deriv (fun r : ℝ => potential params u (r • theta.1)) (w.supportRadius * t) /
        (jumpValue params.p params.q) ^ params.p) (Icc (0 : ℝ) 1) s
  have hDcomp : ContinuousAt (fun t : ℝ => deriv (trialDensity params.p params.q)
      (potential params u ((w.supportRadius * t) • theta.1))) s :=
    hD.comp (f := fun t : ℝ => potential params u ((w.supportRadius * t) • theta.1)) hV
  have hRaycomp : ContinuousAt (fun t : ℝ =>
      deriv (fun r : ℝ => potential params u (r • theta.1)) (w.supportRadius * t)) s :=
    hRay.comp (f := fun t : ℝ => w.supportRadius * t) hscale
  have hProduct : ContinuousAt (fun t : ℝ =>
      w.supportRadius * deriv (trialDensity params.p params.q)
        (potential params u ((w.supportRadius * t) • theta.1)) *
      deriv (fun r : ℝ => potential params u (r • theta.1)) (w.supportRadius * t)) s :=
    (continuousAt_const.mul hDcomp).mul hRaycomp
  exact (hProduct.div_const ((jumpValue params.p params.q) ^ params.p)).continuousWithinAt

theorem newtonInnerDensity_hasDerivAt {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (theta : UnitSphere params.N)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (newtonInnerDensity (params := params) w theta)
      (newtonInnerDensityDerivative (params := params) w theta s) s := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hx : ‖(w.supportRadius * s) • theta.1‖ ≤ w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR hs.1), htheta, mul_one]
    nlinarith [hs.2]
  have ht : boundaryNonlinearity params.p params.q (trialLower params.p params.q) <
      potential params u ((w.supportRadius * s) • theta.1) :=
    (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le
      (ground_potential_ge_level_closed w hu hp hx)
  have hscale : HasDerivAt (fun t : ℝ => w.supportRadius * t) w.supportRadius s := by
    have hraw := (hasDerivAt_id s).const_mul w.supportRadius
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hraw.congr_deriv (mul_one w.supportRadius)).hasFDerivAt.isLittleOTVS.congr_left
      fun t => by simp only [id_eq]
  have hRay := newtonRay_hasDerivAt_nonneg hu hN ha w theta (mul_pos hR hs.1).le
  have hV := hRay.comp s hscale
  have hD0 := trialDensity_hasDerivAt hp hu.isAdmissible.q_gt_p ht
  have hD := hD0.congr_deriv hD0.deriv.symm
  have hjet := (hD.comp s hV).div_const ((jumpValue params.p params.q) ^ params.p)
  have hcoef : deriv (trialDensity params.p params.q)
      (potential params u ((w.supportRadius * s) • theta.1)) *
        (deriv (fun t : ℝ => potential params u (t • theta.1))
          (w.supportRadius * s) * w.supportRadius) /
            (jumpValue params.p params.q) ^ params.p =
      newtonInnerDensityDerivative (params := params) w theta s := by
    unfold newtonInnerDensityDerivative
    ring
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact (hjet.congr_deriv hcoef).hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [newtonInnerDensity, Function.comp_apply]

theorem newtonInnerDensity_eq_profilePower {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (theta : UnitSphere params.N) {x : Space params.N} (hx : ‖x‖ ≤ 1) :
    newtonInnerDensity (params := params) w theta ‖x‖ =
      (interiorProfile (params := params) w x) ^ params.p := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hn : ‖(w.supportRadius * ‖x‖) • theta.1‖ = ‖w.supportRadius • x‖ := by
    simp only [norm_smul, Real.norm_eq_abs, htheta, abs_mul, abs_norm, mul_one]
  have hV := TfcTf000.NearNewtonAnchor.solution_potential_radial
    hu.isSolution hu.isAdmissible w hn
  have hxR : ‖w.supportRadius • x‖ ≤ w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith [hx]
  have ht := ground_potential_ge_level_closed w hu hp hxR
  have hcut := (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le ht
  have hI := trialInverse_eq_jumpInverse hp hu.isAdmissible.q_gt_p ht
  have hIpos : 0 < branchInverse params.p params.q (jumpValue params.p params.q)
      (potential params u (w.supportRadius • x)) := by
    rw [← hI]
    exact (trialLower_bounds hp hu.isAdmissible.q_gt_p).1.trans
      (trialInverse_mem_and_right hp hu.isAdmissible.q_gt_p hcut).1
  change (trialInverse params.p params.q
      (potential params u ((w.supportRadius * ‖x‖) • theta.1))) ^ params.p /
        (jumpValue params.p params.q) ^ params.p =
    (branchInverse params.p params.q (jumpValue params.p params.q)
      (potential params u (w.supportRadius • x)) / jumpValue params.p params.q) ^ params.p
  rw [hV, hI]
  exact (Real.div_rpow hIpos.le hL.le params.p).symm

theorem newtonInnerDensity_boundary {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (theta : UnitSphere params.N) :
    newtonInnerDensity (params := params) w theta 1 = 1 := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have h := newtonInnerDensity_eq_profilePower w hu hp theta htheta.le
  rw [htheta, interiorProfile_boundary w hu hp htheta, Real.one_rpow] at h
  exact h

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.NewtonRepresentation
open TfcTf000.Endpoint (unitBall)

private theorem sphereSource_coefficient {N : ℕ} (hN : 1 ≤ N)
    {R C d : ℝ} (hR : 0 < R) {phi : Space N → ℝ} (hphi : Continuous phi) :
    C * R ^ N * d * (∫ theta : UnitSphere N, phi (R • theta.1) ∂angularMeasure N) =
      C * (R * d) * (∫ x, phi x ∂euclideanSphereMeasure N R) := by
  have hsphere := (euclideanSphereMeasure_testIntegral hR hphi).2
  have hpow : R ^ N = R * R ^ (N - 1) := by
    calc
      R ^ N = R ^ ((N - 1) + 1) := by congr 1; omega
      _ = R ^ (N - 1) * R := by rw [pow_add, pow_one]
      _ = R * R ^ (N - 1) := by ring
  rw [hsphere, hpow]
  ring

theorem original_newton_profile_dilation_formula {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) {phi : Profile params.N} (hPhi : ContDiff ℝ 1 phi) :
    IntegrableOn (fun y : Space params.N => (interiorProfile (params := params) w y) ^ params.p *
      ((params.N : ℝ) * phi (w.supportRadius • y) +
        (fderiv ℝ phi (w.supportRadius • y)) (w.supportRadius • y)))
      (unitBall params.N) (lebesgue params.N) ∧
    IntegrableOn (fun y : Space params.N => ‖y‖ *
      newtonInnerDensityDerivative (params := params) w theta ‖y‖ * phi (w.supportRadius • y))
      (unitBall params.N) (lebesgue params.N) ∧
    (∫ y in unitBall params.N, (interiorProfile (params := params) w y) ^ params.p *
      ((params.N : ℝ) * phi (w.supportRadius • y) +
        (fderiv ℝ phi (w.supportRadius • y)) (w.supportRadius • y)) ∂lebesgue params.N) =
      (∫ sigma : UnitSphere params.N, phi (w.supportRadius • sigma.1) ∂angularMeasure params.N) -
        ∫ y in unitBall params.N, ‖y‖ *
          newtonInnerDensityDerivative (params := params) w theta ‖y‖ *
            phi (w.supportRadius • y) ∂lebesgue params.N := by
  let q : ℝ → ℝ := newtonInnerDensity (params := params) w theta
  let qdot : ℝ → ℝ := newtonInnerDensityDerivative (params := params) w theta
  have hq : ContinuousOn q (Icc (0 : ℝ) 1) := newtonInnerDensity_continuousOn w hu hp theta
  have hqd : ContinuousOn qdot (Icc (0 : ℝ) 1) :=
    newtonInnerDensityDerivative_continuousOn w hu hp hN ha theta
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt q (qdot s) s := by
    intro s hs
    exact newtonInnerDensity_hasDerivAt w hu hp hN ha theta hs
  have hrows := radialDilationRows_integrable hq hqd hPhi w.supportRadius
  have heq : (fun y : Space params.N => q ‖y‖ *
      ((params.N : ℝ) * phi (w.supportRadius • y) +
        (fderiv ℝ phi (w.supportRadius • y)) (w.supportRadius • y))) =ᵐ[
      (lebesgue params.N).restrict (unitBall params.N)]
    (fun y : Space params.N => (interiorProfile (params := params) w y) ^ params.p *
      ((params.N : ℝ) * phi (w.supportRadius • y) +
        (fderiv ℝ phi (w.supportRadius • y)) (w.supportRadius • y))) := by
    filter_upwards [self_mem_ae_restrict
      (show MeasurableSet (unitBall params.N) from measurableSet_ball)] with y hy
    have hy1 : ‖y‖ ≤ 1 := by
      exact (show ‖y‖ < 1 from by
        simpa only [unitBall, Metric.mem_ball, dist_zero_right] using hy).le
    change newtonInnerDensity (params := params) w theta ‖y‖ * _ = _
    rw [newtonInnerDensity_eq_profilePower w hu hp theta hy1]
  have hIBP := radialDilation_sphere_split (by omega : 1 ≤ params.N)
    hq hqd hd hPhi w.supportRadius
  change (∫ y in unitBall params.N, q ‖y‖ *
      ((params.N : ℝ) * phi (w.supportRadius • y) +
        (fderiv ℝ phi (w.supportRadius • y)) (w.supportRadius • y)) ∂lebesgue params.N) =
      newtonInnerDensity (params := params) w theta 1 *
        (∫ sigma : UnitSphere params.N, phi (w.supportRadius • sigma.1) ∂angularMeasure params.N) -
      ∫ y in unitBall params.N, ‖y‖ * qdot ‖y‖ *
        phi (w.supportRadius • y) ∂lebesgue params.N at hIBP
  rw [newtonInnerDensity_boundary w hu hp theta, one_mul] at hIBP
  refine ⟨MeasureTheory.Integrable.congr hrows.1 heq, hrows.2, ?_⟩
  calc
    _ = ∫ y in unitBall params.N, q ‖y‖ *
        ((params.N : ℝ) * phi (w.supportRadius • y) +
          (fderiv ℝ phi (w.supportRadius • y)) (w.supportRadius • y)) ∂lebesgue params.N :=
      (integral_congr_ae heq).symm
    _ = _ := hIBP

theorem original_newton_trial_density_movingSphere_jet {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) {eta phi : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hPhi : ContDiff ℝ 1 phi) :
    HasDerivAt (fun t => ∫ x,
      absPow params.p (trialPhysicalProfile (params := params) w eta theta.1 t) x * phi x
        ∂lebesgue params.N)
      ((jumpValue params.p params.q) ^ params.p * w.supportRadius ^ params.N *
        (params.p * ∫ y in unitBall params.N,
          (interiorProfile (params := params) w y) ^ (params.p - 1) * eta y *
            phi (w.supportRadius • y) ∂lebesgue params.N -
          profileRadiusLogJet params.N params.alpha params.p
            (interiorProfile (params := params) w) eta theta.1 *
            ∫ y in unitBall params.N, ‖y‖ *
              newtonInnerDensityDerivative (params := params) w theta ‖y‖ *
                phi (w.supportRadius • y) ∂lebesgue params.N) +
        (jumpValue params.p params.q) ^ params.p *
          (w.supportRadius * profileRadiusLogJet params.N params.alpha params.p
            (interiorProfile (params := params) w) eta theta.1) *
            (∫ x, phi x ∂euclideanSphereMeasure params.N w.supportRadius)) 0 := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hjet := original_trial_density_test_jet w hu hp hEta hPhi htheta
  have hsplit := (original_newton_profile_dilation_formula w hu hp hN ha theta hPhi).2.2
  let C : ℝ := (jumpValue params.p params.q) ^ params.p
  let R : ℝ := w.supportRadius
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let A : ℝ := ∫ y in unitBall params.N,
    (interiorProfile (params := params) w y) ^ (params.p - 1) * eta y *
      phi (R • y) ∂lebesgue params.N
  let B : ℝ := ∫ y in unitBall params.N,
    (interiorProfile (params := params) w y) ^ params.p *
      ((params.N : ℝ) * phi (R • y) + (fderiv ℝ phi (R • y)) (R • y)) ∂lebesgue params.N
  let H : ℝ := ∫ y in unitBall params.N, ‖y‖ *
    newtonInnerDensityDerivative (params := params) w theta ‖y‖ * phi (R • y) ∂lebesgue params.N
  let S : ℝ := ∫ sigma : UnitSphere params.N, phi (R • sigma.1) ∂angularMeasure params.N
  let Surf : ℝ := ∫ x, phi x ∂euclideanSphereMeasure params.N R
  change B = S - H at hsplit
  have hsurface : C * R ^ params.N * d * S = C * (R * d) * Surf :=
    sphereSource_coefficient (by omega : 1 ≤ params.N) hR hPhi.continuous
  have hcoef : C * R ^ params.N * (params.p * A + d * B) =
      C * R ^ params.N * (params.p * A - d * H) + C * (R * d) * Surf := by
    rw [hsplit]
    calc
      _ = C * R ^ params.N * (params.p * A - d * H) + C * R ^ params.N * d * S := by ring
      _ = _ := by rw [hsurface]
  change HasDerivAt (fun t => ∫ x,
    absPow params.p (trialPhysicalProfile (params := params) w eta theta.1 t) x * phi x
      ∂lebesgue params.N) (C * R ^ params.N * (params.p * A + d * B)) 0 at hjet
  change HasDerivAt (fun t => ∫ x,
    absPow params.p (trialPhysicalProfile (params := params) w eta theta.1 t) x * phi x
      ∂lebesgue params.N)
    (C * R ^ params.N * (params.p * A - d * H) + C * (R * d) * Surf) 0
  exact hjet.congr_deriv hcoef

end TfcTf000.Pgt2NearNewton
end
end
