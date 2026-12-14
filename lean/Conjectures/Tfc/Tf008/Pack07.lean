import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Conjectures.Tfc.Tf000.RieszSplitLp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Conjectures.Tfc.Tf008.Pack01
import Conjectures.Tfc.Tf008.Pack03
import Conjectures.Tfc.Tf008.Pack05
import Conjectures.Tfc.Tf008.Pack06

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# The legal volume-one centered ball and its actual correlation

F040, source Sections 1, 2 and 3.3. The radius is defined from the canonical
Euclidean Lebesgue volume, and its volume and both trial moments are proved.
Every original ground is compared against this actual real admissible trial
through the paid original quotient theorem. Correlation continuity at zero
is proved by dominated convergence for the literal ball indicator; no
approximate-identity or ball-selection hypothesis is inserted.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

def unitVolume (N : ℕ) : ℝ := (lebesgue N).real (Metric.ball (0 : Space N) 1)

def unitRadius (N : ℕ) : ℝ := (1 / unitVolume N) ^ ((N : ℝ)⁻¹)

def volumeOneBall (N : ℕ) : Set (Space N) := Metric.ball 0 (unitRadius N)

def ballTrial (N : ℕ) : Profile N := TfcTf000.ballIndicator N (unitRadius N)

theorem unitVolume_pos (N : ℕ) : 0 < unitVolume N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem unitRadius_pos (N : ℕ) : 0 < unitRadius N :=
  Real.rpow_pos_of_pos (div_pos zero_lt_one (unitVolume_pos N)) _

theorem unitRadius_root {N : ℕ} (hN : 1 ≤ N) : unitRadius N ^ N = 1 / unitVolume N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  rw [← Real.rpow_natCast]
  exact Real.rpow_inv_rpow (div_pos zero_lt_one (unitVolume_pos N)).le hn.ne'

theorem volumeOneBall_real {N : ℕ} (hN : 1 ≤ N) : (lebesgue N).real (volumeOneBall N) = 1 := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) (unitRadius_pos N)
  have hreal : (lebesgue N).real (volumeOneBall N) = unitRadius N ^ N * unitVolume N := by
    simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (unitRadius_pos N).le _),
      volumeOneBall, unitVolume] using congrArg ENNReal.toReal h
  rw [hreal, unitRadius_root hN]
  field_simp [(unitVolume_pos N).ne']

theorem ballTrial_bounds (N : ℕ) (x : Space N) : 0 ≤ ballTrial N x ∧ ballTrial N x ≤ 1 := by
  by_cases hx : x ∈ volumeOneBall N
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_mem hx, zero_le_one, le_refl, and_self]
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_notMem hx, le_refl, zero_le_one, and_self]

theorem ballTrial_measurable (N : ℕ) : Measurable (ballTrial N) :=
  measurable_const.indicator measurableSet_ball

theorem ballTrial_memLp (N : ℕ) (r : ℝ≥0∞) : MemLp (ballTrial N) r (lebesgue N) :=
  TfcTf000.ballIndicator_memLp N r (unitRadius N)

theorem ballTrial_integrable (N : ℕ) : Integrable (ballTrial N) (lebesgue N) :=
  memLp_one_iff_integrable.mp (ballTrial_memLp N 1)

theorem ballTrial_absPow {N : ℕ} {r : ℝ} (hr : 0 < r) : absPow r (ballTrial N) = ballTrial N := by
  funext x
  by_cases hx : x ∈ volumeOneBall N
  · have hxb : x ∈ Metric.ball (0 : Space N) (unitRadius N) := hx
    simp only [ballTrial, TfcTf000.ballIndicator, indicator_of_mem hxb, absPow, abs_one, Real.one_rpow]
  · have hxb : x ∉ Metric.ball (0 : Space N) (unitRadius N) := hx
    simp only [ballTrial, TfcTf000.ballIndicator, indicator_of_notMem hxb, absPow, abs_zero, Real.zero_rpow hr.ne']

theorem ballTrial_localLq {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    localLq r (ballTrial N) = 1 := by
  unfold localLq
  rw [ballTrial_absPow hr]
  change (∫ x, (volumeOneBall N).indicator (fun _ => (1 : ℝ)) x ∂lebesgue N) = 1
  rw [integral_indicator_const (1 : ℝ)
    (show MeasurableSet (volumeOneBall N) from measurableSet_ball),
    smul_eq_mul, mul_one, volumeOneBall_real hN]

theorem ballTrial_massL2 {N : ℕ} (hN : 1 ≤ N) : massL2 (ballTrial N) = 1 := by
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    ballTrial_localLq hN (by norm_num : (0 : ℝ) < 2)

theorem ballTrial_admissible (params : Parameters) : AdmissibleFunction params (ballTrial params.N) :=
  ⟨ballTrial_memLp _ _, ballTrial_memLp _ _⟩

theorem ballTrial_nonzero {N : ℕ} (hN : 1 ≤ N) : NonzeroAE (ballTrial N) := by
  intro hz
  have h := massL2_congr_ae hz
  rw [ballTrial_massL2 hN] at h
  have hzero : massL2 (0 : Profile N) = 0 := by simp [massL2]
  exact one_ne_zero (h.trans hzero)

/-- The source's lower trial comparison is a genuine consequence of every
original full-real own-P ground, not a supplied normalized maximum. -/
theorem ground_normalized_ball_comparison {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    interaction params (ballTrial params.N) ≤ interaction params (normalizedProfile params u) :=
  ground_normalized_interaction_ge hu (ballTrial_admissible params)
    (ballTrial_massL2 hu.isAdmissible.1) (ballTrial_localLq hu.isAdmissible.1 hu.isAdmissible.q_pos)

/-- Literal ball correlation tends to its unit moment by actual DCT.
No sphere-boundary convention or discontinuous a.e. limit is assumed. -/
theorem ballTrial_correlation_tendsto_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (correlation (ballTrial N)) (𝓝 (0 : Space N)) (𝓝 (1 : ℝ)) := by
  have hmeas : ∀ z : Space N, AEStronglyMeasurable
      (fun x => ballTrial N x * ballTrial N (x - z)) (lebesgue N) := fun z =>
    ((ballTrial_measurable N).mul
      ((ballTrial_measurable N).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hdom : ∀ z : Space N, ∀ x : Space N,
      ‖ballTrial N x * ballTrial N (x - z)‖ ≤ ballTrial N x := by
    intro z x
    have hx := ballTrial_bounds N x
    have hxz := ballTrial_bounds N (x - z)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hxz.1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hxz.2 hx.1
  have hlim : ∀ᵐ x ∂lebesgue N, Tendsto
      (fun z : Space N => ballTrial N x * ballTrial N (x - z))
      (𝓝 0) (𝓝 (ballTrial N x * ballTrial N x)) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ volumeOneBall N
    · have hcont : Continuous (fun z : Space N => x - z) := continuous_const.sub continuous_id
      have hx0 : x - (0 : Space N) ∈ volumeOneBall N := by simpa only [sub_zero] using hx
      have hevent : ∀ᶠ z : Space N in 𝓝 0, x - z ∈ volumeOneBall N :=
        hcont.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hx0)
      apply tendsto_const_nhds.congr'
      filter_upwards [hevent] with z hz
      simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx hz ⊢
      simp only [indicator_of_mem hx, indicator_of_mem hz]
    · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
      simp only [indicator_of_notMem hx, zero_mul]
      exact tendsto_const_nhds
  have h := tendsto_integral_filter_of_dominated_convergence (ballTrial N)
    (Eventually.of_forall hmeas) (Eventually.of_forall fun z => Eventually.of_forall (hdom z))
    (ballTrial_integrable N) hlim
  have htarget : (∫ x, ballTrial N x * ballTrial N x ∂lebesgue N) = 1 := by
    have hzero := correlation_zero (ballTrial N)
    simpa only [correlation, sub_zero, ballTrial_massL2 hN] using hzero
  have h' : Tendsto (fun z : Space N => ∫ x, ballTrial N x * ballTrial N (x - z) ∂lebesgue N)
      (𝓝 0) (𝓝 (1 : ℝ)) := by simpa only [htarget] using h
  exact h'.congr' (Eventually.of_forall fun z => rfl)

/-- Genuine compact correlation support from the actual two ball factors. -/
theorem ballTrial_correlation_eq_zero_of_norm_ge {N : ℕ} {z : Space N}
    (hz : 2 * unitRadius N ≤ ‖z‖) : correlation (ballTrial N) z = 0 := by
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro x
  change ballTrial N x * ballTrial N (x - z) = 0
  by_cases hx : x ∈ volumeOneBall N
  · have hxz : x - z ∉ volumeOneBall N := by
      intro hxz
      have hxn : ‖x‖ < unitRadius N := by simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right] using hx
      have hxzn : ‖x - z‖ < unitRadius N := by
        simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right] using hxz
      have hsum : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by simpa only [sub_sub_cancel] using norm_sub_le x (x - z)
      linarith
    simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hxz ⊢
    simp only [indicator_of_notMem hxz, mul_zero]
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_notMem hx, zero_mul]

end TfcTf000.AlphaZero
end S01

section S02
/-!
# Actual ball rays and their antipodal logarithmic average

F040, original shape-proof (6.3). The literal convolution uses x-r*theta,
so its positive backward ray distance is used; it is the source's forward
distance after theta -> -theta. The actual angular measure is the unchanged
Haar-to-sphere measure, including S^0 for N=1. Its antipodal invariance is
reused from the generic proved orthogonal-map theorem. Positivity, the ball
ray interval, the opposite-distance product, angular log integrability and
its exact mean are all proved. Identifying this angular mean with the actual
truncated convolution remains the next distinct integral obligation.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TfcTf000.AlphaZero

open TfcTf000.NewtonRepresentation TfcTf000.NewtonAngular

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def antipodalSphere (N : ℕ) : UnitSphere N ≃ₜ UnitSphere N :=
  sphereMap (LinearIsometryEquiv.neg ℝ : Space N ≃ₗᵢ[ℝ] Space N)

theorem antipodalSphere_coe {N : ℕ} (theta : UnitSphere N) :
    (antipodalSphere N theta).1 = -theta.1 := rfl

theorem unitSphere_norm {N : ℕ} (theta : UnitSphere N) : ‖theta.1‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using theta.2

/-- Distance from x to the boundary along the literal convolution ray x-r*theta. -/
def backwardRayDistance {N : ℕ} (R : ℝ) (x : Space N) (theta : UnitSphere N) : ℝ :=
  (inner ℝ x theta.1) +
    Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)

theorem interior_radius_square_pos {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) : 0 < R ^ 2 - ‖x‖ ^ 2 := by
  nlinarith [norm_nonneg x]

theorem backwardRayDistance_pos {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) :
    0 < backwardRayDistance R x theta := by
  have hk := interior_radius_square_pos hR hx
  have hsq : (-(inner ℝ x theta.1)) ^ 2 <
      (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by nlinarith
  have hs := Real.lt_sqrt_of_sq_lt hsq
  dsimp only [backwardRayDistance]
  linarith

theorem backwardRayDistance_product {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) :
    backwardRayDistance R x theta * backwardRayDistance R x (antipodalSphere N theta) =
      R ^ 2 - ‖x‖ ^ 2 := by
  have hk := interior_radius_square_pos hR hx
  have hq : 0 ≤ (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ x theta.1)]
  have hs := Real.sq_sqrt hq
  simp only [backwardRayDistance, antipodalSphere_coe, inner_neg_right, neg_sq]
  nlinarith

/-- A positive radial coordinate belongs to the actual translated ball
exactly until its positive ray distance. No geometric representation is assumed. -/
theorem norm_sub_smul_lt_radius_iff {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) {r : ℝ} (hr : 0 ≤ r) :
    ‖x - r • theta.1‖ < R ↔ r < backwardRayDistance R x theta := by
  have hk := interior_radius_square_pos hR hx
  have hq : 0 ≤ (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ x theta.1)]
  have hs := Real.sq_sqrt hq
  have hopp := backwardRayDistance_pos hR hx (antipodalSphere N theta)
  have hb : 0 < r - (inner ℝ x theta.1) +
      Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2) := by
    simp only [backwardRayDistance, antipodalSphere_coe, inner_neg_right, neg_sq] at hopp
    linarith
  have hnorm : ‖x - r • theta.1‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * r * (inner ℝ x theta.1) + r ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr, unitSphere_norm, mul_one]
    ring
  have hfactor : ‖x - r • theta.1‖ ^ 2 - R ^ 2 =
      (r - backwardRayDistance R x theta) *
        (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) := by
    rw [hnorm]
    dsimp only [backwardRayDistance]
    nlinarith [hs]
  constructor
  · intro hinside
    have hneg : (r - backwardRayDistance R x theta) *
        (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) <
        0 * (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) := by
      rw [← hfactor, zero_mul]
      nlinarith [norm_nonneg (x - r • theta.1)]
    have hsub := (mul_lt_mul_iff_of_pos_right hb).mp hneg
    linarith
  · intro hout
    have hneg := mul_lt_mul_of_pos_right (sub_neg.mpr hout) hb
    rw [zero_mul, ← hfactor] at hneg
    nlinarith [norm_nonneg (x - r • theta.1)]

theorem backwardRayDistance_gt_clearance {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N)
    {delta : ℝ} (hd : 0 ≤ delta) (hdx : delta < R - ‖x‖) :
    delta < backwardRayDistance R x theta := by
  apply (norm_sub_smul_lt_radius_iff hR hx theta hd).mp
  have hsmul : ‖delta • theta.1‖ = delta := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, unitSphere_norm, mul_one]
  have hn := norm_sub_le x (delta • theta.1)
  rw [hsmul] at hn
  linarith

theorem backwardRayDistance_continuous {N : ℕ} (R : ℝ) (x : Space N) :
    Continuous (fun theta : UnitSphere N => backwardRayDistance R x theta) := by
  have hi : Continuous (fun theta : UnitSphere N => (inner ℝ x theta.1)) :=
    continuous_const.inner continuous_subtype_val
  exact hi.add (((hi.pow 2).add continuous_const).sub continuous_const).sqrt

theorem backwardRayLog_continuous {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    Continuous (fun theta : UnitSphere N => Real.log (backwardRayDistance R x theta)) :=
  (backwardRayDistance_continuous R x).log
    (fun theta => (backwardRayDistance_pos hR hx theta).ne')

theorem backwardRayLog_integrable {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    Integrable (fun theta : UnitSphere N => Real.log (backwardRayDistance R x theta))
      (angularMeasure N) :=
  (backwardRayLog_continuous hR hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The angular coefficient is the actual all-N surface measure. -/
theorem angularMeasure_mass_allN {N : ℕ} (hN : 1 ≤ N) :
    (angularMeasure N).real univ = sphereCoefficient N := by
  rw [angularMeasure, Measure.toSphere_real_apply_univ]
  simpa only [finrank_euclideanSpace_fin] using
    (sphereCoefficient_eq_dimension_ballVolume hN).symm

/-- Exact original opposite-ray log average, with actual angular integration.
The proof uses the positive distance product and proved antipodal invariance. -/
theorem backwardRayLog_average {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    (∫ theta : UnitSphere N, Real.log (backwardRayDistance R x theta) ∂angularMeasure N) =
      sphereCoefficient N / 2 * Real.log (R ^ 2 - ‖x‖ ^ 2) := by
  let f : UnitSphere N → ℝ := fun theta => Real.log (backwardRayDistance R x theta)
  have hf : Integrable f (angularMeasure N) := backwardRayLog_integrable hR hx
  have hcont : Continuous (fun theta => f (antipodalSphere N theta)) :=
    (backwardRayLog_continuous hR hx).comp (antipodalSphere N).continuous
  have hfc : Integrable (fun theta => f (antipodalSphere N theta)) (angularMeasure N) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinv : (∫ theta, f (antipodalSphere N theta) ∂angularMeasure N) =
      ∫ theta, f theta ∂angularMeasure N :=
    angular_integral_comp (LinearIsometryEquiv.neg ℝ : Space N ≃ₗᵢ[ℝ] Space N) f
  have hpair (theta : UnitSphere N) :
      f theta + f (antipodalSphere N theta) = Real.log (R ^ 2 - ‖x‖ ^ 2) := by
    dsimp only [f]
    rw [← Real.log_mul (backwardRayDistance_pos hR hx theta).ne'
      (backwardRayDistance_pos hR hx (antipodalSphere N theta)).ne',
      backwardRayDistance_product hR hx]
  have hsum : (∫ theta, f theta ∂angularMeasure N) +
      (∫ theta, f (antipodalSphere N theta) ∂angularMeasure N) =
      sphereCoefficient N * Real.log (R ^ 2 - ‖x‖ ^ 2) := by
    rw [← integral_add hf hfc]
    calc
      _ = ∫ _theta : UnitSphere N, Real.log (R ^ 2 - ‖x‖ ^ 2) ∂angularMeasure N :=
        integral_congr_ae (Filter.Eventually.of_forall hpair)
      _ = _ := by rw [integral_const, smul_eq_mul, angularMeasure_mass_allN hN]
  rw [hinv] at hsum
  dsimp only [f] at hsum ⊢
  linarith

/-- The source's eventual finite-part expression is strictly decreasing in
radius inside the ball; its actual integral identification is separate. -/
theorem ball_log_expression_strict {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x y : Space N} (hxy : ‖x‖ < ‖y‖) (hy : ‖y‖ < R) :
    firstCoefficient N + Real.log (R ^ 2 - ‖y‖ ^ 2) / 2 <
      firstCoefficient N + Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 := by
  have hky := interior_radius_square_pos hR hy
  have hless : R ^ 2 - ‖y‖ ^ 2 < R ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hl := Real.log_lt_log hky hless
  linarith

end TfcTf000.AlphaZero
end S02

section S03
/-!
# Whole-space normalized moments and the actual scalar deficit

F040, source Sections 2 and 4. These estimates apply on the actual infinite
Euclidean measure, with integrability from the original L2/Lq domain. The
root-approved near/far adaptation uses the fixed interior exponent 2p.
The genuine normalization consumer supplies both unit moments from every
original ground; they are not additional state assumptions.

At q=2p the density |w|^p has unit m=2/p and L2 moments. For p>=2 its
L1 estimate uses interpolation of the original ROOT moments, not a
quasi-Banach Young inequality or an assumed compact support.
-/

open MeasureTheory

namespace TfcTf000.AlphaZero

def interpolationWeight (q s : ℝ) : ℝ := (q - s) / (q - 2)

def scalarDeficit (q s v : ℝ) : ℝ :=
  interpolationWeight q s * v ^ 2 + (1 - interpolationWeight q s) * v ^ q - v ^ s

theorem interpolationWeight_nonneg {q s : ℝ} (hq : 2 < q) (hsq : s ≤ q) :
    0 ≤ interpolationWeight q s :=
  div_nonneg (sub_nonneg.mpr hsq) (sub_pos.mpr hq).le

theorem interpolationWeight_le_one {q s : ℝ} (hq : 2 < q) (hs : 2 ≤ s) :
    interpolationWeight q s ≤ 1 := by
  unfold interpolationWeight
  rw [div_le_one (sub_pos.mpr hq)]
  linarith

theorem interpolationWeight_balance {q s : ℝ} (hq : 2 < q) :
    2 * interpolationWeight q s + q * (1 - interpolationWeight q s) = s := by
  unfold interpolationWeight
  field_simp [(sub_pos.mpr hq).ne'] <;> ring

theorem power_interpolation_bound {q s v : ℝ} (hq : 2 < q) (hs : 2 ≤ s)
    (hsq : s ≤ q) (hv : 0 ≤ v) :
    v ^ s ≤ interpolationWeight q s * v ^ 2 +
      (1 - interpolationWeight q s) * v ^ q := by
  have ht := interpolationWeight_nonneg hq hsq
  have htc : 0 ≤ 1 - interpolationWeight q s :=
    sub_nonneg.mpr (interpolationWeight_le_one hq hs)
  have hgm := Real.geom_mean_le_arith_mean2_weighted ht htc
    (sq_nonneg v) (Real.rpow_nonneg hv q) (by ring :
      interpolationWeight q s + (1 - interpolationWeight q s) = 1)
  have hfactor : (v ^ 2) ^ interpolationWeight q s *
      (v ^ q) ^ (1 - interpolationWeight q s) = v ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv, ← Real.rpow_mul hv]
    rw [← Real.rpow_add_of_nonneg hv (mul_nonneg (by norm_num) ht)
      (mul_nonneg (le_trans (by norm_num) hq.le) htc)]
    norm_num only [Nat.cast_ofNat]
    rw [interpolationWeight_balance hq]
  rw [hfactor] at hgm
  exact hgm

theorem scalarDeficit_nonneg {q s v : ℝ} (hq : 2 < q) (hs : 2 ≤ s)
    (hsq : s ≤ q) (hv : 0 ≤ v) : 0 ≤ scalarDeficit q s v :=
  sub_nonneg.mpr (power_interpolation_bound hq hs hsq hv)

theorem power_moment_interpolation {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) :
    localLq s u ≤ interpolationWeight params.q s * massL2 u +
      (1 - interpolationWeight params.q s) * localLq params.q u := by
  have hi := hu.absPow_integrable_between hp hs hsq
  have hqint : Integrable (fun x => |u x| ^ params.q) (lebesgue params.N) :=
    (hu.localLq_integrable hp.q_pos).congr (Filter.Eventually.of_forall fun x => rfl)
  have hmajorant : Integrable (fun x => interpolationWeight params.q s * |u x| ^ 2 +
      (1 - interpolationWeight params.q s) * |u x| ^ params.q) (lebesgue params.N) :=
    ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
      (hqint.const_mul (1 - interpolationWeight params.q s))).congr
        (Filter.Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hi hmajorant (Filter.Eventually.of_forall fun x =>
    power_interpolation_bound hp.q_gt_two hs hsq (abs_nonneg (u x)))
  rw [integral_add (hu.massL2_integrable.const_mul (interpolationWeight params.q s))
    (hqint.const_mul (1 - interpolationWeight params.q s)),
    integral_const_mul, integral_const_mul] at hle
  simpa only [localLq, massL2, absPow] using hle

theorem normalized_power_moment_le_one {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    localLq s u ≤ 1 := by
  have h := power_moment_interpolation hp hu hs hsq
  rw [hA, hB] at h
  linarith

theorem scalarDeficit_integrable {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) :
    Integrable (fun x => scalarDeficit params.q s |u x|) (lebesgue params.N) :=
  ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
    ((hu.localLq_integrable hp.q_pos).const_mul (1 - interpolationWeight params.q s))).sub
      (hu.absPow_integrable_between hp hs hsq)

/-- The source deficit is an actual integral, not an assumed error budget. -/
theorem scalarDeficit_integral {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    (∫ x, scalarDeficit params.q s |u x| ∂lebesgue params.N) = 1 - localLq s u := by
  have hqint : Integrable (fun x => |u x| ^ params.q) (lebesgue params.N) :=
    (hu.localLq_integrable hp.q_pos).congr (Filter.Eventually.of_forall fun x => rfl)
  have hsint : Integrable (fun x => |u x| ^ s) (lebesgue params.N) :=
    (hu.absPow_integrable_between hp hs hsq).congr
      (Filter.Eventually.of_forall fun x => rfl)
  have hmajorant : Integrable (fun x => interpolationWeight params.q s * |u x| ^ 2 +
      (1 - interpolationWeight params.q s) * |u x| ^ params.q) (lebesgue params.N) :=
    ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
      (hqint.const_mul (1 - interpolationWeight params.q s))).congr
        (Filter.Eventually.of_forall fun x => rfl)
  unfold scalarDeficit
  rw [integral_sub hmajorant hsint,
    integral_add (hu.massL2_integrable.const_mul (interpolationWeight params.q s))
      (hqint.const_mul (1 - interpolationWeight params.q s)),
    integral_const_mul, integral_const_mul]
  change interpolationWeight params.q s * massL2 u +
    (1 - interpolationWeight params.q s) * localLq params.q u - localLq s u = _
  rw [hA, hB]
  ring

theorem density_massL2 {N : ℕ} (p : ℝ) (u : Profile N) :
    massL2 (absPow p u) = localLq (2 * p) u := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [massL2, localLq, absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)]
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (u x))]
    congr 1
    ring

/-- Valid even when m=2/p<1; no norm-space structure at m is required. -/
theorem density_m_moment {N : ℕ} {p : ℝ} (hp : 0 < p) (u : Profile N) :
    localLq (2 / p) (absPow p u) = massL2 u := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [localLq, absPow, massL2,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)]
    rw [← Real.rpow_mul (abs_nonneg (u x))]
    have hprod : p * (2 / p) = 2 := by field_simp [hp.ne']
    rw [hprod, Real.rpow_two]

theorem density_memLp_two {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hq : 2 * params.p ≤ params.q) :
    MemLp (absPow params.p u) 2 (lebesgue params.N) := by
  have hlo : 2 ≤ params.p * 2 := by linarith [hp.p_gt_one]
  have hhi : params.p * 2 ≤ params.q := by linarith
  simpa using hu.density_memLp hp (by norm_num : (0 : ℝ) < 2) hlo hhi

theorem normalized_density_massL2_le_one {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    massL2 (absPow params.p u) ≤ 1 := by
  rw [density_massL2]
  exact normalized_power_moment_le_one hp hu (by linarith [hp.p_gt_one]) hq hA hB

/-- The source's critical m<=1 far-tail input follows from the actual root
moments. It does not use Young below exponent one. -/
theorem normalized_density_L1_of_two_le_p {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hplo : 2 ≤ params.p)
    (hq : 2 * params.p ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    Integrable (absPow params.p u) (lebesgue params.N) ∧
      (∫ x, |absPow params.p u x| ∂lebesgue params.N) ≤ 2 := by
  have hpq : params.p ≤ params.q := by linarith [hp.p_pos]
  have hi := hu.absPow_integrable_between hp hplo hpq
  have hlim := normalized_power_moment_le_one hp hu hplo hpq hA hB
  refine ⟨hi, ?_⟩
  have heq : (∫ x, |absPow params.p u x| ∂lebesgue params.N) = localLq params.p u := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) params.p)
  rw [heq]
  linarith

/-- A paid all-original-ground consumer of both strict and critical inputs. -/
theorem ground_normalized_density_data {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : 2 * params.p ≤ params.q) :
    MemLp (absPow params.p (normalizedProfile params u)) 2 (lebesgue params.N) ∧
      localLq (2 / params.p) (absPow params.p (normalizedProfile params u)) = 1 ∧
      massL2 (absPow params.p (normalizedProfile params u)) ≤ 1 := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hw := normalizedProfile_admissible hp had hnz
  have hA := normalizedProfile_massL2 hp had hnz
  have hB := normalizedProfile_localLq hp had hnz
  refine ⟨density_memLp_two hp hw hq, ?_, normalized_density_massL2_le_one hp hw hq hA hB⟩
  rw [density_m_moment hp.p_pos, hA]

/-- The critical density has two UNIT moments, for every original state and
every p>1 permitted by the original parameters, including p>2 (m<1). -/
theorem ground_critical_density_moments {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : params.q = 2 * params.p) :
    localLq (2 / params.p) (absPow params.p (normalizedProfile params u)) = 1 ∧
      massL2 (absPow params.p (normalizedProfile params u)) = 1 := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  constructor
  · rw [density_m_moment hp.p_pos, normalizedProfile_massL2 hp had hnz]
  · rw [density_massL2, ← hq, normalizedProfile_localLq hp had hnz]

end TfcTf000.AlphaZero
end S03

section S04
/-!
# The literal bounded weighted radial Riesz operator

F043 / TF008, weighted-map Section 2, the fixed-alpha part of (2.3).
The operator is the original signed Gamma convolution, not a proposed
bounded operator supplied as input. Its physical continuity, radiality,
finite weighted norm, linearity and operator bound are proved. Input d>N
and sigma+alpha<=N are the fixed source weight conditions. No parameter
continuity, compactness, inverse or ground-state capture is asserted here.
-/


open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction Pointwise

namespace TfcTf000.NearNewtonRieszMap

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonRieszDecay TfcTf000.SmallSetInteraction

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Orthogonal invariance includes the unchanged zero-origin representative. -/
theorem kernel_isometry {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (e : Space N ≃ₗᵢ[ℝ] Space N) (x : Space N) :
    rieszKernel N alpha (e x) = rieszKernel N alpha x := by
  rw [rieszKernel_eq_norm_rpow haN]
  simp only [e.norm_map]

/-- Radiality follows from the actual orthogonal change of Lebesgue variables. -/
theorem densityPotential_isometry {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → rho x = rho y)
    (e : Space N ≃ₗᵢ[ℝ] Space N) (x : Space N) :
    densityPotential N alpha rho (e x) = densityPotential N alpha rho x := by
  have he : MeasurePreserving e (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact e.measurePreserving
  unfold densityPotential
  rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel N alpha (e x - y) * rho y)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change rieszKernel N alpha (e x - e y) * rho (e y) =
      rieszKernel N alpha (x - y) * rho y
    rw [← e.map_sub, kernel_isometry haN e, hr (e y) y (e.norm_map y)])

theorem densityPotential_radial {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → rho x = rho y)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) :
    densityPotential N alpha rho x = densityPotential N alpha rho y := by
  let e : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have he : e x = y := Submodule.reflection_sub hxy
  calc
    _ = densityPotential N alpha rho (e x) := (densityPotential_isometry haN rho hr e x).symm
    _ = _ := by rw [he]

private theorem physical_envelope {N : ℕ} {d : ℝ} (H : WeightedRadial N d) :
    ∀ y, ‖physical d H y‖ ≤ ‖H‖ * decay d y := by
  intro y
  simpa only [Real.norm_eq_abs, decay] using physical_abs_le_rpow d H y

/-- All rows are integrable for every actual weighted input. -/
theorem row_integrable {N : ℕ} (hN : 1 ≤ N) {alpha d : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (H : WeightedRadial N d) (x : Space N) :
    Integrable (fun y => rieszKernel N alpha (x - y) * physical d H y) (lebesgue N) :=
  (densityPotential_decay hN ha haN hd (norm_nonneg H)
    (physical_continuous d H).aestronglyMeasurable (physical_envelope H) x).1

/-- The existing local-bound continuity theorem applies with a bound derived
from the actual weighted norm, not a separate density regularity premise. -/
theorem potential_continuous {N : ℕ} (hN : 1 ≤ N) {alpha d : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (H : WeightedRadial N d) : Continuous (densityPotential N alpha (physical d H)) := by
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  have hL : Integrable (physical d H) (lebesgue N) :=
    density_integrable hN hd (physical_continuous d H).aestronglyMeasurable (physical_envelope H)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply TfcTf000.PotentialRegularity.densityPotential_continuousAt hN ha haN hL
  refine ⟨1, zero_lt_one, ‖H‖, norm_nonneg H, Eventually.of_forall (fun y _ => ?_)⟩
  exact (physical_envelope H y).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (decay_le_one hd0.le y) (norm_nonneg H))

/-- The sharp source decay pays the finite sigma-weight norm directly. -/
theorem potential_weighted_bound {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) (x : Space N) :
    weight sigma x * |densityPotential N alpha (physical d H) x| ≤
      decayConstant N alpha d * ‖H‖ := by
  have hdecay := (densityPotential_decay hN ha haN hd (norm_nonneg H)
    (physical_continuous d H).aestronglyMeasurable (physical_envelope H) x).2
  rw [Real.norm_eq_abs] at hdecay
  have hscale : weight sigma x * (1 + ‖x‖) ^ (alpha - (N : ℝ)) ≤ 1 := by
    unfold weight
    rw [← Real.rpow_add (by positivity : 0 < (1 : ℝ) + ‖x‖)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  calc
    _ ≤ weight sigma x * (‖H‖ * decayConstant N alpha d *
        (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hdecay (weight_pos sigma x).le
    _ = (decayConstant N alpha d * ‖H‖) *
        (weight sigma x * (1 + ‖x‖) ^ (alpha - (N : ℝ))) := by ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (decayConstant_nonneg ha haN) (norm_nonneg H))

/-- Encode the original Gamma convolution after paying all source-class inputs. -/
def rieszOutput {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) : WeightedRadial N sigma :=
  ofPhysical sigma (densityPotential N alpha (physical d H))
    (potential_continuous hN ha haN hd H)
    (fun x y hxy => densityPotential_radial haN (physical d H)
      (fun x y h => physical_radial d H h) hxy)
    (decayConstant N alpha d * ‖H‖) (potential_weighted_bound hN ha haN hd hσ H)

theorem physical_rieszOutput {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    physical sigma (rieszOutput hN ha haN hd hσ H) = densityPotential N alpha (physical d H) :=
  physical_ofPhysical _ _ _ _ _ _

theorem rieszOutput_norm_le {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    ‖rieszOutput hN ha haN hd hσ H‖ ≤ decayConstant N alpha d * ‖H‖ := by
  apply (norm_le_iff_weighted sigma _
    (mul_nonneg (decayConstant_nonneg ha haN) (norm_nonneg H))).mpr
  intro x
  rw [physical_rieszOutput]
  exact potential_weighted_bound hN ha haN hd hσ H x

private def rieszLinearMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : WeightedRadial N d →ₗ[ℝ] WeightedRadial N sigma where
  toFun := rieszOutput hN ha haN hd hσ
  map_add' H J := by
    apply physical_injective sigma
    rw [physical_add sigma (rieszOutput hN ha haN hd hσ H) (rieszOutput hN ha haN hd hσ J),
      physical_rieszOutput hN ha haN hd hσ (H + J),
      physical_rieszOutput hN ha haN hd hσ H, physical_rieszOutput hN ha haN hd hσ J]
    funext x
    change densityPotential N alpha (physical d (H + J)) x =
      densityPotential N alpha (physical d H) x + densityPotential N alpha (physical d J) x
    unfold densityPotential
    rw [show (fun y => rieszKernel N alpha (x - y) * physical d (H + J) y) =
        (fun y => rieszKernel N alpha (x - y) * physical d H y) +
          (fun y => rieszKernel N alpha (x - y) * physical d J y) from by
      funext y
      simp only [physical_add, Pi.add_apply, mul_add]]
    exact integral_add (row_integrable hN ha haN hd H x) (row_integrable hN ha haN hd J x)
  map_smul' c H := by
    apply physical_injective sigma
    simp only [RingHom.id_apply]
    rw [physical_smul sigma c (rieszOutput hN ha haN hd hσ H),
      physical_rieszOutput hN ha haN hd hσ (c • H), physical_rieszOutput hN ha haN hd hσ H]
    funext x
    change (∫ y, rieszKernel N alpha (x - y) * physical d (c • H) y ∂lebesgue N) =
      c * (∫ y, rieszKernel N alpha (x - y) * physical d H y ∂lebesgue N)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      simp only [physical_smul, Pi.smul_apply, smul_eq_mul]
      ring)

/-- The actual bounded real linear source operator X_d -> X_sigma. -/
def rieszMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : WeightedRadial N d →L[ℝ] WeightedRadial N sigma :=
  (rieszLinearMap hN ha haN hd hσ).mkContinuous (decayConstant N alpha d)
    (rieszOutput_norm_le hN ha haN hd hσ)

theorem physical_rieszMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    physical sigma (rieszMap hN ha haN hd hσ H) = densityPotential N alpha (physical d H) :=
  physical_rieszOutput hN ha haN hd hσ H

theorem rieszMap_norm_le {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : ‖rieszMap hN ha haN hd hσ‖ ≤ decayConstant N alpha d :=
  (rieszLinearMap hN ha haN hd hσ).mkContinuous_norm_le
    (decayConstant_nonneg ha haN) (rieszOutput_norm_le hN ha haN hd hσ)

end TfcTf000.NearNewtonRieszMap
end S04

section S05
/-!
# Actual physical Jacobi Cauchy uniqueness away from the origin

F041 / D1 and D5. This is a time-dependent linear IVP for the literal
physical Jacobi equation. Coefficient bounds are derived on compact
positive-radius intervals. It is not boundary-value uniqueness, a shooting
family, or an assumed kernel exclusion.
-/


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
end S05

section S06
/-!
# The actual shell profile satisfies the radial harmonic ODE

F027, G1.1's radial classification input. Radiality is the proved invariance
of the genuine angular integral; harmonicity is its proved off-shell property.
The norm Hessian and the scalar chain rule calculate its actual Laplacian,
producing w'' + (N-1) w'/r = 0 on each positive-radius open component.
This equation is derived for the actual shell integral, not an oracle.
Its integration, constants, and the equal-radius cap remain separate steps.
-/



open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonRadialHarmonic

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular TfcTf000.NewtonShellHarmonic

private def radialGradient (N : ℕ) (w : ℝ → ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  deriv w ‖x‖ • normPowerGradient N 1 x

private def radialHessian (N : ℕ) (w : ℝ → ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  deriv w ‖x‖ • normPowerHessian N 1 x +
    (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x).smulRight (normPowerGradient N 1 x)

private theorem norm_hasFDerivAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖) (normPowerGradient N 1 x) x := by
  simpa only [Real.rpow_one] using (normPower_hasFDerivAt (p := 1) hx)

private theorem radial_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : DifferentiableAt ℝ w ‖x‖) :
    HasFDerivAt (fun y : Space N => w ‖y‖) (radialGradient N w x) x := by
  simpa only [Function.comp_def, radialGradient] using
    (hw.hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx))

/-- The second derivative belongs to the actual fderiv of the radial function. -/
private theorem radial_fderiv_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => w ‖y‖)) (radialHessian N w x) x := by
  have hwd : ContDiffAt ℝ 1 (deriv w) ‖x‖ := hw.derivWithin (by norm_num)
  have ha : HasFDerivAt (fun y : Space N => deriv w ‖y‖)
      (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x) x := by
    simpa only [Function.comp_def] using
      (hwd.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx)
  have h := ha.smul (normPowerGradient_hasFDerivAt (p := 1) hx)
  change HasFDerivAt (radialGradient N w) (radialHessian N w x) x at h
  apply h.congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  have hnormcont : ContinuousAt (fun y : Space N => ‖y‖) x := continuous_norm.continuousAt
  have hwnear : ∀ᶠ y : Space N in 𝓝 x, ContDiffAt ℝ 2 w ‖y‖ :=
    hnormcont.eventually (hw.eventually (by simp))
  filter_upwards [hne, hwnear] with y hy hwy
  exact (radial_hasFDerivAt hy (hwy.differentiableAt two_ne_zero)).fderiv

/-- Scalar chain rule and the genuine norm Hessian pay the radial Laplacian. -/
private theorem radial_laplacian {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    Δ (fun y : Space N => w ‖y‖) x =
      deriv (deriv w) ‖x‖ + ((N : ℝ) - 1) / ‖x‖ * deriv w ‖x‖ := by
  classical
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hG : ∀ v : Space N, normPowerGradient N 1 x v = ‖x‖⁻¹ * ⟪x, v⟫ := by
    intro v
    change (1 * ‖x‖ ^ ((1 : ℝ) - 2)) * ⟪x, v⟫ = _
    simp only [one_mul, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  have htraceG : (∑ i : Fin N, (normPowerGradient N 1 x (b i)) ^ 2) = (1 : ℝ) := by
    simp only [hG, mul_pow]
    rw [← Finset.mul_sum, b.sum_sq_inner_left, ← mul_pow, inv_mul_cancel₀ hnorm]
    norm_num
  have htraceH : (∑ i : Fin N, normPowerHessian N 1 x (b i) (b i)) =
      ((N : ℝ) - 1) * ‖x‖⁻¹ := by
    have h := laplacian_normPower (p := 1) hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b] at h
    simp only [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt (p := 1) hx).fderiv,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    simpa only [one_mul, show (1 : ℝ) + (N : ℝ) - 2 = (N : ℝ) - 1 by ring,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using h
  have hdiag : ∀ i : Fin N, radialHessian N w x (b i) (b i) =
      deriv w ‖x‖ * normPowerHessian N 1 x (b i) (b i) +
        deriv (deriv w) ‖x‖ * (normPowerGradient N 1 x (b i)) ^ 2 := by
    intro i
    simp only [radialHessian, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, (radial_fderiv_hasFDerivAt hx hw).fderiv,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htraceH, htraceG]
  simp only [div_eq_mul_inv, mul_one]
  ring

/-- A radial representative of the genuine angular Newton integral along any
unit direction. The unit direction is data, not a symmetry assumption. -/
def shellProfile {N : ℕ} (s : ℝ) (θ : UnitSphere N) (r : ℝ) : ℝ :=
  kernelShell N (r • θ.1) s

/-- Radiality holds everywhere from the proved actual angular invariance. -/
theorem kernelShell_eq_shellProfile {N : ℕ} (hN : 3 ≤ N) (s : ℝ)
    (θ : UnitSphere N) (x : Space N) :
    kernelShell N x s = shellProfile s θ ‖x‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  change kernelShell N x s = kernelShell N (‖x‖ • θ.1) s
  apply kernelShell_eq_of_norm_eq hN (s := s)
  simp only [norm_smul, Real.norm_eq_abs, abs_norm, hθ, mul_one]

/-- C2 scalar regularity is obtained from the actual off-shell integral. -/
theorem shellProfile_contDiffAt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≠ s) (θ : UnitSphere N) :
    ContDiffAt ℝ 2 (shellProfile s θ) r := by
  have hx : ‖r • θ.1‖ ≠ s := by
    rw [norm_positive_smul_sphere θ hr]
    exact hrs
  have hspace : ContDiffAt ℝ 2 (fun x : Space N => kernelShell N x s) (r • θ.1) :=
    (kernelShell_harmonicAt hN hs hx).1
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • θ.1) r := by
    exact (contDiffAt_id : ContDiffAt ℝ 2 (fun t : ℝ => t) r).smul_const θ.1
  have hcomp := hspace.comp r hline
  change ContDiffAt ℝ 2 (shellProfile s θ) r at hcomp
  exact hcomp

/-- G1.1's radial harmonic differential equation is derived for the actual
original Gamma angular integral on both positive-radius open components. -/
theorem shellProfile_ode {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≠ s) (θ : UnitSphere N) :
    deriv (deriv (shellProfile s θ)) r + ((N : ℝ) - 1) / r * deriv (shellProfile s θ) r = 0 := by
  have hn : ‖r • θ.1‖ = r := norm_positive_smul_sphere θ hr
  have hx : r • θ.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have hxsh : ‖r • θ.1‖ ≠ s := by rw [hn]; exact hrs
  have hw : ContDiffAt ℝ 2 (shellProfile s θ) ‖r • θ.1‖ := by
    rw [hn]
    exact shellProfile_contDiffAt hN hs hr hrs θ
  have heq : (fun x : Space N => kernelShell N x s) = fun x => shellProfile s θ ‖x‖ :=
    funext (kernelShell_eq_shellProfile hN s θ)
  have h := (kernelShell_harmonicAt hN hs hxsh).2.eq_of_nhds
  rw [heq, radial_laplacian hx hw, hn] at h
  exact h

end TfcTf000.NewtonRadialHarmonic
end S06
