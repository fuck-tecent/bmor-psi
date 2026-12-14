import Conjectures.Tfc.Tf028.AlphaZeroBall
import Conjectures.Tfc.Tf028.AlphaZeroPolar
import Conjectures.Tfc.Tf028.NewtonAngular
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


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

noncomputable section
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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual interior ball finite-part convolution

F040, original (6.2)-(6.3). The truncated singular row is proved integrable
by its literal cutoff and finite ball support. The existing actual polar
pullback and Fubini give the angular-first integral; the scalar radial row
is the proved integral of 1/r between the cutoff and the actual ray distance.
Opposite rays, including the actual S^0 measure, then give the source's
explicit logarithmic finite part. No representation or convergence oracle
is used. The interior indicator trial and its pairing/restoration remain
separate consumers of this formula.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def cutoffBallIntegrand (N : ℕ) (R delta : ℝ) (x : Space N) : Profile N :=
  {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R}.indicator
    (fun z => ‖z‖ ^ (-(N : ℝ)))

def cutoffBallIntegral (N : ℕ) (R delta : ℝ) (x : Space N) : ℝ :=
  ∫ z, cutoffBallIntegrand N R delta x z ∂lebesgue N

def ballFinitePart (N : ℕ) (R delta : ℝ) (x : Space N) : ℝ :=
  firstCoefficient N * TfcTf000.ballIndicator N R x +
    (cutoffBallIntegral N R delta x - sphereCoefficient N * Real.log (1 / delta) *
      TfcTf000.ballIndicator N R x) / sphereCoefficient N

theorem cutoffBallIntegrand_measurable (N : ℕ) (R delta : ℝ) (x : Space N) :
    Measurable (cutoffBallIntegrand N R delta x) := by
  have hS : MeasurableSet {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const)
  exact (measurable_norm.pow_const _).indicator hS

/-- The cutoff is positive and the literal translated ball has finite support;
these facts pay whole-row integrability before the polar change of variables. -/
theorem cutoffBallIntegrand_integrable {N : ℕ} {R delta : ℝ} (hd : 0 < delta)
    (x : Space N) : Integrable (cutoffBallIntegrand N R delta x) (lebesgue N) := by
  let C : ℝ := delta ^ (-(N : ℝ))
  let L : ℝ := ‖x‖ + R + 1
  have hC : 0 ≤ C := Real.rpow_nonneg hd.le _
  have hmajor : Integrable (fun z => C * TfcTf000.ballIndicator N L z) (lebesgue N) :=
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 L)).const_mul C
  apply hmajor.mono' (cutoffBallIntegrand_measurable N R delta x).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  by_cases hz : delta < ‖z‖ ∧ ‖x - z‖ < R
  · have htriangle : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc
        _ = ‖x - (x - z)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hzL : z ∈ Metric.ball (0 : Space N) L := by
      simp only [Metric.mem_ball, dist_zero_right]
      dsimp only [L]
      linarith
    have hpower : ‖z‖ ^ (-(N : ℝ)) ≤ C :=
      Real.rpow_le_rpow_of_nonpos hd hz.1.le (neg_nonpos.mpr (Nat.cast_nonneg N))
    have hS : z ∈ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
    have hc : cutoffBallIntegrand N R delta x z = ‖z‖ ^ (-(N : ℝ)) :=
      indicator_of_mem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
    rw [hc, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      TfcTf000.ballIndicator, indicator_of_mem hzL, mul_one]
    exact hpower
  · have hb : 0 ≤ TfcTf000.ballIndicator N L z := by
      by_cases hzb : z ∈ Metric.ball (0 : Space N) L
      · simp only [TfcTf000.ballIndicator, indicator_of_mem hzb, zero_le_one]
      · simp only [TfcTf000.ballIndicator, indicator_of_notMem hzb, le_refl]
    have hS : z ∉ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
    have hc : cutoffBallIntegrand N R delta x z = 0 :=
      indicator_of_notMem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
    rw [hc, norm_zero]
    exact mul_nonneg hC hb

/-- Binding to the literal source cutoff convolution, including the unchanged
open cutoff and actual translated ball indicator. -/
theorem cutoffBallIntegral_eq_literal (N : ℕ) (R delta : ℝ) (x : Space N) :
    cutoffBallIntegral N R delta x =
      ∫ z in {z : Space N | delta < ‖z‖},
        ‖z‖ ^ (-(N : ℝ)) * TfcTf000.ballIndicator N R (x - z) ∂lebesgue N := by
  rw [cutoffBallIntegral, ← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hd : delta < ‖z‖ <;> by_cases hb : ‖x - z‖ < R <;>
    simp [cutoffBallIntegral, cutoffBallIntegrand, TfcTf000.ballIndicator,
      Metric.mem_ball, dist_zero_right, hd, hb]

private theorem integral_radial_weight (n : ℕ) (g : ℝ → ℝ) :
    (∫ s : Ioi (0 : ℝ), g s ∂Measure.volumeIoiPow n) =
      ∫ s in Ioi (0 : ℝ), s ^ n * g s := by
  unfold Measure.volumeIoiPow
  change (∫ s : Ioi (0 : ℝ), g s
      ∂(volume.comap Subtype.val).withDensity
        (fun s => (Real.toNNReal (s.1 ^ n) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const n).real_toNNReal]
  calc
    (∫ s : Ioi (0 : ℝ), Real.toNNReal (s.1 ^ n) • g s
        ∂volume.comap Subtype.val) =
        ∫ s : Ioi (0 : ℝ), s.1 ^ n * g s ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s => by
        change Real.toNNReal (s.1 ^ n) • g s.1 = s.1 ^ n * g s.1
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.2.out.le n), smul_eq_mul])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ n * g s)

/-- The paid polar pullback is integrated in the angular-first order needed
for the actual nonradial translated cutoff row. -/
theorem integral_eq_angular_polar {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    (∫ z, f z ∂lebesgue N) =
      ∫ theta : UnitSphere N,
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * f (r • theta.1)) ∂angularMeasure N := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hprod := polar_integrable hN hf
  calc
    (∫ z, f z ∂lebesgue N) =
        ∫ z : ({(0 : Space N)}ᶜ : Set (Space N)), f z
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, finrank_euclideanSpace_fin] using h
    _ = ∫ theta : UnitSphere N, (∫ r : Ioi (0 : ℝ),
          f (r.1 • theta.1) ∂Measure.volumeIoiPow (N - 1)) ∂angularMeasure N := by
      simpa only [polarIntegrand_apply] using integral_prod (polarIntegrand N f) hprod
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun theta =>
        integral_radial_weight (N - 1) (fun r => f (r • theta.1))

theorem cutoffBall_radial_row {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) (theta : UnitSphere N) :
    (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * cutoffBallIntegrand N R delta x (r • theta.1)) =
      Real.log (backwardRayDistance R x theta) - Real.log delta := by
  let d := backwardRayDistance R x theta
  have hdpos : 0 < d := backwardRayDistance_pos hR hx theta
  have hdd : delta < d := backwardRayDistance_gt_clearance hR hx theta hd.le hdx
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Ioo delta d).indicator (fun r : ℝ => r⁻¹) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change r ^ (N - 1) * cutoffBallIntegrand N R delta x (r • theta.1) =
        (Ioo delta d).indicator (fun r : ℝ => r⁻¹) r
      have hrpos : 0 < r := hr
      have hn := norm_positive_smul_sphere theta hrpos
      have hball := norm_sub_smul_lt_radius_iff hR hx theta hrpos.le
      by_cases hcut : r ∈ Ioo delta d
      · have hδ : delta < ‖r • theta.1‖ := by rw [hn]; exact hcut.1
        have hB : ‖x - r • theta.1‖ < R := hball.mpr hcut.2
        have hS : r • theta.1 ∈ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := ⟨hδ, hB⟩
        have hc : cutoffBallIntegrand N R delta x (r • theta.1) =
            ‖r • theta.1‖ ^ (-(N : ℝ)) :=
          indicator_of_mem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
        rw [hc, hn, indicator_of_mem hcut]
        rw [← Real.rpow_natCast, Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hrpos]
        convert Real.rpow_neg_one r using 1 <;> ring
      · have hnot : ¬(delta < ‖r • theta.1‖ ∧ ‖x - r • theta.1‖ < R) := by
          intro h
          apply hcut
          exact ⟨by simpa only [hn] using h.1, hball.mp h.2⟩
        have hS : r • theta.1 ∉ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hnot
        have hc : cutoffBallIntegrand N R delta x (r • theta.1) = 0 :=
          indicator_of_notMem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
        simp only [hc, indicator_of_notMem hcut, mul_zero]
    _ = ∫ r in Ioo delta d, r⁻¹ := by
      rw [setIntegral_indicator measurableSet_Ioo]
      have hsub : Ioo delta d ⊆ Ioi (0 : ℝ) := fun r hr => hd.trans hr.1
      rw [inter_eq_right.mpr hsub]
    _ = Real.log (d / delta) := by
      have h := integral_inv_of_pos hd hdpos
      rw [intervalIntegral.integral_of_le hdd.le, integral_Ioc_eq_integral_Ioo] at h
      exact h
    _ = _ := Real.log_div hdpos.ne' hd.ne'

/-- Exact actual cutoff row, obtained only after its whole-space integrability,
the actual polar map and radial log integral have been paid. -/
theorem cutoffBallIntegral_exact {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) :
    cutoffBallIntegral N R delta x =
      sphereCoefficient N * (Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 - Real.log delta) := by
  rw [cutoffBallIntegral, integral_eq_angular_polar hN (cutoffBallIntegrand_integrable hd x)]
  calc
    _ = ∫ theta : UnitSphere N,
        (Real.log (backwardRayDistance R x theta) - Real.log delta) ∂angularMeasure N :=
      integral_congr_ae (Eventually.of_forall (cutoffBall_radial_row hN hR hd hx hdx))
    _ = _ := by
      rw [integral_sub (backwardRayLog_integrable hR hx) (integrable_const _),
        integral_const, smul_eq_mul, backwardRayLog_average hN hR hx,
        angularMeasure_mass_allN hN]
      ring

/-- The source's actual finite-part convolution has the explicit all-N
interior log value, already constant for every sufficiently small cutoff. -/
theorem ballFinitePart_interior {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) :
    ballFinitePart N R delta x = firstCoefficient N + Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 := by
  have hB : x ∈ Metric.ball (0 : Space N) R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  simp only [ballFinitePart, TfcTf000.ballIndicator, indicator_of_mem hB, mul_one,
    cutoffBallIntegral_exact hN hR hd hx hdx, one_div, Real.log_inv]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

end TfcTf000.AlphaZero
end
end
