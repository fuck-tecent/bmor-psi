import Conjectures.Tfc.Tf039.AlphaZeroPolar
import Conjectures.Tfc.Tf039.NewtonRepresentation
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual Newton angular integral is radial

F027, the invariance and off-shell integrability inputs in original G1.1.
The angular measure's rotation invariance is proved from its actual cone
definition and the original volume's invariance under linear isometries.
The actual angular integral is consequently radial. No radiality, Newton
shell value, harmonic identity, or equal-radius integrability is an oracle.
The remaining derivative interchange, radial harmonic classification and
equal-radius cap estimate are explicitly outside this supporting module.
-/

noncomputable section

open Set MeasureTheory
open scoped Pointwise Topology

namespace TfcTf000.NewtonAngular

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

/-- The genuine restriction of an orthogonal map to the unit sphere. -/
def sphereMap {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N) : UnitSphere N ≃ₜ UnitSphere N :=
  e.toHomeomorph.subtype (fun x => by
    simp only [Metric.mem_sphere, dist_zero_right]
    change (‖x‖ = 1) ↔ (‖e x‖ = 1)
    rw [e.norm_map])

theorem sphereMap_apply_coe {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (θ : UnitSphere N) : (sphereMap e θ).1 = e θ.1 := rfl

theorem sphereMap_symm_apply_coe {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (θ : UnitSphere N) : ((sphereMap e).symm θ).1 = e.symm θ.1 := rfl

private theorem angularCone_preimage {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (S : Set (UnitSphere N)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' S)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [← hxy]
    change e (r • θ.1) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' S)
    rw [e.map_smul]
    apply Set.smul_mem_smul hr
    exact ⟨sphereMap e θ, hθ, sphereMap_apply_coe e θ⟩
  · intro hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨θ, hθ, rfl⟩ := hy
    apply Set.mem_smul.mpr
    refine ⟨r, hr, e.symm θ.1, ?_, ?_⟩
    · refine ⟨(sphereMap e).symm θ, ?_, sphereMap_symm_apply_coe e θ⟩
      change sphereMap e ((sphereMap e).symm θ) ∈ S
      simpa only [Homeomorph.apply_symm_apply] using hθ
    · apply e.injective
      simpa only [e.map_smul, e.apply_symm_apply] using hxy

/-- The actual angular measure is preserved; this is not an extra hypothesis. -/
theorem sphereMap_measurePreserving {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N) :
    MeasurePreserving (sphereMap e) (angularMeasure N) (angularMeasure N) := by
  refine ⟨(sphereMap e).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (sphereMap e).measurable hS]
  change (lebesgue N).toSphere (sphereMap e ⁻¹' S) = (lebesgue N).toSphere S
  rw [Measure.toSphere_apply' _ ((sphereMap e).measurable hS),
    Measure.toSphere_apply' _ hS, angularCone_preimage]
  have he : MeasurePreserving e (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact e.measurePreserving
  rw [he.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding]

theorem angular_integral_comp {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (f : UnitSphere N → ℝ) :
    (∫ θ, f (sphereMap e θ) ∂angularMeasure N) = ∫ θ, f θ ∂angularMeasure N :=
  (sphereMap_measurePreserving e).integral_comp (sphereMap e).measurableEmbedding f

/-- Orthogonal invariance of the literal Gamma kernel, including its null origin. -/
theorem kernel_isometry {N : ℕ} (hN : 3 ≤ N) (e : Space N ≃ₗᵢ[ℝ] Space N)
    (x : Space N) : rieszKernel N 2 (e x) = rieszKernel N 2 x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  rw [rieszKernel_eq_norm_rpow hNr]
  simp only [e.norm_map]

/-- This invariance is proved for the actual angular integral. -/
theorem kernelShell_isometry {N : ℕ} (hN : 3 ≤ N) (e : Space N ≃ₗᵢ[ℝ] Space N)
    (x : Space N) (s : ℝ) : kernelShell N (e x) s = kernelShell N x s := by
  unfold kernelShell
  rw [← angular_integral_comp e (fun θ => rieszKernel N 2 (e x - s • θ.1))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun θ => by
    change rieszKernel N 2 (e x - s • (sphereMap e θ).1) = rieszKernel N 2 (x - s • θ.1)
    rw [sphereMap_apply_coe, ← e.map_smul, ← e.map_sub, kernel_isometry hN e])

/-- The source's radiality assertion follows from an actual orthogonal reflection. -/
theorem kernelShell_eq_of_norm_eq {N : ℕ} (hN : 3 ≤ N) {x y : Space N}
    (hxy : ‖x‖ = ‖y‖) (s : ℝ) : kernelShell N x s = kernelShell N y s := by
  let e : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have he : e x = y := Submodule.reflection_sub hxy
  calc
    kernelShell N x s = kernelShell N (e x) s := (kernelShell_isometry hN e x s).symm
    _ = kernelShell N y s := by rw [he]

/-- Off the shell, the pole is excluded pointwise and the integrand is continuous. -/
theorem shell_integrand_continuous {N : ℕ} (hN : 3 ≤ N) {x : Space N}
    {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    Continuous (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hne : ∀ θ : UnitSphere N, x - s • θ.1 ≠ 0 := by
    intro θ hθ
    apply hxs
    rw [sub_eq_zero.mp hθ, norm_positive_smul_sphere θ hs]
  have hz : Continuous (fun θ : UnitSphere N => x - s • θ.1) :=
    continuous_const.sub (continuous_subtype_val.const_smul s)
  have hp : Continuous (fun θ : UnitSphere N =>
      ‖x - s • θ.1‖ ^ (2 - (N : ℝ))) :=
    hz.norm.rpow_const (fun θ => Or.inl (norm_ne_zero_iff.mpr (hne θ)))
  have heq : (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) =
      fun θ : UnitSphere N => rieszConstant N 2 * ‖x - s • θ.1‖ ^ (2 - (N : ℝ)) := by
    funext θ
    exact congrFun (rieszKernel_eq_norm_rpow hNr) (x - s • θ.1)
  rw [heq]
  exact hp.const_mul (rieszConstant N 2)

/-- Finite angular integrability is proved off the shell. Equal radii still
require the separate singular cap estimate from G1.1. -/
theorem shell_integrand_integrable {N : ℕ} (hN : 3 ≤ N) {x : Space N}
    {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    Integrable (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) (angularMeasure N) :=
  (shell_integrand_continuous hN hs hxs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end TfcTf000.NewtonAngular
end
end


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
