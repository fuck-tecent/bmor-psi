import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Conjectures.Tfc.Tf008.Pack03
import Conjectures.Tfc.Tf008.Pack04

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Exact radial variation spaces for TF007

Only regularity, the regular-origin slope and the three original finite
weighted suprema enter the differential input. A finite common nonnegative
bound is equivalent to the finite sum of these nonnegative suprema. The raw
profile on negative radii has no meaning; evenProfile gives its actual radial
extension and the right profile derivatives at nonnegative radii.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelSpaces

open TfcTf000.NewtonRepresentation

def evenProfile (Z : ℝ → ℝ) (r : ℝ) : ℝ := Z |r|

/-- The literal regular radial C2 differential input on R^N. -/
structure OriginalRadialVariation (N : ℕ) (m : ℝ) (Z : ℝ → ℝ) : Prop where
  radial_regular : ContDiff ℝ 2 (fun x : Space N => Z ‖x‖)
  origin_slope : deriv (evenProfile Z) 0 = 0
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0,
    (1 + r) ^ m * |Z r| ≤ C ∧
    (1 + r) ^ (m + 1) * |deriv (evenProfile Z) r| ≤ C ∧
    (1 + r) ^ (m + 2) * |deriv (deriv (evenProfile Z)) r| ≤ C

/-- A physical working profile. Its regularity is derived from the original
radial C2 input, rather than being added to that input. -/
structure WeightedC2Variation (m : ℝ) (z : ℝ → ℝ) : Prop where
  regular : ContDiff ℝ 2 z
  origin_slope : deriv z 0 = 0
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0,
    (1 + r) ^ m * |z r| ≤ C ∧
    (1 + r) ^ (m + 1) * |deriv z r| ≤ C ∧
    (1 + r) ^ (m + 2) * |deriv (deriv z) r| ≤ C

/-- The weaker source corollary has no derivative input. -/
structure WeightedContinuousVariation (sigma : ℝ) (Z : ℝ → ℝ) : Prop where
  continuous : ContinuousOn Z (Ici (0 : ℝ))
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, (1 + r) ^ sigma * |Z r| ≤ C

/-- The physical Jacobi equation, for an explicitly supplied coefficient.
No endpoint limit or sign is included in this definition. -/
def JacobiEquation (n : ℝ) (a z : ℝ → ℝ) : Prop :=
  ∀ r > 0, deriv (deriv z) r + (n - 1) * deriv z r / r + a r * z r = 0

theorem evenProfile_of_nonneg (Z : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    evenProfile Z r = Z r := by simp only [evenProfile, abs_of_nonneg hr]

theorem evenProfile_zero (Z : ℝ → ℝ) : evenProfile Z 0 = Z 0 := by
  simp only [evenProfile, abs_zero]

/-- Actual ambient radial regularity pays C2 of the even physical profile. -/
theorem evenProfile_contDiff {N : ℕ} {Z : ℝ → ℝ}
    (hZ : ContDiff ℝ 2 (fun x : Space N => Z ‖x‖)) (theta : UnitSphere N) :
    ContDiff ℝ 2 (evenProfile Z) := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hray : ContDiff ℝ 2 (fun r : ℝ => r • theta.1) := by fun_prop
  convert hZ.comp hray using 1
  funext r
  simp only [Function.comp_def, evenProfile, norm_smul, Real.norm_eq_abs, htheta, mul_one]

/-- Exact original-to-working-space consumer; nothing about the Jacobi
solution or its tail is presumed. -/
theorem OriginalRadialVariation.toWeighted {N : ℕ} {m : ℝ} {Z : ℝ → ℝ}
    (hZ : OriginalRadialVariation N m Z) (theta : UnitSphere N) :
    WeightedC2Variation m (evenProfile Z) := by
  refine ⟨evenProfile_contDiff hZ.radial_regular theta, hZ.origin_slope, ?_⟩
  obtain ⟨C, hC, hb⟩ := hZ.bounded
  refine ⟨C, hC, ?_⟩
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using hb r hr

/-- The finite weighted supremum gives the actual physical power bound. -/
theorem weighted_bound_norm_le_rpow {m : ℝ} {f : ℝ → ℝ} {C r : ℝ}
    (hm : 0 ≤ m) (hb : (1 + r) ^ m * |f r| ≤ C) (hr : 0 < r) :
    ‖f r‖ ≤ C * r ^ (-m) := by
  have hpw : r ^ m ≤ (1 + r) ^ m :=
    Real.rpow_le_rpow hr.le (by linarith) hm
  have h : r ^ m * |f r| ≤ C :=
    (mul_le_mul_of_nonneg_right hpw (abs_nonneg _)).trans hb
  rw [Real.norm_eq_abs, Real.rpow_neg hr.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mpr
  simpa only [mul_comm] using h

/-- The zero limit is a consequence of the weight, not a target premise. -/
theorem weighted_bound_tendsto_zero {m : ℝ} {f : ℝ → ℝ} (hm : 0 < m)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, (1 + r) ^ m * |f r| ≤ C) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hb
  have hpow : Tendsto (fun r : ℝ => C * r ^ (-m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hm).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg (f r))) _ hpow
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact weighted_bound_norm_le_rpow hm.le (hbound r hr.le) hr

/-- All three source limits are derived from the actual three finite weights. -/
theorem WeightedC2Variation.tendsto_zero {m : ℝ} {z : ℝ → ℝ}
    (hz : WeightedC2Variation m z) (hm : 0 < m) :
    Tendsto z atTop (𝓝 0) ∧ Tendsto (deriv z) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv z)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := hz.bounded
  exact ⟨weighted_bound_tendsto_zero hm ⟨C, hC, fun r hr => (hb r hr).1⟩,
    weighted_bound_tendsto_zero (by linarith : 0 < m + 1)
      ⟨C, hC, fun r hr => (hb r hr).2.1⟩,
    weighted_bound_tendsto_zero (by linarith : 0 < m + 2)
      ⟨C, hC, fun r hr => (hb r hr).2.2⟩⟩

/-- The exact variation class is closed under the center normalization scalar. -/
theorem WeightedC2Variation.const_mul {m : ℝ} {z : ℝ → ℝ}
    (hz : WeightedC2Variation m z) (c : ℝ) :
    WeightedC2Variation m (fun r => c * z r) := by
  refine ⟨contDiff_const.mul hz.regular, ?_, ?_⟩
  · simp only [deriv_const_mul_field, hz.origin_slope, mul_zero]
  · obtain ⟨C, hC, hb⟩ := hz.bounded
    refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
    intro r hr
    have h := hb r hr
    simp only [deriv_const_mul_field', deriv_const_mul_field, abs_mul]
    refine ⟨?_, ?_, ?_⟩
    · calc
        (1 + r) ^ m * (|c| * |z r|) = |c| * ((1 + r) ^ m * |z r|) := by ring
        _ ≤ |c| * C := mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
    · calc
        (1 + r) ^ (m + 1) * (|c| * |deriv z r|) =
            |c| * ((1 + r) ^ (m + 1) * |deriv z r|) := by ring
        _ ≤ |c| * C := mul_le_mul_of_nonneg_left h.2.1 (abs_nonneg _)
    · calc
        (1 + r) ^ (m + 2) * (|c| * |deriv (deriv z) r|) =
            |c| * ((1 + r) ^ (m + 2) * |deriv (deriv z) r|) := by ring
        _ ≤ |c| * C := mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg _)

/-- Scaling an actual solution of the physical Jacobi equation preserves it. -/
theorem JacobiEquation.const_mul {n : ℝ} {a z : ℝ → ℝ}
    (hz : JacobiEquation n a z) (c : ℝ) : JacobiEquation n a (fun r => c * z r) := by
  intro r hr
  simp only [deriv_const_mul_field', deriv_const_mul_field]
  calc
    c * deriv (deriv z) r + (n - 1) * (c * deriv z r) / r + a r * (c * z r) =
        c * (deriv (deriv z) r + (n - 1) * deriv z r / r + a r * z r) := by ring
    _ = 0 := by rw [hz r hr, mul_zero]

end TfcTf000.NewtonKernelSpaces
end S01

section S02
/-!
# Harmonicity of the actual Newton shell average off the shell

F027, the differentiation-under-the-angular-integral step in original G1.1.
A genuine smooth compact extension agrees locally with the literal Gamma
kernel at all sphere displacements. Its compact first and second derivatives
provide the uniform integrable bounds. The angular measure is finite, and is
pushed forward only to use the arbitrary-measure smooth convolution theorem.
No spherical mean identity, shell harmonicity, origin bound, density bound,
or compact support of an original profile is an additional hypothesis.
Radial harmonic classification and the equal-radius singular cap estimate
remain distinct unpaid G1.1 steps.
-/



open Set Filter MeasureTheory InnerProductSpace Laplacian Metric
open scoped Topology Convolution

namespace TfcTf000.NewtonShellHarmonic

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

private def angularAverage {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : ℝ) (g : Space N → F) (x : Space N) : F :=
  ∫ θ : UnitSphere N, g (x - s • θ.1) ∂angularMeasure N

private theorem angular_row_integrable {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Space N → F}
    (hg : Continuous g) (s : ℝ) (x : Space N) :
    Integrable (fun θ : UnitSphere N => g (x - s • θ.1)) (angularMeasure N) := by
  have hz : Continuous (fun θ : UnitSphere N => x - s • θ.1) :=
    continuous_const.sub (continuous_subtype_val.const_smul s)
  exact (hg.comp hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Differentiation is paid by a constant bound on the actual compact
first derivative, integrated against the actual finite angular measure. -/
private theorem angularAverage_hasFDerivAt {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Space N → F} (hcg : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (s : ℝ) (x : Space N) :
    HasFDerivAt (angularAverage s g)
      (∫ θ : UnitSphere N, fderiv ℝ g (x - s • θ.1) ∂angularMeasure N) x := by
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hcg.fderiv ℝ).exists_bound_of_continuous hD
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := univ) (bound := fun _ : UnitSphere N => C)
    (F := fun x θ => g (x - s • θ.1))
    (F' := fun x θ => fderiv ℝ g (x - s • θ.1)) (by simp)
  · exact Eventually.of_forall (fun y => (angular_row_integrable hg.continuous s y).aestronglyMeasurable)
  · exact angular_row_integrable hg.continuous s x
  · exact (angular_row_integrable hD s x).aestronglyMeasurable
  · exact Eventually.of_forall (fun θ y _ => hC (y - s • θ.1))
  · exact integrable_const C
  · apply Eventually.of_forall
    intro θ y _
    have h := ((hg.differentiable one_ne_zero) (y - s • θ.1)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (s • θ.1))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h

/-- Smoothness uses an actual finite pushforward of the sphere measure.
The reused convolution theorem does not require Haar invariance of that measure. -/
private theorem angularAverage_contDiff {N : ℕ} {g : Space N → ℝ}
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ 2 g) (s : ℝ) :
    ContDiff ℝ 2 (angularAverage s g) := by
  let shift : UnitSphere N → Space N := fun θ => s • θ.1
  have hshift : Measurable shift := (continuous_subtype_val.const_smul s).measurable
  let μ : Measure (Space N) := (angularMeasure N).map shift
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map (angularMeasure N) shift
  have hf : LocallyIntegrable (fun _ : Space N => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).locallyIntegrable
  have hc := hcg.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hg
  have heq : ((fun _ : Space N => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) =
      angularAverage s g := by
    funext x
    unfold convolution angularAverage
    simp only [ContinuousLinearMap.lsmul_apply, one_smul]
    exact integral_map_of_stronglyMeasurable hshift
      ((hg.continuous.comp (continuous_const.sub continuous_id)).stronglyMeasurable)
  rw [heq] at hc
  exact hc

/-- The trace of the second derivative commutes with this finite integral.
Both derivative integrability premises are proved from compact support. -/
private theorem angularAverage_laplacian {N : ℕ} {g : Space N → ℝ}
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ 2 g) (s : ℝ) (x : Space N) :
    Δ (angularAverage s g) x =
      ∫ θ : UnitSphere N, Δ g (x - s • θ.1) ∂angularMeasure N := by
  classical
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hDg.continuous_fderiv one_ne_zero
  have hint : Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1)) (angularMeasure N) :=
    angular_row_integrable hD2 s x
  have hfirst : ∀ y : Space N, fderiv ℝ (angularAverage s g) y =
      ∫ θ : UnitSphere N, fderiv ℝ g (y - s • θ.1) ∂angularMeasure N :=
    fun y => (angularAverage_hasFDerivAt hcg hg1 s y).fderiv
  have hsecond : HasFDerivAt (fderiv ℝ (angularAverage s g))
      (∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) ∂angularMeasure N) x := by
    apply (angularAverage_hasFDerivAt (hcg.fderiv ℝ) hDg s x).congr_of_eventuallyEq
    exact Eventually.of_forall hfirst
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hint1 : ∀ i : Fin N, Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i))
      (angularMeasure N) := fun i =>
    (ContinuousLinearMap.apply ℝ (Space N →L[ℝ] ℝ) (b i)).integrable_comp hint
  have hint2 : ∀ i : Fin N, Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i) (b i))
      (angularMeasure N) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hint1 i)
  have happly : ∀ i : Fin N,
      (∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) ∂angularMeasure N) (b i) (b i) =
        ∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i) (b i)
          ∂angularMeasure N := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint (b i),
      ContinuousLinearMap.integral_apply (hint1 i) (b i)]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (angularAverage s g) b]
  simp only [iteratedFDeriv_two_apply, hsecond.fderiv, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, happly]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint2 i)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A real smooth compact extension is constructed, with exact kernel equality
on a genuine open annulus. It is a proved construction, not a regularity premise. -/
private theorem exists_compact_kernel_extension {N : ℕ} (hN : 3 ≤ N)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ g : Space N → ℝ, HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      ∀ z : Space N, a < ‖z‖ → ‖z‖ < b → g z = rieszKernel N 2 z := by
  have hb : 0 < b := ha.trans hab
  let inner : ContDiffBump (0 : Space N) :=
    ⟨a / 2, a, by positivity, by linarith⟩
  let outer : ContDiffBump (0 : Space N) :=
    ⟨b, b + 1, hb, by linarith⟩
  let g : Space N → ℝ := fun z => outer z * ((1 - inner z) * rieszKernel N 2 z)
  refine ⟨g, outer.hasCompactSupport.mul_right, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Space N => (0 : ℝ)) 0).congr_of_eventuallyEq
      filter_upwards [inner.eventuallyEq_one] with y hy
      change inner y = 1 at hy
      simp only [g, hy, sub_self, zero_mul, mul_zero]
    · exact outer.contDiffAt.mul
        ((contDiffAt_const.sub inner.contDiffAt).mul (rieszKernel_harmonicAt hN hz).1)
  · intro z hza hzb
    have ho : outer z = 1 := outer.one_of_mem_closedBall (by
      change z ∈ closedBall (0 : Space N) b
      simpa only [mem_closedBall, dist_zero_right] using hzb.le)
    have hi : inner z = 0 := inner.zero_of_le_dist (by
      change a ≤ dist z (0 : Space N)
      simpa only [dist_zero_right] using hza.le)
    simp only [g, ho, hi, sub_zero, one_mul]

/-- Uniform separation from the pole provides the extension and all its
local identities at every displacement in a neighborhood of the given point. -/
private theorem exists_local_kernel_extension {N : ℕ} (hN : 3 ≤ N)
    {x₀ : Space N} {s : ℝ} (hs : 0 < s) (hxs : ‖x₀‖ ≠ s) :
    ∃ δ > 0, ∃ g : Space N → ℝ, HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      ∀ x ∈ ball x₀ δ, ∀ θ : UnitSphere N,
        x - s • θ.1 ≠ 0 ∧ g =ᶠ[𝓝 (x - s • θ.1)] rieszKernel N 2 := by
  let d : ℝ := |‖x₀‖ - s|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxs)
  let δ : ℝ := d / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdδ : d = 4 * δ := by dsimp [δ]; ring
  let R : ℝ := ‖x₀‖ + s + δ + 1
  have hδR : δ < R := by dsimp [R]; linarith [norm_nonneg x₀]
  obtain ⟨g, hcg, hg, hga⟩ := exists_compact_kernel_extension hN hδ hδR
  refine ⟨δ, hδ, g, hcg, hg, ?_⟩
  intro x hx θ
  have hxδ : ‖x - x₀‖ < δ := mem_ball_iff_norm.mp hx
  have hnθ : ‖s • θ.1‖ = s := norm_positive_smul_sphere θ hs
  have hgap : d ≤ ‖x₀ - s • θ.1‖ := by
    simpa only [d, hnθ] using (abs_norm_sub_norm_le x₀ (s • θ.1))
  have htriangle : ‖x₀ - s • θ.1‖ ≤ ‖x - x₀‖ + ‖x - s • θ.1‖ := by
    calc
      ‖x₀ - s • θ.1‖ = ‖(x₀ - x) + (x - s • θ.1)‖ := by congr 1; abel
      _ ≤ ‖x₀ - x‖ + ‖x - s • θ.1‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + ‖x - s • θ.1‖ := by rw [norm_sub_rev x₀ x]
  have hlo : δ < ‖x - s • θ.1‖ := by linarith
  have hxnorm : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
    calc
      ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
  have hupper : ‖x - s • θ.1‖ ≤ ‖x‖ + s := by
    simpa only [hnθ] using (norm_sub_le x (s • θ.1))
  have hhi : ‖x - s • θ.1‖ < R := by dsimp [R]; linarith
  refine ⟨norm_pos_iff.mp (hδ.trans hlo), ?_⟩
  have hlon : ∀ᶠ z : Space N in 𝓝 (x - s • θ.1), δ < ‖z‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hlo
  have hhin : ∀ᶠ z : Space N in 𝓝 (x - s • θ.1), ‖z‖ < R :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hhi
  filter_upwards [hlon, hhin] with z hzl hzh
  exact hga z hzl hzh

/-- The actual Gamma Newton sphere average is harmonic at every point off its
shell. Its harmonicity is derived by differentiating the actual integral. -/
theorem kernelShell_harmonicAt {N : ℕ} (hN : 3 ≤ N) {x : Space N} {s : ℝ}
    (hs : 0 < s) (hxs : ‖x‖ ≠ s) : HarmonicAt (fun y : Space N => kernelShell N y s) x := by
  obtain ⟨δ, hδ, g, hcg, hg, hlocal⟩ := exists_local_kernel_extension hN hs hxs
  have heq : (fun y : Space N => kernelShell N y s) =ᶠ[𝓝 x] angularAverage s g := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    unfold kernelShell angularAverage
    apply integral_congr_ae
    exact Eventually.of_forall (fun θ => (hlocal y hy θ).2.eq_of_nhds.symm)
  have hzero : Δ (angularAverage s g) =ᶠ[𝓝 x] 0 := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    rw [angularAverage_laplacian hcg hg s y]
    change (∫ θ : UnitSphere N, Δ g (y - s • θ.1) ∂angularMeasure N) = 0
    calc
      _ = ∫ _ : UnitSphere N, (0 : ℝ) ∂angularMeasure N := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro θ
        obtain ⟨hne, hsame⟩ := hlocal y hy θ
        have hh : HarmonicAt g (y - s • θ.1) :=
          (harmonicAt_congr_nhds hsame).mpr (rieszKernel_harmonicAt hN hne)
        exact hh.2.eq_of_nhds
      _ = 0 := by simp only [integral_zero]
  exact (harmonicAt_congr_nhds heq).mpr ⟨(angularAverage_contDiff hcg hg s).contDiffAt, hzero⟩

/-- All N >= 3, with both the interior (including the center) and exterior
regions; the singular shell itself has not been removed by an assumption. -/
theorem kernelShell_harmonicOn_offshell {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s) :
    HarmonicOnNhd (fun y : Space N => kernelShell N y s) {x : Space N | ‖x‖ ≠ s} := by
  intro x hx
  exact kernelShell_harmonicAt hN hs hx

end TfcTf000.NewtonShellHarmonic
end S02

section S03
/-!
# The actual Newton angular measure has null poles

F027 / G1.1's equal-radius singular shell. The angular measure is the actual
cone measure of the unchanged Euclidean volume. A singleton's cone lies in
a proper one-dimensional subspace when N>=3; its volume is zero by Haar
measure. This pays the null-pole input rather than postulating a surface
measure with no atoms. Equal-radius integrability is not yet concluded.
-/



open Set MeasureTheory Filter
open scoped Pointwise Topology

namespace TfcTf000.NewtonSphereNull

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Every singleton is null for the actual cone-defined angular measure. -/
theorem angular_singleton_null {N : ℕ} (hN : 3 ≤ N) (θ : UnitSphere N) :
    angularMeasure N {θ} = 0 := by
  have hθnorm : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hθne : θ.1 ≠ 0 := norm_pos_iff.mp (by rw [hθnorm]; norm_num)
  have hline : (ℝ ∙ θ.1 : Submodule ℝ (Space N)) ≠ ⊤ := by
    intro heq
    have hd := congrArg (fun V : Submodule ℝ (Space N) => Module.finrank ℝ V) heq
    rw [finrank_span_singleton hθne, finrank_top] at hd
    have hdim : 1 = N := by
      simpa only [Space, finrank_euclideanSpace, Fintype.card_fin] using hd
    omega
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' ({θ} : Set (UnitSphere N))) ⊆
      (ℝ ∙ θ.1 : Submodule ℝ (Space N)) := by
    intro x hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨η, hη, rfl⟩ := hy
    have hηθ : η = θ := Set.mem_singleton_iff.mp hη
    subst η
    rw [← hxy]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self θ.1)
  have hcNull : lebesgue N (Ioo (0 : ℝ) 1 • (Subtype.val '' ({θ} : Set (UnitSphere N)))) = 0 :=
    measure_mono_null hcone (Measure.addHaar_submodule (lebesgue N) (ℝ ∙ θ.1) hline)
  unfold angularMeasure
  rw [Measure.toSphere_apply' _ (measurableSet_singleton θ), hcNull, mul_zero]

/-- The pole can be excluded a.e. under the original angular measure. -/
theorem angular_ae_ne {N : ℕ} (hN : 3 ≤ N) (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N, η ≠ θ := by
  simpa only [Set.mem_singleton_iff] using
    (measure_eq_zero_iff_ae_notMem.mp (angular_singleton_null hN θ))

/-- At equal radii, the true displacement is nonzero away from that null pole. -/
theorem shell_pole_ne_ae {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N, s • θ.1 - s • η.1 ≠ 0 := by
  filter_upwards [angular_ae_ne hN θ] with η hη
  intro hz
  apply hη
  apply Subtype.ext
  have heq := congrArg (fun x : Space N => s⁻¹ • x) (sub_eq_zero.mp hz)
  have hv : θ.1 = η.1 := by
    simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using heq
  exact hv.symm

end TfcTf000.NewtonSphereNull
end S03

section S04
/-!
# Genuine height differentiation of the Riesz convolution

F044 / TF006, the CS/Cabre--Sire fundamental extension. On an actual
positive-height neighborhood, the literal derivative kernel has a finite
uniform bound. An L1 density pays the differentiation theorem's every
measurability, integrability, pointwise derivative and domination input.
No differentiability or boundary flux of the integral is postulated.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

theorem extendedRieszHeightDerivative_norm {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszHeightDerivative N alpha x y‖ =
      rieszConstant N alpha * ((N : ℝ) - alpha) * y *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  simp only [extendedRieszHeightDerivative, norm_mul, Real.norm_eq_abs,
    abs_of_pos (rieszConstant_pos ha haN), abs_of_neg (sub_neg.mpr haN),
    abs_of_pos hy, abs_of_pos (Real.rpow_pos_of_pos hb _), neg_sub]

theorem extendedRieszHeightDerivative_continuous_row (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Continuous (fun z : Space N => extendedRieszHeightDerivative N alpha (x - z) y) := by
  have hb : Continuous (fun z : Space N => ‖x - z‖ ^ 2 + y ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hc := hb.rpow_const (p := (alpha - (N : ℝ)) / 2 - 1) (fun z =>
    Or.inl (show ‖x - z‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x - z‖ ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg ‖x - z‖, sq_pos_of_pos hy]
      exact this.ne'))
  exact hc.const_mul (rieszConstant N alpha * (alpha - (N : ℝ)) * y)

/-- Uniform on an actual compact interval of positive heights, for EVERY spatial point. -/
theorem extendedRieszHeightDerivative_uniform_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {a b y : ℝ} (ha0 : 0 < a)
    (hy : y ∈ Icc a b) (x : Space N) :
    ‖extendedRieszHeightDerivative N alpha x y‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * b *
        (a ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) := by
  have hy0 : 0 < y := ha0.trans_le hy.1
  have hcoeff : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hbase : a ^ 2 ≤ ‖x‖ ^ 2 + y ^ 2 := by
    have hprod : 0 ≤ (y - a) * (y + a) :=
      mul_nonneg (sub_nonneg.mpr hy.1) (add_nonneg hy0.le ha0.le)
    nlinarith [sq_nonneg ‖x‖]
  have he : (alpha - (N : ℝ)) / 2 - 1 ≤ 0 := by linarith
  have hp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha0) hbase he
  rw [extendedRieszHeightDerivative_norm ha haN x hy0]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) * b *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      exact mul_le_mul_of_nonneg_left hy.2 hcoeff
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg hcoeff (hy0.le.trans hy.2))

set_option maxHeartbeats 1000000 in
/-- The actual convolution derivative, with its actual finite derivative row. -/
theorem rieszExtension_hasDerivAt_height {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszHeightDerivative N alpha (x - z) y * rho z)
      (lebesgue N) ∧
    HasDerivAt (fun t : ℝ => rieszExtension alpha rho x t)
      (∫ z, extendedRieszHeightDerivative N alpha (x - z) y * rho z ∂lebesgue N) y := by
  let a : ℝ := y / 2
  let b : ℝ := y + 1
  let B : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha) * b *
    (a ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)
  let F : ℝ → Space N → ℝ := fun t z => extendedRieszKernel N alpha (x - z) t * rho z
  let F' : ℝ → Space N → ℝ := fun t z =>
    extendedRieszHeightDerivative N alpha (x - z) t * rho z
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hya : a < y := by dsimp [a]; linarith
  have hyb : y < b := by dsimp [b]; linarith
  have hs : Ioo a b ∈ 𝓝 y := Ioo_mem_nhds hya hyb
  have hFmeas : ∀ᶠ t : ℝ in 𝓝 y, AEStronglyMeasurable (F t) (lebesgue N) := by
    filter_upwards [hs] with t ht
    exact (rieszExtension_row_integrable ha haN hrho x (ha0.trans ht.1)).aestronglyMeasurable
  have hFI : Integrable (F y) (lebesgue N) := rieszExtension_row_integrable ha haN hrho x hy
  have hF'meas : AEStronglyMeasurable (F' y) (lebesgue N) :=
    (extendedRieszHeightDerivative_continuous_row N alpha x hy).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂lebesgue N, ∀ t ∈ Ioo a b, ‖F' t z‖ ≤ B * ‖rho z‖ := by
    apply Eventually.of_forall
    intro z t ht
    change ‖extendedRieszHeightDerivative N alpha (x - z) t * rho z‖ ≤ B * ‖rho z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (extendedRieszHeightDerivative_uniform_norm_bound ha haN ha0 ⟨ht.1.le, ht.2.le⟩ (x - z))
      (norm_nonneg _)
  have hBI : Integrable (fun z => B * ‖rho z‖) (lebesgue N) := hrho.norm.const_mul B
  have hdiff : ∀ᵐ z ∂lebesgue N, ∀ t ∈ Ioo a b,
      HasDerivAt (fun r : ℝ => F r z) (F' t z) t := by
    apply Eventually.of_forall
    intro z t ht
    have h := (extendedRieszKernel_hasDerivAt_height N alpha (x - z) (ha0.trans ht.1)).mul_const
      (rho z)
    change HasDerivAt (fun r : ℝ => extendedRieszKernel N alpha (x - z) r * rho z)
      (extendedRieszHeightDerivative N alpha (x - z) t * rho z) t at h
    exact h
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun z => B * ‖rho z‖) (μ := lebesgue N) (x₀ := y) (s := Ioo a b)
    hs hFmeas hFI hF'meas hbound hBI hdiff

theorem rieszExtension_deriv_height {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ => rieszExtension alpha rho x t) y =
      ∫ z, extendedRieszHeightDerivative N alpha (x - z) y * rho z ∂lebesgue N :=
  (rieszExtension_hasDerivAt_height ha haN hrho x hy).2.deriv

end TfcTf000.P2Fractional
end S04

section S05
/-!
# Actual spatial Hessian and weighted PDE of the fundamental kernel

F044 / TF006, CS Section 2.2 and Cabre--Sire Proposition 3.9.
The positive-height squared norm gives genuine first and second Frechet
derivatives at every spatial point. The orthonormal Hessian trace and the
genuine second height derivative give the weighted extension equation.
The original Gamma factor is retained. This is the kernel PDE only:
legitimate differentiation of its L1 convolution is a separate consumer.
-/

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

def extendedRieszSpatialGradient (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) :
    Space N →L[ℝ] ℝ :=
  (rieszConstant N alpha * (alpha - (N : ℝ)) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) • innerSL ℝ x

def extendedRieszSpatialHessian (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  let L : Space N →L[ℝ] (Space N →L[ℝ] ℝ) := innerSL ℝ
  (rieszConstant N alpha * (alpha - (N : ℝ)) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) • L +
  ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x).smulRight
      (innerSL ℝ x)

def extendedRieszHeightSecondDerivative (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * (alpha - (N : ℝ)) *
    ((‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) +
      (alpha - (N : ℝ) - 2) * y ^ 2 *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2))

theorem extendedRieszKernel_hasFDerivAt_spatial (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun z : Space N => extendedRieszKernel N alpha z y)
      (extendedRieszSpatialGradient N alpha x y) x := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (y ^ 2)
  have h := (hd.rpow_const (p := (alpha - (N : ℝ)) / 2) (Or.inl hb.ne')).const_mul
    (rieszConstant N alpha)
  apply h.congr_fderiv
  ext v
  simp only [extendedRieszSpatialGradient, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

theorem extendedRieszKernel_fderiv_spatial (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun z : Space N => extendedRieszKernel N alpha z y) x =
      extendedRieszSpatialGradient N alpha x y :=
  (extendedRieszKernel_hasFDerivAt_spatial N alpha x hy).fderiv

theorem extendedRieszSpatialGradient_hasFDerivAt (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun z : Space N => extendedRieszSpatialGradient N alpha z y)
      (extendedRieszSpatialHessian N alpha x y) x := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (y ^ 2)
  have hc : HasFDerivAt
      (fun z : Space N => rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖z‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1))
      ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x) x := by
    apply ((hd.rpow_const (p := (alpha - (N : ℝ)) / 2 - 1)
      (Or.inl hb.ne')).const_mul (rieszConstant N alpha * (alpha - (N : ℝ)))).congr_fderiv
    ext v
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
    have he : (alpha - (N : ℝ)) / 2 - 1 - 1 = (alpha - (N : ℝ)) / 2 - 2 := by ring
    rw [he]
    ring
  have h := hc.smul
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).hasFDerivAt
  change HasFDerivAt (fun z : Space N => extendedRieszSpatialGradient N alpha z y)
    (extendedRieszSpatialHessian N alpha x y) x at h
  exact h

/-- The actual fderiv is differentiated, not merely the named gradient formula. -/
theorem extendedRieszKernel_fderiv_hasFDerivAt (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fderiv ℝ (fun z : Space N => extendedRieszKernel N alpha z y))
      (extendedRieszSpatialHessian N alpha x y) x := by
  apply (extendedRieszSpatialGradient_hasFDerivAt N alpha x hy).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => extendedRieszKernel_fderiv_spatial N alpha z hy

theorem extendedRieszKernel_iteratedFDeriv_two (N : ℕ) (alpha : ℝ)
    (x v w : Space N) {y : ℝ} (hy : 0 < y) :
    iteratedFDeriv ℝ 2 (fun z : Space N => extendedRieszKernel N alpha z y) x ![v, w] =
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ⟪v, w⟫ +
      rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2) * (⟪x, v⟫ * ⟪x, w⟫) := by
  rw [iteratedFDeriv_two_apply, (extendedRieszKernel_fderiv_hasFDerivAt N alpha x hy).fderiv]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    extendedRieszSpatialHessian, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  change rieszConstant N alpha * (alpha - (N : ℝ)) *
      (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ⟪v, w⟫ +
    (rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
      (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2) * ⟪x, v⟫) * ⟪x, w⟫ = _
  ring

/-- The genuine spatial Laplacian, including its dimension trace coefficient. -/
theorem extendedRieszKernel_laplacian_spatial (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Δ (fun z : Space N => extendedRieszKernel N alpha z y) x =
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * (N : ℝ) +
      rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2) * ‖x‖ ^ 2 := by
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hdiag : ∀ i : Fin N, ⟪b i, b i⟫ = (1 : ℝ) := by
    intro i
    simpa only [ite_true] using (orthonormal_iff_ite.mp b.orthonormal i i)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [extendedRieszKernel_iteratedFDeriv_two N alpha x _ _ hy, hdiag, mul_one, ← sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, b.sum_sq_inner_left]
  ring

theorem extendedRieszHeightDerivative_hasDerivAt (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => extendedRieszHeightDerivative N alpha x t)
      (extendedRieszHeightSecondDerivative N alpha x y) y := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hd : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t ^ 2) (2 * y) y := by
    have hbase := (hasDerivAt_const y (‖x‖ ^ 2)).add ((hasDerivAt_id y).pow 2)
    change HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t ^ 2)
      (0 + (2 : ℝ) * y ^ (1 : ℕ) * 1) y at hbase
    simpa only [pow_one, mul_one, zero_add] using hbase
  have hp := hd.rpow_const (p := (alpha - (N : ℝ)) / 2 - 1) (Or.inl hb.ne')
  have h := ((hasDerivAt_id y).mul hp).const_mul (rieszConstant N alpha * (alpha - (N : ℝ)))
  have he : (fun t : ℝ => extendedRieszHeightDerivative N alpha x t) =
      fun t : ℝ => (rieszConstant N alpha * (alpha - (N : ℝ))) *
        (t * (‖x‖ ^ 2 + t ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) := by
    funext t
    unfold extendedRieszHeightDerivative
    ring
  rw [he]
  apply h.congr_deriv
  unfold extendedRieszHeightSecondDerivative
  have hpow : (alpha - (N : ℝ)) / 2 - 1 - 1 = (alpha - (N : ℝ)) / 2 - 2 := by ring
  rw [hpow]
  simp only [id_eq]
  ring

theorem extendedRieszKernel_deriv_hasDerivAt_height (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun t : ℝ => extendedRieszKernel N alpha x t))
      (extendedRieszHeightSecondDerivative N alpha x y) y := by
  apply (extendedRieszHeightDerivative_hasDerivAt N alpha x hy).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  exact extendedRieszKernel_deriv_height N alpha x (mem_Ioi.mp ht)

theorem extendedRieszKernel_second_deriv_height (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun t : ℝ => extendedRieszKernel N alpha x t)) y =
      extendedRieszHeightSecondDerivative N alpha x y :=
  (extendedRieszKernel_deriv_hasDerivAt_height N alpha x hy).deriv

/-- Actual derivatives of the literal kernel satisfy the weighted equation. -/
theorem extendedRieszKernel_weighted_PDE (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Δ (fun z : Space N => extendedRieszKernel N alpha z y) x +
      deriv (deriv (fun t : ℝ => extendedRieszKernel N alpha x t)) y +
      (1 - alpha) / y * deriv (fun t : ℝ => extendedRieszKernel N alpha x t) y = 0 := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hpow : (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) =
      (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2) * (‖x‖ ^ 2 + y ^ 2) := by
    have he : (alpha - (N : ℝ)) / 2 - 1 = ((alpha - (N : ℝ)) / 2 - 2) + 1 := by ring
    rw [he, Real.rpow_add hb, Real.rpow_one]
  rw [extendedRieszKernel_laplacian_spatial N alpha x hy,
    extendedRieszKernel_second_deriv_height N alpha x hy,
    extendedRieszKernel_deriv_height N alpha x hy]
  unfold extendedRieszHeightSecondDerivative extendedRieszHeightDerivative
  rw [hpow]
  field_simp [hy.ne'] <;> ring

end TfcTf000.P2Fractional
end S05

section S06
/-!
# Exact mass of the literal Poisson kernel at every positive height

F044 / TF006, CS Section 2.3 and Cabre--Sire 3.4. The original Gamma
coefficient is kept fixed. The unit-height Gamma integral and the actual
Haar dilation prove mass one. No Poisson normalization is a premise.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

theorem poissonKernel_pos (N : ℕ) {s : ℝ} (hs : 0 < s)
    (x : Space N) {y : ℝ} (hy : 0 < y) : 0 < poissonKernel N s x y := by
  unfold poissonKernel
  apply mul_pos (mul_pos (poissonConstant_pos (N := N) hs) (Real.rpow_pos_of_pos hy _))
  apply Real.rpow_pos_of_pos
  nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]

theorem poissonKernel_continuous (N : ℕ) (s : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : Space N => poissonKernel N s x y) := by
  have hb : Continuous (fun x : Space N => ‖x‖ ^ 2 + y ^ 2) :=
    (continuous_norm.pow 2).add continuous_const
  have hc := hb.rpow_const (p := -((N : ℝ) + 2 * s) / 2) (fun x =>
    Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x‖ ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
      exact this.ne'))
  exact hc.const_mul (poissonConstant N s * y ^ (2 * s))

theorem poissonKernel_smul (N : ℕ) (s : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    poissonKernel N s (y • x) y = y ^ (-(N : ℝ)) * poissonKernel N s x 1 := by
  have hbase : (y * ‖x‖) ^ 2 + y ^ 2 = y ^ 2 * (‖x‖ ^ 2 + 1) := by ring
  have hp : y ^ (2 * s) * (y ^ 2) ^ (-((N : ℝ) + 2 * s) / 2) =
      y ^ (-(N : ℝ)) := by
    calc
      _ = y ^ (2 * s) * y ^ (2 * (-((N : ℝ) + 2 * s) / 2)) := by
        rw [← Real.rpow_two y, ← Real.rpow_mul hy.le]
      _ = y ^ (2 * s + 2 * (-((N : ℝ) + 2 * s) / 2)) :=
        (Real.rpow_add hy _ _).symm
      _ = _ := by congr 1; ring
  unfold poissonKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy, hbase,
    Real.mul_rpow (sq_nonneg y) (by positivity : 0 ≤ ‖x‖ ^ 2 + 1)]
  simp only [Real.one_rpow, one_pow, mul_one]
  calc
    _ = (y ^ (2 * s) * (y ^ 2) ^ (-((N : ℝ) + 2 * s) / 2)) *
        (poissonConstant N s * (‖x‖ ^ 2 + 1) ^ (-((N : ℝ) + 2 * s) / 2)) := by ring
    _ = _ := by rw [hp]

theorem poissonKernel_inv_smul (N : ℕ) (s : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    poissonKernel N s x y = y ^ (-(N : ℝ)) *
      poissonKernel N s (y⁻¹ • x) 1 := by
  simpa only [smul_smul, mul_inv_cancel₀ hy.ne', one_smul] using
    poissonKernel_smul N s (y⁻¹ • x) hy

theorem poissonKernel_integrable_one (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Space N => poissonKernel N s x 1) (lebesgue N) := by
  have he : -((N : ℝ) + 2 * s) / 2 = -((N : ℝ) / 2 + s) := by ring
  have hrepr : (fun x : Space N => poissonKernel N s x 1) =
      fun x => poissonConstant N s * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) := by
    funext x
    simp only [poissonKernel, Real.one_rpow, one_pow, mul_one]
    rw [add_comm, he]
  rw [hrepr]
  exact (bracketGamma_integrable N hs).const_mul _

theorem poissonKernel_integrable (N : ℕ) {s : ℝ} (hs : 0 < s)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : Space N => poissonKernel N s x y) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have h : Integrable (fun x : Space N =>
      y ^ (-(N : ℝ)) * poissonKernel N s (y⁻¹ • x) 1) (lebesgue N) :=
    ((poissonKernel_integrable_one N hs).comp_smul (inv_ne_zero hy.ne')).const_mul _
  apply h.congr
  exact Eventually.of_forall fun x => (poissonKernel_inv_smul N s x hy).symm

theorem poissonKernel_integral_one (N : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x : Space N, poissonKernel N s x 1 ∂lebesgue N) = 1 := by
  have he : -((N : ℝ) + 2 * s) / 2 = -((N : ℝ) / 2 + s) := by ring
  have hrepr : (fun x : Space N => poissonKernel N s x 1) =
      fun x => poissonConstant N s * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) := by
    funext x
    simp only [poissonKernel, Real.one_rpow, one_pow, mul_one]
    rw [add_comm, he]
  rw [hrepr, integral_const_mul, bracketGamma_integral N hs]
  unfold poissonConstant
  have hGa : Real.Gamma ((N : ℝ) / 2 + s) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) / 2 + s)).ne'
  have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hpi : Real.pi ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hGa, hGs, hpi]

/-- Literal positive-height mass, derived through the canonical Haar measure. -/
theorem poissonKernel_integral (N : ℕ) {s : ℝ} (hs : 0 < s)
    {y : ℝ} (hy : 0 < y) :
    (∫ x : Space N, poissonKernel N s x y ∂lebesgue N) = 1 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  calc
    _ = ∫ x : Space N, y ^ (-(N : ℝ)) *
        poissonKernel N s (y⁻¹ • x) 1 ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => poissonKernel_inv_smul N s x hy
    _ = y ^ (-(N : ℝ)) * (y ^ N *
        (∫ x : Space N, poissonKernel N s x 1 ∂lebesgue N)) := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg
        (lebesgue N) (fun x : Space N => poissonKernel N s x 1) hy.le]
      simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    _ = 1 := by
      rw [poissonKernel_integral_one N hs, mul_one, Real.rpow_neg hy.le,
        Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero N hy.ne')]

end TfcTf000.P2Fractional
end S06

section S07
/-!
# The actual fixed-common-mass minimum

Step 3 of the existing U-P2-MASS proof.  The scalar envelope is proved
using Bernoulli's inequality for the real exponent 0 < beta < 1.  Its
stationary coefficient is derived from the original equation and own-P
identity.  No convexity or fixed-mass minimum is an input assumption.
-/

open MeasureTheory

namespace TfcTf000.P2Mass

/-- The source fixed-mass energy, omitting only the constant mass term. -/
def fixedMassEnergy (params : Parameters) (v : Profile params.N) : ℝ :=
  localLq params.q v / params.q - interaction params v / 4

theorem rpow_tangent_ratio {z B b : ℝ} (hz : 0 ≤ z) (hB : 0 < B)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    z ^ b / B ^ b ≤ 1 + b * (z / B - 1) := by
  have hs : -1 ≤ z / B - 1 := by have := div_nonneg hz hB.le; linarith
  have h := rpow_one_add_le_one_add_mul_self hs hb0 hb1
  have hadd : 1 + (z / B - 1) = z / B := by ring
  rw [hadd, Real.div_rpow hz hB.le] at h
  exact h

/-- The precise scalar minimum, including z=0. -/
theorem scalar_envelope_minimum {q b B D z : ℝ} (hq : 0 < q)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hB : 0 < B) (hD : 0 ≤ D)
    (hz : 0 ≤ z) (hstation : q * b * D = 4 * B) :
    B / q - D / 4 ≤ z / q - D / 4 * (z ^ b / B ^ b) := by
  have ht := rpow_tangent_ratio hz hB hb0 hb1
  have hd := mul_le_mul_of_nonneg_left ht hD
  have hexpand : D * (1 + b * (z / B - 1)) = D + 4 * (z / q - B / q) := by
    field_simp [hB.ne', hq.ne']
    linear_combination (z - B) * hstation
  rw [hexpand] at hd
  nlinarith

/-- All original grounds minimize F at their derived common L2 mass against
every real L2/Lq competitor.  The competitor need not satisfy own-P or the
equation, and no prescribed mass is assumed for the original grounds. -/
theorem ground_fixed_mass_minimizes {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q)
    (hv : AdmissibleFunction params v) (hmass : massL2 v = massL2 u) :
    fixedMassEnergy params u ≤ fixedMassEnergy params v := by
  have hparams := hu.isAdmissible
  have hunz := hu.isPohozaevCompetitor.2.1
  have hAu := hu.isPohozaevCompetitor.1.massL2_pos hunz
  have hBu := localLq_pos hu.isPohozaevCompetitor.1 hparams.q_pos hunz
  have hDu := hu.isPohozaevCompetitor.interaction_pos hparams
  have hAp : 0 < massL2 u ^ massExponent params := Real.rpow_pos_of_pos hAu _
  have hBp : 0 < localLq params.q u ^ beta params := Real.rpow_pos_of_pos hBu _
  have hsharp := ground_sharp_bound hu hp hq hv
  unfold sharpConstant momentProduct at hsharp
  rw [hmass] at hsharp
  have hrewrite : interaction params u /
      (massL2 u ^ massExponent params * localLq params.q u ^ beta params) *
      (massL2 u ^ massExponent params * localLq params.q v ^ beta params) =
      interaction params u *
        (localLq params.q v ^ beta params / localLq params.q u ^ beta params) := by
    field_simp [hAp.ne', hBp.ne']
    <;> ring
  rw [hrewrite] at hsharp
  have hstation : params.q * beta params * interaction params u =
      4 * localLq params.q u := by
    have hB := ground_localLq_eq_beta_interaction hu hp
    nlinarith
  have hscalar := scalar_envelope_minimum hparams.q_pos (beta_pos hparams).le
    (beta_lt_one hparams hq).le hBu hDu.le (localLq_nonneg params.q v) hstation
  unfold fixedMassEnergy
  exact hscalar.trans (by nlinarith [hsharp])

/-- In particular the two actual grounds share the same fixed-mass minimum. -/
theorem original_pair_common_fixed_mass_minimum {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp : params.p = 2) (hq : 4 ≤ params.q) :
    massL2 u = massL2 v ∧ fixedMassEnergy params u = fixedMassEnergy params v ∧
      ∀ w : Profile params.N, AdmissibleFunction params w → massL2 w = massL2 u →
        fixedMassEnergy params u ≤ fixedMassEnergy params w := by
  refine ⟨hu.common_massL2 hv, ?_, ?_⟩
  · unfold fixedMassEnergy
    rw [hu.common_localLq hv, hu.common_interaction hv]
  · intro w hw hm
    exact ground_fixed_mass_minimizes hu hp hq hw hm

end TfcTf000.P2Mass
end S07
