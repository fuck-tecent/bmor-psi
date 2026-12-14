import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part037Gram

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Sphere
section

/-
Modified and combined from openai/math, Apache-2.0 (see LICENSE).
Sources 231fff3d84657fd4e36282e32c099d048bbe6b68,
OAI/LinearAlgebra/SpectralBooks, basenames
TriangleDensity IntervalMoments SphereProjections HemisphereMoments
TriangleMeasure RieszSplit TriangleSpan.
Module port; using the simpler triangle family at the end.
-/

noncomputable section

/-!
# Density of triangle support functions

On the unit sphere of a finite-dimensional real inner product space, the support functions of
triangles with one vertex at the origin span a dense subspace of the continuous real
functions. Gaussian smoothing recovers even moments on hemispheres and shows that the triangle
integrals determine a finite measure.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section

/-- The one-variable profile used to recover the even moments of a hemisphere restriction. -/
noncomputable def gaussianAbsProfile (a : ℝ) : ℝ :=
  ∫ x, |x + a| ∂gaussianReal 0 1

private theorem gaussianAbsProfile_hasDerivAt (a : ℝ) :
    HasDerivAt gaussianAbsProfile (1 - 2 * (gaussianReal 0 1).real (Iic (-a))) a := by
  let μ := gaussianReal 0 1
  let s := Iic (-a)
  let q := s.indicator (fun _ => (2 : ℝ))
  have hms : MeasurableSet s := measurableSet_Iic
  have hq : Integrable q μ := (integrable_const (2 : ℝ)).indicator hms
  have hqint : ∫ x, (1 - q x) ∂μ = 1 - 2 * μ.real s := by
    rw [integral_sub (integrable_const _) hq, integral_indicator hms]
    simp [mul_comm]
  rw [← hqint]
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := fun t x : ℝ => |x + t|)
    (F' := fun x => 1 - q x) (bound := fun _ => (1 : ℝ)) (s := univ)
    univ_mem ?_ ?_ ?_ ?_ (integrable_const 1) ?_).2
  · exact Eventually.of_forall fun t => by fun_prop
  · exact (IsGaussian.integrable_id.add (integrable_const a)).abs
  · exact (integrable_const (1 : ℝ) |>.sub hq).aestronglyMeasurable
  · refine ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul ?_
    intro t ht u hu
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (x + t) (x + u)
  · let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [μ.ae_ne (-a)] with x hx
    have H := (hasDerivAt_id a).const_add x
    rcases lt_or_gt_of_ne hx with hl | hl
    · have hmem : x ∈ s := hl.le
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_neg (show x + a < 0 by linarith)).comp a H
    · have hmem : x ∉ s := not_le_of_gt hl
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_pos (show 0 < x + a by linarith)).comp a H

private theorem stdGaussian_cdf_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t => (gaussianReal 0 1).real (Iic t)) (gaussianPDFReal 0 1 a) a := by
  let p := gaussianPDFReal 0 1
  have hp : Continuous p := by unfold p gaussianPDFReal; fun_prop
  have hpint : Integrable p := integrable_gaussianPDFReal 0 1
  have heq : (fun t => (gaussianReal 0 1).real (Iic t)) =
      fun t => (∫ x in Iic 0, p x) + ∫ x in (0 : ℝ)..t, p x := by
    funext t
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x),
      ← intervalIntegral.integral_Iic_sub_Iic hpint.integrableOn hpint.integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_add _

/-- Differentiating the smoothed absolute value twice gives twice the standard Gaussian density. -/
theorem gaussianAbsProfile_hasDerivAt_deriv (a : ℝ) :
    HasDerivAt (deriv gaussianAbsProfile) (2 * gaussianPDFReal 0 1 a) a := by
  have hdf := funext fun t => (gaussianAbsProfile_hasDerivAt t).deriv
  rw [hdf]
  have h := (hasDerivAt_const a (1 : ℝ)).sub
    (((stdGaussian_cdf_hasDerivAt (-a)).comp a (hasDerivAt_id a).neg).const_mul 2)
  simpa [Function.comp_def, gaussianPDFReal] using! h

theorem gaussianAbsProfile_smooth : ContDiff ℝ ∞ gaussianAbsProfile := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun a => (gaussianAbsProfile_hasDerivAt a).differentiableAt, ?_⟩
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun a => (gaussianAbsProfile_hasDerivAt_deriv a).differentiableAt, ?_⟩
  rw [funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
  unfold gaussianPDFReal
  fun_prop

/-- All even derivatives at the origin detect a moment, including the constant moment. -/
theorem gaussianAbsProfile_even_deriv_ne_zero (j : ℕ) :
    iteratedDeriv (2 * j) gaussianAbsProfile 0 ≠ 0 := by
  cases j with
  | zero =>
    simp only [Nat.mul_zero, iteratedDeriv_zero, gaussianAbsProfile, add_zero]
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply ne_of_gt
    rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) IsGaussian.integrable_id.abs]
    have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by ext x; simp
    simp [hs, measure_compl]
  | succ k =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by omega,
      iteratedDeriv_succ', iteratedDeriv_succ',
      funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
    have hp : (fun a => 2 * gaussianPDFReal 0 1 a) =
        fun a : ℝ => (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-(a^2 / 2)) := by
      funext a
      simp [gaussianPDFReal, div_eq_mul_inv, mul_assoc]
    rw [hp, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
      ← Polynomial.coeff_zero_eq_aeval_zero']
    have hc := Polynomial.coeff_hermite_explicit k 0
    simp at hc
    rw [hc]
    simp [Nat.doubleFactorial_pos _ |>.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Differentiation on compact parameter sets with an integrable signed weight.
The bound on the derivative comes from the continuous kernel on a compact rectangle. -/
private theorem integral_weightedKernel_hasDerivAt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) (K K' : ℝ × X → ℝ)
    (hK : Continuous K) (hK' : Continuous K')
    (hd : ∀ t x, HasDerivAt (fun s => K (s,x)) (K' (t,x)) t) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, w x * K (t,x) ∂μ) (∫ x, w x * K' (a,x) ∂μ) a := by
  let s := Icc (a - 1) (a + 1)
  have hs : s ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod (isCompact_univ (X := X))).bddAbove_image
    (f := fun p : ℝ × X => |K' p|) hK'.abs.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_univ (X := X)).bddAbove_image
    (f := fun x : X => |K (a,x)|) (hK.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w x * K (t,x)) μ :=
    hw.aestronglyMeasurable.mul (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => w x * K (t,x)) (F' := fun t x => w x * K' (t,x))
    (bound := fun x => |w x| * M) hs (.of_forall hm) ?_ ?_ ?_ (hw.abs.mul_const M) ?_).2
  · apply (hw.abs.mul_const N).mono' (hm a)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hN ⟨x, mem_univ _, rfl⟩) (abs_nonneg _)
  · exact hw.aestronglyMeasurable.mul
      (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun x t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨(t,x), ⟨ht, mem_univ _⟩, rfl⟩) (abs_nonneg _)
  · exact ae_of_all _ fun x t _ => (hd t x).const_mul (w x)

/-- The Gaussian averages used in the proof of triangle density determine every even
moment of a bounded continuous projection. An integrable real weight allows signed measures. -/
theorem even_moments_zero_of_gaussianAbsProfile {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) {u : X → ℝ} (hu : Continuous u)
    (hann : ∀ t : ℝ, ∫ x, w x * gaussianAbsProfile (t * u x) ∂μ = 0) (j : ℕ) :
    ∫ x, w x * u x ^ (2 * j) ∂μ = 0 := by
  let K (n : ℕ) (p : ℝ × X) :=
    u p.2 ^ n * iteratedDeriv n gaussianAbsProfile (p.1 * u p.2)
  have hc (n : ℕ) : Continuous (K n) :=
    ((hu.comp continuous_snd).pow n).mul
      ((gaussianAbsProfile_smooth.continuous_iteratedDeriv n (by exact_mod_cast (ENat.natCast_lt_top n).le)).comp
        (continuous_fst.mul (hu.comp continuous_snd)))
  have hz (n : ℕ) : ∀ t : ℝ, ∫ x, w x * K n (t,x) ∂μ = 0 := by
    induction n with
    | zero => simpa [K] using hann
    | succ n ih =>
      intro t
      have hd (a : ℝ) (x : X) : HasDerivAt (fun s => K n (s,x)) (K (n+1) (a,x)) a := by
        have hl := (gaussianAbsProfile_smooth.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
          (a * u x)).hasDerivAt
        convert! ((hl.comp a ((hasDerivAt_id a).mul_const (u x))).const_mul (u x ^ n)) using 1
        simp [K, iteratedDeriv_succ, pow_succ]
        ring
      have H := integral_weightedKernel_hasDerivAt hw (K n) (K (n+1)) (hc n) (hc (n+1)) hd t
      rw [funext ih] at H
      simpa using H.deriv.symm
  have H := hz (2 * j) 0
  simp only [K, zero_mul, ← mul_assoc, integral_mul_const, mul_eq_zero] at H
  exact H.resolve_right (gaussianAbsProfile_even_deriv_ne_zero j)

open scoped RealInnerProductSpace

/-- A finite signed weight on unit vectors annihilating all absolute projections
also annihilates every even power of every linear projection. -/
theorem even_moments_zero_of_abs_projections {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (hw : Integrable w μ) {u : X → E} (hu : Continuous u)
    (hunit : ∀ x, ‖u x‖ = 1) (hann : ∀ g : E, ∫ x, w x * |⟪u x, g⟫| ∂μ = 0)
    (z : E) (j : ℕ) : ∫ x, w x * ⟪u x, z⟫ ^ (2 * j) ∂μ = 0 := by
  apply even_moments_zero_of_gaussianAbsProfile hw (hu.inner continuous_const) _ j
  intro t
  let γ := stdGaussian E
  let F (x : X) (g : E) := w x * |⟪u x, g + t • z⟫|
  have hdist (x : X) : γ.map (innerSL ℝ (u x)) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal]
    simp only [γ, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm, hunit, one_pow, Real.toNNReal_one]
  have hinner (x : X) : w x * gaussianAbsProfile (t * ⟪u x, z⟫) = ∫ g, F x g ∂γ := by
    unfold F gaussianAbsProfile
    rw [← hdist x, integral_map (by fun_prop) (by fun_prop), integral_const_mul]
    simp [inner_add_right, real_inner_smul_right, innerSL_apply_apply ℝ]
  simp_rw [hinner]
  have hFi : Integrable (Function.uncurry F) (μ.prod γ) := by
    refine (hw.abs.mul_prod ((IsGaussian.integrable_id (μ := γ)).norm.add
      (integrable_const ‖t • z‖))).mono' ?_ ?_
    · apply hw.aestronglyMeasurable.comp_fst.mul
      exact ((hu.comp continuous_fst).inner
        (continuous_snd.add continuous_const) (𝕜 := ℝ)).abs.aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      change ‖w p.1 * |⟪u p.1, p.2 + t • z⟫|‖ ≤ |w p.1| * (‖p.2‖ + ‖t • z‖)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ‖u p.1‖ * ‖p.2 + t • z‖ := abs_real_inner_le_norm _ _
        _ = ‖p.2 + t • z‖ := by rw [hunit, one_mul]
        _ ≤ _ := norm_add_le _ _
  rw [integral_integral_swap hFi]
  simp only [F, hann, integral_zero]

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Moment determinacy for measures concentrated on a bounded interval -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- Two finite measures concentrated on a bounded interval and having equal moments
in every natural degree are equal. -/
theorem measure_eq_of_moments_of_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hdom (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      integrableExpSet id ξ = univ :=
    eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc aemeasurable_id hξ
  have hhol (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      AnalyticOnNhd ℂ (complexMGF id ξ) univ := by
    simpa [hdom ξ hξ] using (analyticOnNhd_complexMGF (X := id) (μ := ξ))
  have hder (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) (n : ℕ) :
      iteratedDeriv n (complexMGF id ξ) 0 = ((∫ x, x ^ n ∂ξ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simp [hdom ξ hξ])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal]
  apply Measure.ext_of_complexMGF_id_eq
  apply (hhol μ hμ).eq_of_eventuallyEq (hhol ν hν) (z₀ := 0)
  have hμseries := ((hhol μ hμ) 0 (mem_univ _)).hasFPowerSeriesAt
  have hνseries := ((hhol ν hν) 0 (mem_univ _)).hasFPowerSeriesAt
  simp_rw [hder μ hμ, hm] at hμseries
  simp_rw [hder ν hν] at hνseries
  filter_upwards [hμseries.eventually_hasSum_sub, hνseries.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Determining a sphere measure from half-line projections -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Metric Set
open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The projected laws on closed negative hemispheres determine a finite sphere measure.
The opposite direction recovers the positive hemisphere. -/
theorem sphereMeasure_eq_of_negative_projection (ξ η : Measure (sphere (0 : E) 1))
    [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (h : ∀ z : E, (ξ.restrict {x : (sphere (0 : E) 1) | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : (sphere (0 : E) 1) ↦ ⟪(x : E), z⟫_ℝ)
      = (η.restrict {x : (sphere (0 : E) 1) | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : (sphere (0 : E) 1) ↦ ⟪(x : E), z⟫_ℝ)) :
    ξ = η := by
  let p (z : E) (x : (sphere (0 : E) 1)) := ⟪(x : E), z⟫_ℝ
  have hp (z : E) : Measurable (p z) := (continuous_subtype_val.inner continuous_const).measurable
  have hneg (z : E) : (ξ.map (p z)).restrict (Iic 0) = (η.map (p z)).restrict (Iic 0) := by
    rw [Measure.restrict_map (hp z) measurableSet_Iic, Measure.restrict_map (hp z) measurableSet_Iic]
    simpa [p, preimage, Iic] using h z
  have hpos (z : E) : (ξ.map (p z)).restrict (Ici 0) = (η.map (p z)).restrict (Ici 0) := by
    have H := congrArg (Measure.map (fun t : ℝ ↦ -t)) (h (-z))
    rw [Measure.map_map measurable_neg (hp (-z)), Measure.map_map measurable_neg (hp (-z))] at H
    rw [Measure.restrict_map (hp z) measurableSet_Ici, Measure.restrict_map (hp z) measurableSet_Ici]
    simpa [p, Function.comp_def, preimage, Ici] using H
  have hproj (z : E) : ξ.map (p z) = η.map (p z) := by
    have H := Measure.restrict_union_congr.mpr ⟨hneg z, hpos z⟩
    simpa using H
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext z
  have he (μ : Measure (sphere (0 : E) 1)) : charFun (μ.map Subtype.val) z =
      ∫ x : ℝ, Complex.exp (x * Complex.I) ∂(μ.map (p z)) := by
    rw [charFun_apply,
      integral_map measurable_subtype_coe.aemeasurable (by fun_prop),
      integral_map (hp z).aemeasurable (by fun_prop)]
  rw [he, he, hproj z]

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Recovery of a sphere measure from even moments on hemispheres

On the negative hemisphere for a given projection, the squared projection determines
the projection by the negative square root. Its law is compactly supported, so
its moments determine its law. The scalar projections then determine the measure.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Set
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negativeProjection_eq_of_even_moments
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η] (z : E)
    (hmom : ∀ j : ℕ,
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    (ξ.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) =
    (η.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) := by
  let p (x : Metric.sphere (0 : E) 1) := ⟪(x : E), z⟫
  let H := {x | p x ≤ 0}
  let q := fun x ↦ p x ^ 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hH : MeasurableSet H := measurableSet_le hp measurable_const
  have hq : Measurable q := hp.pow_const 2
  have hbound (μ : Measure (Metric.sphere (0 : E) 1)) :
      ∀ᵐ s ∂μ.map q, s ∈ Icc 0 (‖z‖ ^ 2) := by
    apply (ae_map_iff hq.aemeasurable measurableSet_Icc).2
    refine ae_of_all _ fun x ↦ ⟨sq_nonneg _, ?_⟩
    have hpx : |p x| ≤ ‖z‖ := by simpa [p] using abs_real_inner_le_norm (x : E) z
    simpa only [q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have heq : (ξ.restrict H).map q = (η.restrict H).map q := by
    apply measure_eq_of_moments_of_mem_Icc (hbound _) (hbound _)
    intro j
    rw [integral_map hq.aemeasurable (by fun_prop), integral_map hq.aemeasurable (by fun_prop)]
    simpa only [q, p, H, ← pow_mul] using hmom j
  have hrecover (μ : Measure (Metric.sphere (0 : E) 1)) :
      ((μ.restrict H).map q).map (fun t : ℝ ↦ - Real.sqrt t) = (μ.restrict H).map p := by
    rw [Measure.map_map (by fun_prop) hq]
    refine Measure.map_congr ((ae_restrict_mem hH).mono fun x hx ↦ ?_)
    change -Real.sqrt (p x ^ 2) = p x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  exact (hrecover ξ).symm.trans ((congrArg (Measure.map (fun t : ℝ ↦ -Real.sqrt t)) heq).trans
    (hrecover η))

/-- Even projection moments on all closed hemispheres determine a finite measure
on the sphere. -/
theorem sphereMeasure_eq_of_hemisphere_even_moments [FiniteDimensional ℝ E]
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (hmom : ∀ (z v : E) (j : ℕ),
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    ξ = η := by
  apply sphereMeasure_eq_of_negative_projection
  intro z
  exact negativeProjection_eq_of_even_moments ξ η z (hmom z z)

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Hemisphere projections determined by triangle supports -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_sphere {ρ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure ρ]
    {f : (Metric.sphere (0 : E) 1) → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : (Metric.sphere (0 : E) 1), max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : (Metric.sphere (0 : E) 1) => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]

private theorem abs_projection_hemisphere_eq {μ ν : Measure (Metric.sphere (0 : E) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂μ) =
      ∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂ν := by
  have hinge (b : E) : (∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂μ) =
      ∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂ν := by
    refine tendsto_nhds_unique (hemisphere_hinge_limit μ v b)
      ((hemisphere_hinge_limit ν v b).congr fun a => ?_)
    rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
    have h0 := h (a • v) 0
    simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
    simpa only [real_inner_smul_right, h0] using congrArg
      (· - ∫ x : (Metric.sphere (0 : E) 1), max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) b).symm
  have ha (x : (Metric.sphere (0 : E) 1)) : |⟪(x:E), w⟫| = max 0 ⟪(x:E), w⟫ + max 0 ⟪(x:E), -w⟫ := by
    rw [inner_neg_right]
    rcases le_total 0 ⟪(x:E), w⟫ with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr, abs_of_nonpos, abs_of_nonneg]
  simp_rw [ha]
  rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)), hinge, hinge]

/-- Finite triangle integrals determine every even moment of the projections of
each closed hemisphere restriction. -/
theorem hemisphere_moments_eq_of_triangle_integrals {μ ν : Measure (Metric.sphere (0 : E) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (z v : E) (j : ℕ) :
    (∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂μ) =
    ∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂ν := by
  let H := {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}
  let α := μ.restrict H
  let β := ν.restrict H
  let ρ := α + β
  let : IsFiniteMeasure α := inferInstanceAs (IsFiniteMeasure (μ.restrict H))
  let : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (ν.restrict H))
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (α + β))
  let : α.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite α ρ
  let : β.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite β ρ
  let w (x : (Metric.sphere (0 : E) 1)) := (α.rnDeriv ρ x).toReal - (β.rnDeriv ρ x).toReal
  have hα : α ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hβ : β ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw : Integrable w ρ := by
    have ha := (integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_const (1:ℝ))
    have hb := (integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_const (1:ℝ))
    simpa [w, Pi.sub_def] using ha.sub hb
  have hd {f : (Metric.sphere (0 : E) 1) → ℝ} (hf : Continuous f) :
      (∫ x, w x * f x ∂ρ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    simp only [w, sub_mul]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_sphere hf))
      ((integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_sphere hf)),
      integral_toReal_rnDeriv_mul hα, integral_toReal_rnDeriv_mul hβ]
  have he := even_moments_zero_of_abs_projections (u := fun x : (Metric.sphere (0 : E) 1) => (x:E)) hw
    continuous_subtype_val (fun x => by simp) (fun g => ?_) z j
  · rw [hd (by fun_prop)] at he
    exact sub_eq_zero.mp he
  · rw [hd (by fun_prop)]
    exact sub_eq_zero.mpr (abs_projection_hemisphere_eq h v g)

theorem eq_of_triangle_integrals (μ ν : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν :=
  sphereMeasure_eq_of_hemisphere_even_moments μ ν (hemisphere_moments_eq_of_triangle_integrals h)

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      , add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Uniform density from separation of finite Borel measures -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open Set MeasureTheory
open scoped CompactlySupported

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ P f.toContinuousMap
      map_add' := fun f g ↦ P.map_add _ _
      map_smul' := fun c f ↦ P.map_smul _ _
      monotone' := fun _ _ h ↦ P.monotone h }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc

/-- A family which determines finite Borel measures on a compact Hausdorff
space spans a uniformly dense subspace of the real continuous functions. -/
theorem dense_span_of_separates_measures (S : Set C(X, ℝ))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν) :
    Dense (Submodule.span ℝ S : Set C(X, ℝ)) := by
  intro f
  by_contra hf
  let M := (Submodule.span ℝ S).topologicalClosure
  have hf' : f ∉ M := hf
  obtain ⟨L, c, hM, hfc⟩ := geometric_hahn_banach_closed_point M.convex
    (Submodule.isClosed_topologicalClosure _) hf'
  have hzero (g : C(X, ℝ)) (hg : g ∈ M) : L g = 0 := by
    by_contra h
    have hc := hM ((c / L g) • g) (M.smul_mem _ hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hc
    exact hc.false
  obtain ⟨P, N, hL⟩ := exists_positiveLinearMap_sub L
  obtain ⟨μ, hμ, hP⟩ := exists_measure_of_positiveLinearMap P
  obtain ⟨ν, hν, hN⟩ := exists_measure_of_positiveLinearMap N
  have heq := hsep μ ν fun g hg ↦ by
    rw [hP, hN]
    exact sub_eq_zero.mp ((hL g).symm.trans
      (hzero g ((Submodule.span ℝ S).le_topologicalClosure (Submodule.subset_span hg))))
  have hLf : L f = 0 := by rw [hL, ← hP, ← hN, heq, sub_self]
  have h0 := hM 0 M.zero_mem
  simp only [map_zero] at h0
  exact (h0.trans hfc).ne' hLf

end

section
open scoped RealInnerProductSpace

/-- On a Euclidean sphere, triangular support functions (max of two linear forms and zero)
span densely for the uniform norm. -/
theorem dense_triangles (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Dense (Submodule.span ℝ
      {f | ∃ v w : E, ∀ x : Metric.sphere (0:E) 1,
        (f : C(_, ℝ)) x = max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫}
        : Set C(Metric.sphere (0:E) 1, ℝ)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply dense_span_of_separates_measures
  intro μ ν _ _ h
  apply eq_of_triangle_integrals μ ν
  intro v w
  exact h ⟨fun x => max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫, by fun_prop⟩
    ⟨v,w,fun _ => rfl⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Logistic
section

/-!
# A radial law with logistic marginals

A radial density on `ℝ × ℂ` induces a rotation-invariant planar law with standard logistic
coordinate marginals. Integrals of maxima of affine functions give the costs for two and three
sites.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

namespace Logistic

abbrev Space := ℝ × ℂ

def X : Space → ℝ := Prod.fst
def Y (w : Space) := w.2.re
def plane (w : Space) := loc (X w) (Y w)

def radiusAt (x t : ℝ) := √(x^2+t^2)
def radius (w : Space) := radiusAt (X w) ‖w.2‖

def radial (t : ℝ) :=
  Real.exp (-t) * (1-Real.exp (-t)) / ((1+Real.exp (-t))^3 * (2*π) * t)

def pdf (w : Space) := radial (radius w)

def law : Measure Space := volume.withDensity (fun w => ENNReal.ofReal (pdf w))

lemma radiusAt_nonneg (x t : ℝ) : 0 ≤ radiusAt x t := sqrt_nonneg _

lemma left_le (x t : ℝ) : |x| ≤ radiusAt x t := by
  unfold radiusAt
  rw [le_sqrt (by positivity) (by positivity), sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma right_le (x t : ℝ) : |t| ≤ radiusAt x t := by
  rw [radiusAt, add_comm]
  exact left_le t x

lemma norm_le (w : Space) : ‖w‖ ≤ radius w :=
  max_le (left_le ..) (le_of_abs_le (right_le ..))

lemma radial_nonneg {t} (ht : 0 ≤ t) : 0 ≤ radial t := by
  unfold radial
  have : 0 ≤ 1-Real.exp (-t) := by simpa
  positivity

lemma pdf_nonneg (w) : 0 ≤ pdf w := radial_nonneg (radiusAt_nonneg ..)

lemma radial_le' (t : ℝ) (ht : 0 ≤ t) :
    (1+t)*radial t ≤ Real.exp (-t) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [radial]
  have h : (1+t)*(1-Real.exp (-t)) ≤ 2*t := by
    nlinarith [Real.add_one_le_exp (-t), Real.exp_pos (-t)]
  unfold radial
  rw [← mul_div_assoc, div_le_iff₀ (by positivity),
    mul_left_comm, mul_le_mul_iff_right₀ (by positivity)]
  refine h.trans ?_
  gcongr
  exact (show 2 ≤ 2*π by linarith [two_le_pi]).trans (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by simp [exp_nonneg])))

lemma radial_le (t) (ht : 0 ≤ t) : radial t ≤ rexp (-t) :=
  (le_mul_of_one_le_left (radial_nonneg ht) (show 1 ≤ 1+t by simpa)).trans (radial_le' t ht)

lemma continuous_X : Continuous X := continuous_fst
lemma continuous_Y : Continuous Y := Complex.continuous_re.comp continuous_snd
lemma continuous_radius : Continuous radius :=
  ((continuous_X.pow 2).add (continuous_snd.norm.pow 2)).sqrt

lemma measurable_pdf : Measurable pdf := by
  have r := continuous_radius.measurable
  have e := (Real.continuous_exp.comp continuous_radius.neg).measurable
  exact (e.mul (measurable_const.sub e)).div
    ((((measurable_const.add e).pow_const 3).mul measurable_const).mul r)



lemma integral_law (f : Space → ℝ) :
    ∫ w, f w ∂law = ∫ w, pdf w * f w := by
  simpa [law, ENNReal.ofReal, NNReal.smul_def, pdf_nonneg] using
    integral_withDensity_eq_integral_smul (μ := (volume : Measure Space))
      measurable_pdf.real_toNNReal f

lemma int_law (f : Space → ℝ) :
    Integrable f law ↔ Integrable (fun w => pdf w * f w) := by
  simpa [law, ENNReal.ofReal, NNReal.smul_def, pdf_nonneg] using
    integrable_withDensity_iff_integrable_smul (μ := (volume : Measure Space))
      measurable_pdf.real_toNNReal (g := f)

lemma intExpNorm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Nontrivial E] [(volume : Measure E).IsAddHaarMeasure]
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E => rexp (-c * ‖x‖)) := by
  apply (integrable_fun_norm_addHaar volume (f := fun t => rexp (-c*t))).mpr
  generalize Module.finrank ℝ E - 1 = n
  simpa only [rpow_natCast, rpow_one, smul_eq_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (by linarith) zero_lt_one hc)

local instance : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma intRadius : Integrable (fun w => 1+radius w) law := by
  apply (int_law _).mpr
  apply (intExpNorm Space zero_lt_one).mono'
  · exact (measurable_pdf.mul (continuous_const.add continuous_radius).measurable).aestronglyMeasurable
  · refine ae_of_all _ fun w => ?_
    have hr : 0 ≤ radius w := radiusAt_nonneg ..
    rw [Real.norm_of_nonneg (mul_nonneg (pdf_nonneg _) (by positivity)), mul_comm, neg_one_mul]
    exact (radial_le' _ hr).trans (Real.exp_le_exp.mpr (neg_le_neg (norm_le _)))

lemma int_one : Integrable (fun _ => (1 : ℝ)) law := by
  apply intRadius.mono' (by fun_prop)
  exact ae_of_all _ fun w => by simp [radius, radiusAt_nonneg]

lemma intX : Integrable X law := by
  apply intRadius.mono' continuous_X.aestronglyMeasurable
  exact ae_of_all _ fun w =>
    (left_le ..).trans (le_add_of_nonneg_left zero_le_one)

lemma intY : Integrable Y law := by
  apply intRadius.mono' continuous_Y.aestronglyMeasurable
  exact ae_of_all _ fun w =>
    (Complex.abs_re_le_norm _).trans ((le_of_abs_le (right_le ..)).trans
      (le_add_of_nonneg_left zero_le_one))

/-! ### Marginal -/

def density (x : ℝ) := rexp (-x)/(1+rexp (-x))^2

lemma density_pos (x) : 0 < density x := by unfold density; positivity

@[simp] lemma density_neg (x) : density (-x) = density x := by
  unfold density
  rw [exp_neg (-x)]
  field_simp; ring

@[simp] lemma density_abs (x) : density |x| = density x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, density_neg]

lemma density_lim : Tendsto density atTop (𝓝 0) := by
  unfold density
  simpa using! tendsto_exp_neg_atTop_nhds_zero.div
    (((tendsto_exp_neg_atTop_nhds_zero.const_add 1).pow 2)) (by simp)

lemma hasDeriv_density (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt density (-(2*π) * x * radial x) x := by
  unfold density
  have hd := (hasDerivAt_id' x).neg.exp
  convert! hd.div ((hd.const_add 1).pow 2) (by dsimp; positivity) using 1
  unfold radial
  dsimp
  field_simp
  ring

lemma marginal (x : ℝ) : ∫ z : ℂ, pdf (x, z) = density x := by
  change ∫ z : ℂ, radial (radiusAt x ‖z‖) = _
  rw [integral_fun_norm_addHaar volume (fun t => radial (radiusAt x t))]
  have hvol : volume.real (Metric.ball (0 : ℂ) 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [hvol, Complex.finrank_real_complex, nsmul_eq_mul]
  norm_num [smul_eq_mul]
  rw [← mul_assoc, ← integral_const_mul,
    integral_Ioi_of_hasDerivAt_of_nonneg (g := fun t => -density (radiusAt x t)) (l := -0)]
  · simp [radiusAt, sqrt_sq_eq_abs]
  · unfold density radiusAt
    fun_prop (disch := positivity)
  · intro t ht
    change 0 < t at ht
    have hp : radiusAt x t ≠ 0 := by unfold radiusAt; positivity
    have hd : HasDerivAt (radiusAt x) (t / radiusAt x t) t := by
      unfold radiusAt
      convert! (((hasDerivAt_id' t).pow 2).const_add (x^2)).sqrt (by dsimp; positivity) using 1
      simp; field_simp
    convert! ((hasDeriv_density _ hp).comp _ hd).neg using 1
    field_simp
  · rintro t (ht : 0 < t)
    exact mul_nonneg (by positivity) (mul_nonneg ht.le (radial_nonneg (radiusAt_nonneg ..)))
  · exact (density_lim.comp (tendsto_atTop_mono
      (show id ≤ radiusAt x from fun t => le_of_abs_le (right_le x t)) tendsto_id)).neg

lemma integral_X {f : ℝ → ℝ} (hf : Integrable (fun w => f (X w)) law) :
    ∫ w, f (X w) ∂law = ∫ x, density x * f x := by
  rw [integral_law, Measure.volume_eq_prod, integral_prod]
  · simp_rw [X, integral_mul_const, marginal]
  · rw [← Measure.volume_eq_prod, ← int_law]
    exact hf

lemma ae_X_ne (a : ℝ) : ∀ᵐ w ∂law, X w ≠ a := by
  apply (withDensity_absolutelyContinuous ..).ae_le
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x ∂volume, x ≠ a by simp [ae_iff])

def tail (x : ℝ) := rexp (-x)/(1+rexp (-x))

lemma hasDeriv_tail (x : ℝ) : HasDerivAt tail (-density x) x := by
  unfold tail
  have hd := (hasDerivAt_id' x).neg.exp
  convert! hd.div (hd.const_add 1) (by dsimp; positivity) using 1
  unfold density
  dsimp
  ring

lemma tail_lim : Tendsto tail atTop (𝓝 0) := by
  unfold tail
  simpa using! tendsto_exp_neg_atTop_nhds_zero.div
    (tendsto_exp_neg_atTop_nhds_zero.const_add 1) (by simp)

lemma integral_density_upper (a) : ∫ x in Ioi a, density x = tail a := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun x => - tail x)
    (fun x _ => by simpa using! (hasDeriv_tail x).neg) (fun x _ => (density_pos x).le)
    tail_lim.neg]
  simp

lemma integral_density : ∫ x, density x = 1 := by
  rw [show density = fun x => density ‖x‖ by ext; simp]
  rw [integral_fun_norm_addHaar volume density]
  norm_num [Measure.real, Real.volume_ball, integral_density_upper, tail]

instance lawProb : IsProbabilityMeasure law := by
  have h := integral_X (f := fun _ => 1) int_one
  simp [integral_density, Measure.real] at h
  have ht : law univ ≠ ⊤ := by intro he; simp [he] at h
  exact ⟨by rw [← ENNReal.ofReal_toReal ht, h, ENNReal.ofReal_one]⟩

lemma integral_call_x (a : ℝ) :
    ∫ w, max 0 (X w - a) ∂law = Real.log (1+rexp (-a)) := by
  rw [integral_X (f := fun x => max 0 (x-a)) ((integrable_const _).sup
    (intX.sub (integrable_const _)))]
  have he (x : ℝ) : density x * max 0 (x-a) =
      (Ioi a).indicator (fun x => density x * (x-a)) x := by
    by_cases h : a < x
    · simp [h,max_eq_right (sub_nonneg.mpr h.le)]
    · simp [h,max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_nonneg'
      (g := fun x => -(x-a)*tail x - Real.log (1+rexp (-x))) (l := 0)]
  · simp
  · intro x _
    convert! (((hasDerivAt_id' x).sub_const a).neg.mul (hasDeriv_tail x)).sub
      ((((hasDerivAt_id' x).neg.exp).const_add 1).log (by dsimp; positivity)) using 1
    unfold tail
    dsimp
    ring
  · exact fun x hx => mul_nonneg (density_pos x).le (sub_nonneg.mpr (le_of_lt hx))
  · have hu : Tendsto (fun x => x * tail x) atTop (𝓝 0) := by
      unfold tail
      simp_rw [← mul_div_assoc]
      simpa using! (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div
        (tendsto_exp_neg_atTop_nhds_zero.const_add 1) (by simp)
    simp_rw [neg_mul, sub_mul]
    simpa using! ((hu.sub (tail_lim.const_mul a)).neg.sub
      ((tendsto_exp_neg_atTop_nhds_zero.const_add 1).log (by simp)))

/-! ### Reflection -/

lemma integral_involution (e : Space →ₗ[ℝ] Space) (he : Function.Involutive e)
    (hr : ∀ w, radius (e w) = radius w) (f : Space → ℝ) :
    ∫ w, f (e w) ∂law = ∫ w, f w ∂law := by
  rw [integral_law, integral_law]
  have he2 : e.det ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, show e.comp e = LinearMap.id from LinearMap.ext he,
      LinearMap.det_id]
  have ha : |e.det| = 1 := by rw [← sqrt_sq_eq_abs, he2, sqrt_one]
  have hm : volume.map e = volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by intro h; simp [h] at ha)]
    simp [ha]
  conv_rhs =>
    rw [← hm,
      (e.continuous_of_finiteDimensional.measurableEmbedding he.injective).integral_map]
  simp [pdf, hr]

def reflect (a b : ℝ) : Space →ₗ[ℝ] Space where
  toFun w := (a * w.1 + b * w.2.re, ⟨b * w.1 - a * w.2.re, w.2.im⟩)
  map_add' := by intros; refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring
  map_smul' := by intros; refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring

lemma integral_reflect {a b : ℝ} (h : a^2+b^2=1) (f : Space → ℝ) :
    ∫ w, f (reflect a b w) ∂law = ∫ w, f w ∂law := by
  apply integral_involution
  · intro w; refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [reflect]
    · linear_combination w.1 * h
    · linear_combination w.2.re * h
  · intro w
    simp [radius, radiusAt, X, reflect, Complex.sq_norm, Complex.normSq_apply]
    congr 1
    linear_combination (w.1^2+w.2.re^2)*h

lemma integral_flip (f : ℝ → ℝ → ℝ) :
    ∫ w, f (-X w) (Y w) ∂law = ∫ w, f (X w) (Y w) ∂law := by
  rw [← integral_reflect (a := -1) (b := 0) (by norm_num) (fun w => f (X w) (Y w))]
  simp [X,Y,reflect]

lemma integral_orient (side : Side) (f : ℝ → ℝ → ℝ) :
    ∫ w, f (side.sign * X w) (Y w) ∂law = ∫ w, f (X w) (Y w) ∂law := by
  cases side <;> simp [integral_flip]

lemma integralX : ∫ w, X w ∂law = 0 := by
  have h := integral_flip (fun x _ => x)
  rw [integral_neg] at h
  linarith

lemma integralY : ∫ w, Y w ∂law = 0 := by
  simpa [reflect, X, Y] using
    (integral_reflect (a := 0) (b := 1) (by norm_num) X).trans integralX

lemma integral_plane (p : Plane) (f : ℝ → ℝ) :
    ∫ w, f ⟪plane w,p⟫ ∂law = ∫ w, f (‖p‖ * X w) ∂law := by
  by_cases hp : p = 0
  · simp [hp]
  have h0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have h : (p 0 / ‖p‖)^2 + (p 1 / ‖p‖)^2 = 1 := by
    field_simp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [← integral_reflect h (fun w => f (‖p‖ * X w))]
  congr 1; ext w; congr 1
  simp [plane, inner_loc, X, Y, reflect]
  field_simp

lemma call_h {h : ℝ} (hh : 0 < h) (b : ℝ) :
    ∫ w, max 0 (h*X w+b) ∂law = h * Real.log (1+rexp (b/h)) := by
  have := integral_call_x (-b/h)
  rw [neg_div, neg_neg] at this
  rw [← this, ← integral_const_mul]
  congr 1; ext w
  rw [mul_max_of_nonneg _ _ hh.le, mul_zero, sub_neg_eq_add, mul_add, mul_div_cancel₀ _ hh.ne']

lemma call_plane {p : Plane} (hp : p ≠ 0) (b : ℝ) :
    ∫ w, max 0 (⟪plane w,p⟫+b) ∂law =
      ‖p‖ * Real.log (1+rexp (b/‖p‖)) := by
  rw [integral_plane p (fun t => max 0 (t+b)), call_h (norm_pos_iff.mpr hp)]

lemma baseline {h : ℝ} (hh : 0 < h) (a : ℝ) :
    ∫ w, max (-h*X w) (-h*a) ∂law = h * Real.log (1+rexp (-a)) := by
  have e (w) : max (-h*X w) (-h*a) = -h*X w + max 0 (h*X w + h*(-a)) := by
    rw [add_max, add_zero]
    congr 1; ring
  simp_rw [e]
  have hi : Integrable (fun w => max 0 (h*X w + h*(-a))) law := (integrable_const _).sup
    ((intX.const_mul _).add (integrable_const _))
  rw [integral_add (intX.const_mul _) hi,
    integral_const_mul, integralX, call_h hh, mul_zero, zero_add,
    mul_div_cancel_left₀ _ hh.ne']

/-! ### Trident increment -/

def increment (a : ℝ) (m : Space → ℝ) := ∫ w in {w | a < X w}, m w ∂law

lemma tendsto_increment (a : ℝ) {m : Space → ℝ} (hm : Integrable m law) :
    Tendsto (fun h =>
      (∫ w, max (-h*X w) (-h*a + m w) ∂law) - h * Real.log (1+rexp (-a)))
      atTop (𝓝 (increment a m)) := by
  let δ := fun h w => max (-h*X w) (-h*a + m w) - max (-h*X w) (-h*a)
  have il (h) : Integrable (fun w => max (-h*X w) (-h*a + m w)) law :=
    (intX.const_mul _).sup ((integrable_const _).add hm)
  have ir (h) : Integrable (fun w => max (-h*X w) (-h*a)) law :=
    (intX.const_mul _).sup (integrable_const _)
  suffices Tendsto (fun h => ∫ w, δ h w ∂law) atTop (𝓝 (increment a m)) by
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    simp only [δ, integral_sub (il _) (ir _), baseline hh]
  have meas : MeasurableSet {w | a < X w} := measurableSet_lt measurable_const continuous_X.measurable
  rw [increment, ← integral_indicator meas]
  refine tendsto_integral_filter_of_dominated_convergence (fun w => |m w|)
    (Eventually.of_forall fun h => ((il h).sub (ir h)).aestronglyMeasurable)
    ?_ hm.abs ?_
  · refine Eventually.of_forall fun h => ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs]
    exact (abs_max_sub_max_le_max ..).trans (by simp)
  · filter_upwards [ae_X_ne a] with w hw
    apply tendsto_nhds_of_eventually_eq
    rcases hw.lt_or_gt with hw|hw
    · rw [indicator_of_notMem (show w ∉ _ from hw.not_gt)]
      have ht : Tendsto (fun h => h*(a-X w)) atTop atTop :=
        tendsto_id.atTop_mul_const (by linarith)
      filter_upwards [ht.eventually (eventually_ge_atTop (m w)), ht.eventually (eventually_ge_atTop 0)]
        with h hi hj
      unfold δ
      rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self]
    · rw [indicator_of_mem (show w ∈ _ from hw)]
      have ht : Tendsto (fun h => h*(X w-a)) atTop atTop :=
        tendsto_id.atTop_mul_const (by linarith)
      filter_upwards [ht.eventually (eventually_ge_atTop (-m w)), ht.eventually (eventually_ge_atTop 0)]
        with h hi hj
      unfold δ
      rw [max_eq_right (by linarith), max_eq_right (by linarith), add_sub_cancel_left]

lemma increment_const (a b : ℝ) :
    increment a (fun _ => b) = tail a * b := by
  have meas : MeasurableSet {w | a < X w} := measurableSet_lt measurable_const continuous_X.measurable
  rw [increment, ← integral_indicator meas]
  have h := integral_X (f := (Ioi a).indicator (fun _ => b)) ((integrable_const b).indicator meas)
  simp_rw [← indicator_mul_right] at h
  rw [integral_indicator measurableSet_Ioi, integral_mul_const, integral_density_upper] at h
  exact h

lemma incrementY (a) : increment a Y = 0 := by
  have meas : MeasurableSet {w | a < X w} := measurableSet_lt measurable_const continuous_X.measurable
  rw [increment, ← integral_indicator meas]
  let f := {w | a < X w}.indicator Y
  have h := integral_reflect (a := 1) (b := 0) (by norm_num) f
  have e (w) : f (reflect 1 0 w) = -f w := by
    simp [f, indicator, X, Y, reflect]
    split <;> simp
  simp_rw [e, integral_neg] at h
  change ∫ w, f w ∂law = 0
  linarith

def put (v s : ℝ) (w : Space) := max 0 (v*Y w - s)

lemma intPut (v s : ℝ) : Integrable (put v s) law :=
  (integrable_const _).sup ((intY.const_mul _).sub (integrable_const _))

def test (t u s b : ℝ) (w : Space) := t*Y w + put (u-t) s w + b

lemma intTest (t u s b : ℝ) : Integrable (test t u s b) law :=
  ((intY.const_mul _).add (intPut ..)).add (integrable_const _)

lemma incrementTest (a t u s b : ℝ) :
    increment a (test t u s b) = increment a (put (u-t) s) + tail a * b := by
  have i : Integrable (fun w => t*Y w + put (u-t) s w) law :=
    (intY.const_mul _).add (intPut ..)
  rw [← increment_const]
  unfold increment test
  rw [integral_add i.integrableOn (integrable_const _),
    integral_add (intY.const_mul _).integrableOn (intPut ..).integrableOn, integral_const_mul,
    show ∫ w in {w | a < X w}, Y w ∂law = 0 from incrementY _, mul_zero, zero_add]

/-- Logistic excess over the baseline. -/
def excess (t u s h a b : ℝ) :=
  (∫ w, max (-h*X w) (-h*a+test t u s b w) ∂law) - h * Real.log (1+rexp (-a))

lemma tendsto_excess (t u s a b : ℝ) :
    Tendsto (fun h => excess t u s h a b) atTop
      (𝓝 (increment a (put (u-t) s) + tail a * b)) := by
  rw [← incrementTest]
  exact tendsto_increment _ (intTest ..)

/-! ### Tap estimate -/

def gain (d h a : ℝ) (w : Space) :=
  max 0 (d*Y w - a*|d| - h/2*|X w|)

lemma intGain (d h a : ℝ) : Integrable (gain d h a) law :=
  (integrable_const _).sup (((intY.const_mul _).sub (integrable_const _)).sub
    (intX.abs.const_mul _))

lemma gain_bound {d : ℝ} (hd : d ≠ 0) (h a : ℝ) (w : Space) :
    pdf w * gain d h a w ≤ (2*|d| * rexp (-a/2)) *
      (rexp (-(h/(4*|d|))*‖w.1‖) * rexp (-(1/2)*‖w.2‖)) := by
  have g : gain d h a w ≤ 2*|d| *
      rexp (‖w.2‖/2 - a/2 - h/(4*|d|)*|X w|) := by
    apply max_le (by positivity)
    calc
      _ ≤ |d| * ‖w.2‖ - a*|d| - h/2*|X w| := by
        gcongr ?_ - _ - _
        exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact Complex.abs_re_le_norm _)
      _ = 2*|d| * (‖w.2‖/2 - a/2 - h/(4*|d|)*|X w|) := by
        field_simp; ring
      _ ≤ _ := by gcongr; exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have p : pdf w ≤ rexp (-‖w.2‖) :=
    (radial_le _ (radiusAt_nonneg ..)).trans
      (exp_le_exp.mpr (neg_le_neg (le_of_abs_le (right_le ..))))
  refine (mul_le_mul p g (le_max_left ..) (exp_nonneg _)).trans ?_
  apply le_of_eq
  rw [mul_left_comm, mul_assoc _ (rexp (-a/2))]
  simp only [← exp_add, Real.norm_eq_abs, X]
  ring_nf

def volumeCost := ∫ z : ℂ, rexp (-(1/2)*‖z‖)

lemma cost_nonneg : 0 ≤ volumeCost := integral_nonneg (fun _ => exp_nonneg _)

lemma gain_le (d a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ w, gain d h a w ∂law ≤ (16 * volumeCost) * d^2 / h * rexp (-a/2) := by
  by_cases hd : d = 0
  · subst d
    have e (w) : gain 0 h a w = 0 := by
      simp [gain]
      positivity
    simp [e]
  rw [integral_law]
  have hb : 0 < h/(4*|d|) := by positivity
  have hx : ∀ b : ℝ, 0 < b → ∫ x : ℝ, rexp (-b*‖x‖) = 2/b := by
    intro b hb
    rw [integral_fun_norm_addHaar volume (fun t => rexp (-b*t))]
    simp [Measure.real, Real.volume_ball, -neg_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]
    ring
  refine (integral_mono ((int_law _).mp (intGain ..))
    (((intExpNorm ℝ hb).mul_prod (intExpNorm ℂ (show 0 < 1/2 by norm_num))).const_mul
      (2*|d| * rexp (-a/2))) (gain_bound hd h a)).trans ?_
  apply le_of_eq
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
    (fun x : ℝ => rexp (-(h/(4*|d|))*‖x‖)) (fun z : ℂ => rexp (-(1/2)*‖z‖)), hx _ hb]
  rw [← sq_abs]
  unfold volumeCost
  field_simp; ring

end Logistic

/-! ### Expected support of a configuration -/

abbrev Pos := Plane × ℝ

open Logistic

def pay (p : Pos) (w : Space) := ⟪plane w,p.1⟫ + p.2

lemma pay_loc (x y s : ℝ) (w : Space) :
    pay (loc x y,s) w = x*X w + y*Y w + s := by
  simp [pay, mul_comm, inner_loc, plane]

lemma intPay (p : Pos) : Integrable (pay p) law := by
  unfold pay plane
  simp_rw [inner_loc]
  exact ((intX.mul_const _).add (intY.mul_const _)).add (integrable_const _)

lemma integralPay (p : Pos) : ∫ w, pay p w ∂law = p.2 := by
  unfold pay plane
  simp_rw [inner_loc]
  have i : Integrable (fun w => X w*p.1 0 + Y w*p.1 1) law :=
    (intX.mul_const _).add (intY.mul_const _)
  rw [integral_add i (integrable_const _), integral_add (intX.mul_const _) (intY.mul_const _),
    integral_mul_const, integral_mul_const, integralX, integralY]
  simp

def duo (p : Pos) := ∫ w, max 0 (pay p w) ∂law

lemma duo_zero (s : ℝ) : duo (0,s) = max 0 s := by simp [duo,pay]

lemma duo_nz {x : Plane} (hx : x ≠ 0) (s : ℝ) :
    duo (x,s) = ‖x‖ * Real.log (1+rexp (s/‖x‖)) :=
  call_plane hx _

def trio (p q r : Pos) :=
  ∫ w, max (pay r w) (max (pay p w) (pay q w)) ∂law

lemma trio_hub (side : Side) (h t u s a b : ℝ) :
    trio (wall t,-h*a+b) (wall u,-s+(-h*a+b)) (side.hub h,0)
      = excess t u s h a b + h * Real.log (1+rexp (-a)) := by
  rw [excess, sub_add_cancel]
  let f := fun x y : ℝ =>
    max (-h*x) (max (t*y+(-h*a+b)) (u*y+(-s+(-h*a+b))))
  calc
    _ = ∫ w, f (side.flip.sign * X w) (Y w) ∂law := by
      simp only [trio, Side.hub, wall, pay_loc, zero_mul, zero_add, add_zero,
        f, Side.sign_flip, neg_mul, mul_neg, neg_neg]
      simp_rw [mul_comm side.sign h, mul_assoc]
    _ = _ := by
      rw [integral_orient]
      congr 1; ext w
      unfold f test put
      rw [add_max, ← max_add_add_right, add_max]
      ring_nf

lemma trio_tap_id (h t u a x y : ℝ) (hh : 0 < h) :
    max (h*x+t*y)
      (max (t*y) (h/2*x+u*y-(a*|t-u|))) =
    (t*y + max 0 (h*x)) +
    max 0 ((u-t)*y - a*|t-u| - h/2*|x|) := by
  rw [add_max, add_zero, ← max_assoc]
  have e : max 0 (h*x) = h/2*x + h/2*|x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx, max_eq_right (by positivity)]; ring
    · rw [abs_of_nonpos hx, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh.le hx)]; ring
  congr 1
  · rw [add_max, add_zero, max_comm, add_comm (h*x)]
  · rw [e]
    ring

lemma trio_tap (side : Side) (h t u a : ℝ) (hh : 0 < h) :
    trio (wall t,0) (loc (side.sign*h/2) u,-(a*|t-u|)) (loc (side.sign*h) t,0)
    ≤ h * Real.log 2 + (16*volumeCost) * (t-u)^2 / h * rexp (-a/2) := by
  let f := fun x y : ℝ =>
    max (h*x+t*y) (max (t*y) (h/2*x+u*y-(a*|t-u|)))
  calc
    _ = ∫ w, f (side.sign * X w) (Y w) ∂law := by
      simp only [trio, wall, pay_loc, zero_mul, zero_add, add_zero, f]
      congr 1; ext w; ring_nf
    _ = ∫ w, t*Y w + max 0 (h*X w) + gain (u-t) h a w ∂law := by
      rw [integral_orient]
      simp only [gain, abs_sub_comm u t, f, trio_tap_id _ _ _ _ _ _ hh]
    _ ≤ _ := by
      have i : Integrable (fun w => max 0 (h*X w)) law :=
        (integrable_const _).sup (intX.const_mul _)
      have i' : Integrable (fun w => t*Y w + max 0 (h*X w)) law :=
        (intY.const_mul _).add i
      have e := call_h hh 0
      norm_num at e
      rw [integral_add i' (intGain ..), integral_add (intY.const_mul _) i, e,
        integral_const_mul, integralY, mul_zero, zero_add, sub_sq_comm t u]
      gcongr
      exact gain_le _ _ hh

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Support
section

/-!
# Uniqueness of configuration prices

For a nonempty finite configuration, `Config.Price.eq_cost` identifies its price with the
logistic integral of its support function. The shear inequality gives additivity under
Minkowski addition of a segment. Density on the unit sphere extends the formula to general
support functions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

namespace Config

open Logistic

def shift (P : Finset Pos) (v : Pos) := P.image (· + v)

/-- Configuration axioms. No value on the empty set needed. -/
structure Price (ν : Finset Pos → ℝ) : Prop where
  mono {P Q} : P.Nonempty → P ⊆ Q → ν P ≤ ν Q
  shift_eq {P} (v) : P.Nonempty → ν (shift P v) = ν P + v.2
  pair (v) : ν {0,v} = duo v
  sublinear {P Q} : P.Nonempty → Q.Nonempty →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ν (Finset.image₂ (fun x y => a • x + b • y) P Q) ≤ a * ν P + b * ν Q
  shear {P V Q} : P.Nonempty → V.Nonempty → Q.Nonempty →
    ν (P ∪ Q) + ν V ≤ ν (P ∪ V) + ν (V ∪ Q)

@[simp] lemma mem_shift {P v x} :
    x ∈ shift P v ↔ ∃ p ∈ P, p+v=x := Finset.mem_image

lemma upper {ν} (h : Price ν) {P} (hP : P.Nonempty) (v) :
    ν (P ∪ shift P v) ≤ ν P + duo v := by
  have e : Finset.image₂ (fun x y => (1:ℝ) • x + (1:ℝ) • y) P ({0,v} : Finset Pos)
      = P ∪ shift P v := by
    ext x
    simp only [Finset.mem_image₂, one_smul, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, mem_shift]
    constructor
    · rintro ⟨p,hp,y,rfl|rfl,rfl⟩
      · exact Or.inl (by simpa)
      · exact Or.inr ⟨p,hp,rfl⟩
    · rintro (hx|⟨p,hp,rfl⟩)
      · exact ⟨x,hx,0,.inl rfl,add_zero _⟩
      · exact ⟨p,hp,v,.inr rfl,rfl⟩
  simpa only [e, h.pair, one_mul] using
    h.sublinear hP (Finset.insert_nonempty 0 {v}) zero_le_one zero_le_one

lemma duo_double (v) : duo (v+v) = duo v + duo v := by
  have hi : Integrable (fun w => max 0 (pay v w)) law :=
    (integrable_const _).sup (intPay v)
  rw [duo, duo, ← integral_add hi hi]
  congr 1; ext w
  simp [pay, inner_add_right]
  grind

variable {ν : Finset Pos → ℝ}

lemma Price.segment (h : Price ν) {P} (hP : P.Nonempty) (v) :
    ν (P ∪ shift P v) = ν P + duo v := by
  refine le_antisymm (upper h hP v) ?_
  let f (z) := ν P + duo z - ν (P ∪ shift P z)
  have hb : BddAbove (range f) := by
    obtain ⟨p,hp⟩ := hP
    refine ⟨ν P - p.2, ?_⟩
    rintro _ ⟨z,rfl⟩
    have hn := Finset.insert_nonempty 0 ({z} : Finset Pos)
    have hm : ν (shift {0,z} p) ≤ ν (P ∪ shift P z) := by
      apply h.mono (P := shift {0,z} p) (hn.image _)
      intro x hx
      simp only [mem_shift, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_union]
      rcases hx with ⟨y,rfl|rfl,rfl⟩
      · exact Or.inl (by simpa)
      · exact Or.inr (mem_shift.mpr ⟨p,hp,add_comm ..⟩)
    rw [h.shift_eq _ hn, h.pair] at hm
    unfold f
    linarith
  have hl : (⨆ z, f z) ≤ (⨆ z, f z)/2 := by
    refine ciSup_le (fun z => ?_)
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_ciSup hb (z+z)) (by norm_num))
    have hs := h.shear (V := shift P z) (Q := shift P (z+z)) hP (hP.image _) (hP.image _)
    have e : shift P z ∪ shift P (z+z) = shift (P ∪ shift P z) z := by
      simp only [shift, Finset.image_union, Finset.image_image, Function.comp_def, add_assoc]
    rw [e, h.shift_eq z hP, h.shift_eq z (hP.mono Finset.subset_union_left)] at hs
    dsimp only [f]
    rw [duo_double]
    linarith
  have hn : f v ≤ 0 := by linarith [le_ciSup hb v]
  exact sub_nonpos.mp hn

lemma Price.insert_le (h : Price ν) {Q : Finset Pos}
    {p} (hp : p ∈ convexHull ℝ (Q : Set Pos)) :
    ν (insert p Q) ≤ ν Q := by
  suffices convexHull ℝ (Q : Set Pos) ⊆ {p | ν (insert p Q) ≤ ν Q} from this hp
  apply convexHull_min
  · intro p hp
    simp [Finset.insert_eq_of_mem (show p ∈ Q from hp)]
  · rintro x (hx : ν (insert x Q) ≤ ν Q) y (hy : ν (insert y Q) ≤ ν Q) a b ha hb e
    apply le_trans _ (le_trans (h.sublinear (Finset.insert_nonempty x Q)
      (Finset.insert_nonempty y Q) ha hb) ?_)
    · apply h.mono (Finset.insert_nonempty ..)
      intro z hz
      rw [Finset.mem_image₂]
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨x, by simp, y, by simp, rfl⟩
      · exact ⟨z, by simp [hz], z, by simp [hz], by rw [← add_smul, e, one_smul]⟩
    · calc
        _ ≤ a * ν Q + b * ν Q := by gcongr
        _ = _ := by rw [← add_mul,e,one_mul]

lemma Price.hull_le (h : Price ν) {P Q : Finset Pos} (hP : P.Nonempty)
    (hPQ : ∀ p ∈ P, p ∈ convexHull ℝ (Q : Set Pos)) : ν P ≤ ν Q := by
  apply le_trans (h.mono hP (Finset.subset_union_left (s₂ := Q)))
  clear hP
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P _ ih =>
    rw [Finset.insert_union]
    refine (h.insert_le ?_).trans (ih (fun _ hx => hPQ _ (Finset.mem_insert_of_mem hx)))
    exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) (hPQ p (by simp))

abbrev E := WithLp 2 Pos
abbrev Sphere := Metric.sphere (0:E) 1
abbrev Func := C(Sphere, ℝ)

def lin (p : Pos) : Func := ⟨fun x => ⟪(x:E), WithLp.toLp 2 p⟫, by fun_prop⟩

def hinge (p : Pos) : Func := ⟨fun x => max 0 (lin p x), by fun_prop⟩

@[simp] lemma lin_add (p q : Pos) (x) :
    lin (p+q) x = lin p x + lin q x := by simp [lin,inner_add_right]

@[simp] lemma lin_smul (a : ℝ) (p : Pos) (x) :
    lin (a • p) x = a * lin p x := by simp [lin,inner_smul_right]

lemma hinge_pos_smul {a : ℝ} (ha : 0 ≤ a) (p : Pos) :
    hinge (a • p) = a • hinge p := by
  ext x
  simp [hinge, mul_max_of_nonneg _ _ ha]

def supp {P : Finset Pos} (hP : P.Nonempty) : Func :=
  ⟨fun x => P.sup' hP (fun p => lin p x), by fun_prop⟩

lemma lin_le {P : Finset Pos} (hP : P.Nonempty) {p} (hp : p ∈ P) (x) :
    lin p x ≤ supp hP x := Finset.le_sup' (fun p => lin p x) hp

lemma reach {P : Finset Pos} (hP : P.Nonempty) (x) :
    ∃ p ∈ P, supp hP x = lin p x := Finset.exists_mem_eq_sup' hP _

def unit (v : E) (h : v ≠ 0) : Sphere :=
  ⟨‖v‖⁻¹ • v, by simp [norm_smul,h]⟩

lemma lin_unit (v : E) (h : v ≠ 0) (p : Pos) :
    ‖v‖ * lin p (unit v h) = ⟪v,WithLp.toLp 2 p⟫ := by
  change ‖v‖ * ⟪‖v‖⁻¹ • v,WithLp.toLp 2 p⟫ = _
  rw [real_inner_smul_left, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr h)]

lemma Price.le_of_supp (h : Price ν) {P Q : Finset Pos} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hs : ∀ x, supp hP x ≤ supp hQ x) : ν P ≤ ν Q := by
  apply h.hull_le hP
  intro p hp
  by_contra he
  obtain ⟨f,r,lo,hi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Q.finite_toSet.isCompact_convexHull ℝ).isClosed he
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ E).surjective
    (f.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Plane ℝ).toContinuousLinearMap)
  have e (z : Pos) : ⟪v,WithLp.toLp 2 z⟫ = f z :=
    congrArg (fun g : E →L[ℝ] ℝ => g (WithLp.toLp 2 z)) hv
  have l (q) (hq : q ∈ Q) : ⟪v,WithLp.toLp 2 q⟫ < ⟪v,WithLp.toLp 2 p⟫ := by
    rw [e,e]
    exact lt_trans (lo _ (subset_convexHull ℝ _ hq)) hi
  have hn : v ≠ 0 := by
    obtain ⟨q,hq⟩ := hQ
    intro he
    simpa [he] using l q hq
  obtain ⟨q,hq,eq⟩ := reach hQ (unit v hn)
  apply (l q hq).not_ge
  rw [← lin_unit v hn, ← lin_unit v hn, ← eq]
  exact mul_le_mul_of_nonneg_left ((lin_le hP hp _).trans (hs _)) (norm_nonneg _)

lemma segment_ne {P : Finset Pos} (hP : P.Nonempty) (v) : (P ∪ shift P v).Nonempty :=
  hP.mono Finset.subset_union_left

lemma supp_segment {P : Finset Pos} (hP : P.Nonempty) (v) (x) :
    supp (segment_ne hP v) x = supp hP x + hinge v x := by
  change _ = supp hP x + max 0 (lin v x)
  rw [add_max, add_zero]
  apply le_antisymm
  · obtain ⟨p,hp,e⟩ := reach (segment_ne hP v) x
    rw [e]
    rcases Finset.mem_union.mp hp with h|h
    · exact le_max_of_le_left (lin_le hP h x)
    · obtain ⟨p,hp',rfl⟩ := mem_shift.mp h
      rw [lin_add]
      exact le_max_of_le_right (by gcongr; exact lin_le hP hp' x)
  · obtain ⟨p,hp,e⟩ := reach hP x
    rw [e, ← lin_add]
    exact max_le (lin_le _ (Finset.mem_union_left _ hp) _)
      (lin_le _ (Finset.mem_union_right _ (mem_shift.mpr ⟨p,hp,rfl⟩)) _)

/-! ### Integration on the open upper hemisphere -/

def point (w : Space) : E := WithLp.toLp 2 (plane w,1)

lemma point_ne (w : Space) : point w ≠ 0 := by
  intro h
  simpa [point] using congrArg WithLp.snd h

def direction (w : Space) : Sphere := unit (point w) (point_ne _)

lemma direction_pay (p : Pos) (w) :
    ‖point w‖ * lin p (direction w) = pay p w := by
  rw [direction, lin_unit]
  simp [point,pay]

lemma direction_pos (w) : 0 < lin (0,1) (direction w) := by
  rw [← mul_pos_iff_of_pos_left (norm_pos_iff.mpr (point_ne w)), direction_pay]
  simp [pay]

lemma point_fun :
    point = fun w => X w • (WithLp.toLp 2 (loc 1 0,0) : E) +
      Y w • WithLp.toLp 2 (loc 0 1,0) + WithLp.toLp 2 (0,1) := by
  ext w
  apply WithLp.ofLp_injective

  apply Prod.ext
  · ext i; fin_cases i <;> simp [point,plane]
  all_goals simp [point,plane]

lemma point_cont : Continuous point := by
  rw [point_fun]
  exact ((continuous_X.smul continuous_const).add (continuous_Y.smul continuous_const)).add continuous_const

lemma int_point : Integrable point law := by
  rw [point_fun]
  exact ((intX.smul_const _).add (intY.smul_const _)).add (integrable_const _)

lemma direction_cont : Continuous direction := by
  unfold direction unit
  exact ((point_cont.norm.inv₀ (fun _ => norm_ne_zero_iff.mpr (point_ne _))).smul point_cont).subtype_mk _

lemma int_f (f : Func) : Integrable (fun w => ‖point w‖ * f (direction w)) law := by
  refine (int_point.norm.mul_const ‖f‖).mono'
    (point_cont.norm.mul (f.continuous.comp direction_cont)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_mul, norm_norm]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

def cost : Func →ₗ[ℝ] ℝ where
  toFun f := ∫ w, ‖point w‖ * f (direction w) ∂law
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add, integral_add (int_f _) (int_f _)]
  map_smul' t f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ t, integral_const_mul,
      RingHom.id_apply]

lemma cost_hinge (v) : cost (hinge v) = duo v := by
  change (∫ w, ‖point w‖ * max 0 (lin v (direction w)) ∂law) = _
  simp_rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero, direction_pay]
  rfl

lemma cost_mono {f g : Func} (h : ∀ x, f x ≤ g x) : cost f ≤ cost g :=
  integral_mono (int_f f) (int_f g) (fun _ => mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

/-! ### Majorization -/

def Valid (ν : Finset Pos → ℝ) (g : Func) : Prop :=
  ∀ {P Q : Finset Pos} (hP : P.Nonempty) (hQ : Q.Nonempty),
    (∀ x, supp hP x ≤ supp hQ x + g x) → ν P ≤ ν Q + cost g

def moves (ν : Finset Pos → ℝ) : Submodule ℝ Func := {
  carrier := {f | ∀ (a : ℝ) (g), Valid ν g → Valid ν (g + a • f)}
  zero_mem' := fun a g hg => by simpa
  , add_mem' := fun hf₁ hf₂ a g hg => by
    rw [smul_add, ← add_assoc]
    exact hf₂ _ _ (hf₁ _ _ hg)
  smul_mem' := fun c _ hf a g hg => by
    rw [smul_smul]
    exact hf _ _ hg }

lemma Price.valid_zero (h : Price ν) : Valid ν 0 := by
  intro P Q hP hQ hle
  rw [map_zero, add_zero]
  exact h.le_of_supp hP hQ fun x => by simpa using hle x

lemma Price.hinge_move (h : Price ν) (v) : hinge v ∈ moves ν := by
  intro a g hg P Q hP hQ hm
  rcases le_total 0 a with ha|ha
  · rw [← hinge_pos_smul ha] at hm ⊢
    have hs := hg hP (segment_ne hQ (a • v)) fun x => by
      rw [supp_segment hQ, add_assoc, add_comm _ (g x)]
      exact hm x
    rw [h.segment hQ] at hs
    rw [map_add, cost_hinge]
    linarith
  · have e : a • hinge v = -hinge ((-a) • v) := by
      rw [hinge_pos_smul (neg_nonneg.mpr ha), neg_smul, neg_neg]
    rw [e] at hm ⊢
    have hs := hg (segment_ne hP ((-a) • v)) hQ fun x => by
      specialize hm x
      simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply] at hm
      rw [supp_segment hP]
      linarith
    rw [h.segment hP] at hs
    rw [map_add, map_neg, cost_hinge]
    linarith

lemma Price.lin_move (h : Price ν) (v) : lin v ∈ moves ν := by
  have e : lin v = hinge v - hinge (-v) := by
    ext x
    have hm := lin_smul (-1) v x
    rw [neg_one_smul, neg_one_mul] at hm
    change _ = max 0 (lin v x) - max 0 (lin (-v) x)
    rw [hm]
    grind
  rw [e]
  exact (moves ν).sub_mem (h.hinge_move _) (h.hinge_move _)

@[simp] lemma lin_antipode (v) (x) : lin v (-x) = -lin v x := by
  change ⟪-(x:E),WithLp.toLp 2 v⟫ = -⟪(x:E),WithLp.toLp 2 v⟫
  rw [inner_neg_left]

def sym : Func →ₗ[ℝ] Func where
  toFun f := ⟨fun x => f x + f (-x), by fun_prop⟩
  map_add' f g := by ext; simp; ring
  map_smul' a f := by ext; simp; ring

def triangles : Set Func :=
  {f | ∃ v w : E, ∀ x : Sphere, f x = max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫}

lemma Price.sym_move (h : Price ν) :
    Submodule.span ℝ triangles ≤ Submodule.comap sym (moves ν) := by
  rw [Submodule.span_le]
  rintro f ⟨v,w,e⟩
  let a := v.ofLp
  let b := w.ofLp
  change ∀ x, f x = max (max 0 (lin a x)) (lin b x) at e
  change sym f ∈ moves ν
  have ef : sym f = hinge a + hinge ((-1:ℝ) • b) + hinge (b+(-1:ℝ) • a) := by
    ext x
    change f x + f (-x) =
      max 0 (lin a x) + max 0 (lin _ x) + max 0 (lin _ x)
    simp only [e, lin_antipode, lin_add, lin_smul, neg_one_mul]
    clear e; generalize lin a x = A; generalize lin b x = B
    grind
  rw [ef]
  exact (moves ν).add_mem ((moves ν).add_mem (h.hinge_move _) (h.hinge_move _)) (h.hinge_move _)

lemma Price.even_approx (h : Price ν) (f : Func) (hf : ∀ x, f (-x) = f x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ moves ν, (∀ x, f x ≤ g x) ∧ (∀ x, g x ≤ f x + ε) := by
  let f' : Func := ⟨fun x => (f x + ε/2)/2, by fun_prop⟩
  have hd : Dense (Submodule.span ℝ triangles : Set Func) := SphereMoments.dense_triangles E
  obtain ⟨g,hg,d⟩ := hd.exists_dist_lt f' (by positivity : 0 < ε/4)
  have i (x) : |(f x + ε/2)/2 - g x| < ε/4 := lt_of_le_of_lt
    ((f'-g).norm_coe_le_norm x) (by rwa [← dist_eq_norm_sub])
  refine ⟨sym g, h.sym_move hg, fun x => ?_, fun x => ?_⟩
  · change _ ≤ g x + g (-x)
    linarith [(abs_lt.mp (i x)).2, (abs_lt.mp (i (-x))).2, hf x]
  · change g x + g (-x) ≤ _
    linarith [(abs_lt.mp (i x)).1, (abs_lt.mp (i (-x))).1, hf x]

lemma Price.valid_even (h : Price ν) (f : Func) (hf : ∀ x, f (-x) = f x) :
    Valid ν f := by
  intro P Q hP hQ hle
  have hl : Tendsto (fun ε => ν Q + (cost f + ε * cost 1)) (𝓝[>] 0) (𝓝 (ν Q + cost f)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    convert! (show Continuous (fun ε => ν Q + (cost f + ε * cost 1)) by fun_prop).tendsto 0 using 2
    simp
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g,hg,h₁,h₂⟩ := h.even_approx f hf ε hε
  have v : Valid ν (0 + (1:ℝ) • g) := hg 1 0 h.valid_zero
  rw [one_smul, zero_add] at v
  refine (v hP hQ (fun x => (hle x).trans (by gcongr; exact h₁ x))).trans ?_
  have c : cost g ≤ cost (f+ε • (1 : Func)) := cost_mono (fun x => by simpa using h₂ x)
  rw [map_add, map_smul, smul_eq_mul] at c
  gcongr

def major (f : Func) (n : ℝ) : Func :=
  ⟨fun x => max (f x) (f (-x) - 2*n*lin (0,1) x), by fun_prop⟩

lemma Price.valid_major (h : Price ν) (f : Func) (n : ℝ) : Valid ν (major f n) := by
  rw [← add_neg_cancel_right (major f n) (n • lin (0,1)), ← neg_smul]
  apply h.lin_move
  apply h.valid_even
  intro x
  simp [major, ← max_add_add_right]
  rw [max_comm]
  ring_nf

lemma major_limit (f : Func) :
    Tendsto (fun n => cost (major f n)) atTop (𝓝 (cost f)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖point w‖ * ‖f‖)
    (Eventually.of_forall fun n => (int_f (major f n)).aestronglyMeasurable)
    ?_ (int_point.norm.mul_const _) ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with n hn
    refine ae_of_all _ fun w => ?_
    rw [norm_mul, norm_norm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_trans ?_ (le_max_left (f (direction w)) _), max_le ?_ ?_⟩
    · exact (abs_le.mp (f.norm_coe_le_norm _)).1
    · exact (abs_le.mp (f.norm_coe_le_norm _)).2
    · exact le_trans (sub_le_self (f (-direction w))
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn) (direction_pos w).le))
        (abs_le.mp (f.norm_coe_le_norm _)).2
  · refine ae_of_all _ fun w => tendsto_nhds_of_eventually_eq ?_
    have ht : Tendsto (fun n => 2*n*lin (0,1) (direction w)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num)).atTop_mul_const (direction_pos w)
    filter_upwards [ht.eventually
      (eventually_ge_atTop (f (-direction w) - f (direction w)))] with n hn
    exact congrArg (fun a : ℝ => ‖point w‖ * a)
      (max_eq_left (show f (-direction w) - 2*n*lin (0,1) (direction w) ≤ f (direction w) by linarith))


lemma Price.valid (h : Price ν) (f : Func) : Valid ν f := by
  intro P Q hP hQ he
  refine ge_of_tendsto ((major_limit f).const_add _) (Eventually.of_forall fun n => ?_)
  apply h.valid_major f n hP hQ
  intro x
  apply (he x).trans
  gcongr
  exact le_max_left ..

lemma supp_zero (h : ({0} : Finset Pos).Nonempty) : supp h = 0 := by
  ext; simp [supp, lin]

/-- Uniqueness: every configuration price integrates its support. -/
theorem Price.eq_cost (h : Price ν) {P} (hP : P.Nonempty) : ν P = cost (supp hP) := by
  have hz : ν {0} = 0 := by simpa [duo,pay] using h.pair 0
  apply le_antisymm
  · simpa only [hz,zero_add] using h.valid (supp hP) hP (Finset.singleton_nonempty 0)
      (fun x => by rw [supp_zero, ContinuousMap.zero_apply, zero_add])
  · have he := h.valid (-(supp hP)) (Finset.singleton_nonempty 0) hP (fun x => by
      rw [supp_zero, ContinuousMap.zero_apply, ContinuousMap.neg_apply, add_neg_cancel])
    rw [map_neg, hz] at he
    linarith

lemma Price.trio_eq (h : Price ν) (p q r : Pos) : ν {p,q,r} = trio p q r := by
  rw [h.eq_cost (Finset.insert_nonempty ..)]
  change (∫ w, _ ∂law) = _
  unfold trio
  congr 1; ext w
  simp [supp,mul_max_of_nonneg _ _ (norm_nonneg _), direction_pay]
  rw [← max_assoc, max_comm]

end Config

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

end
end
end
