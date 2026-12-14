import Conjectures.Tfc.Tf028.NewtonAngular
import Conjectures.Tfc.Tf028.NewtonRadial
import Conjectures.Tfc.Tf028.NewtonRepresentation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Harmonicity of the literal Newton kernel away from its pole

F027, the necessary local differentiation input in original G1.1. First and
second Frechet derivatives of the norm power are computed from the squared
norm derivative and the scalar rpow chain rule. Their orthonormal trace is
computed explicitly; at exponent 2-N it vanishes. The original Gamma factor
and null-origin choice are preserved. No desired Laplacian or spherical mean
identity is a hypothesis. Integration of these derivatives over a sphere,
radial harmonic classification, and the equal-radius cap estimate remain
separate G1.1 obligations.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace TfcTf000.NewtonHarmonic

private def realInnerMap (N : ℕ) : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  innerSL ℝ

def normPowerGradient (N : ℕ) (p : ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x

def normPowerHessian (N : ℕ) (p : ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  (p * ‖x‖ ^ (p - 2)) • (realInnerMap N) +
    ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x).smulRight (innerSL ℝ x)

/-- Unlike the global positive-power theorem, this chain rule works for the
actual negative Newton exponent because its pole is explicitly excluded. -/
theorem normPower_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖ ^ p) (normPowerGradient N p x) x := by
  unfold normPowerGradient
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p / 2) (Or.inl (by simp [hx])) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

theorem normPower_fderiv {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    fderiv ℝ (fun y : Space N => ‖y‖ ^ p) x = normPowerGradient N p x :=
  (normPower_hasFDerivAt hx).fderiv

theorem normPowerGradient_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x := by
  have hc : HasFDerivAt (fun y : Space N => p * ‖y‖ ^ (p - 2))
      ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x) x := by
    apply ((normPower_hasFDerivAt (p := p - 2) hx).const_mul p).congr_fderiv
    ext v
    simp only [normPowerGradient, smul_apply, smul_eq_mul]
    ring_nf
  have h := hc.smul
    (realInnerMap N).hasFDerivAt
  change HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x at h
  exact h

/-- The second derivative is proved for the actual fderiv, not just for a
separately named vector field. -/
theorem normPower_fderiv_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => ‖y‖ ^ p)) (normPowerHessian N p x) x := by
  apply (normPowerGradient_hasFDerivAt hx).congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := by
    exact isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  exact normPower_fderiv hy

theorem normPower_iteratedFDeriv_two {N : ℕ} {p : ℝ} {x : Space N}
    (hx : x ≠ 0) (v w : Space N) :
    iteratedFDeriv ℝ 2 (fun y : Space N => ‖y‖ ^ p) x ![v, w] =
      p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
        p * (p - 2) * ‖x‖ ^ (p - 4) * (⟪x, v⟫ * ⟪x, w⟫) := by
  rw [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt hx).fderiv]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    normPowerHessian, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  change p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
      (p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, v⟫) * ⟪x, w⟫ = _
  ring

/-- Explicit trace calculation of the norm-power Hessian in the original
Euclidean dimension. This is the source harmonicity input used by G1.1. -/
theorem laplacian_normPower {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    Δ (fun y : Space N => ‖y‖ ^ p) x = p * (p + (N : ℝ) - 2) * ‖x‖ ^ (p - 2) := by
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hdiag : ∀ i : Fin N, ⟪b i, b i⟫ = (1 : ℝ) := by
    intro i
    simpa only [ite_true] using (orthonormal_iff_ite.mp b.orthonormal i i)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [normPower_iteratedFDeriv_two hx, hdiag, mul_one, ← sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, b.sum_sq_inner_left]
  have hp : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring
  calc
    (N : ℝ) * (p * ‖x‖ ^ (p - 2)) +
        p * (p - 2) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 =
      (N : ℝ) * p * ‖x‖ ^ (p - 2) +
        p * (p - 2) * (‖x‖ ^ (p - 4) * ‖x‖ ^ 2) := by ring
    _ = (N : ℝ) * p * ‖x‖ ^ (p - 2) + p * (p - 2) * ‖x‖ ^ (p - 2) := by rw [hp]
    _ = _ := by ring

theorem normPower_contDiffAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Space N => ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

/-- The pole-free Newton power is harmonic in a neighborhood of each point. -/
theorem newtonPower_harmonicAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (fun y : Space N => ‖y‖ ^ (2 - (N : ℝ))) x := by
  refine ⟨normPower_contDiffAt hx, ?_⟩
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  simp only [laplacian_normPower hy, sub_add_cancel, sub_self, mul_zero, zero_mul,
    Pi.zero_apply]

/-- The actual source Gamma kernel is harmonic away from its null-origin pole. -/
theorem rieszKernel_harmonicAt {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (rieszKernel N 2) x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have h := (newtonPower_harmonicAt hx).const_smul (c := rieszConstant N 2)
  change HarmonicAt (fun y : Space N => rieszConstant N 2 * ‖y‖ ^ (2 - (N : ℝ))) x at h
  rw [rieszKernel_eq_norm_rpow hNr]
  exact h

theorem rieszKernel_harmonicOn_punctured {N : ℕ} (hN : 3 ≤ N) :
    HarmonicOnNhd (rieszKernel N 2) ({(0 : Space N)}ᶜ) := by
  intro x hx
  apply rieszKernel_harmonicAt hN
  simpa only [mem_compl_iff, mem_singleton_iff] using hx

end TfcTf000.NewtonHarmonic
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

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

noncomputable section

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
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual shell profile satisfies the radial harmonic ODE

F027, G1.1's radial classification input. Radiality is the proved invariance
of the genuine angular integral; harmonicity is its proved off-shell property.
The norm Hessian and the scalar chain rule calculate its actual Laplacian,
producing w'' + (N-1) w'/r = 0 on each positive-radius open component.
This equation is derived for the actual shell integral, not an oracle.
Its integration, constants, and the equal-radius cap remain separate steps.
-/

noncomputable section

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
end
end
end
