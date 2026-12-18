import Mathlib
import Conjectures.Cuts.Refute3704bd73b4eb10f6f041c1ac.Part1

/-!
Adapted from the Apache-2.0 formalization by Ruonan Li and Chuandong Xu,
Counterexamples to the KNRS Conjecture from Subdivisions of K_4
(arXiv:2612.01621v1, github.com/Yazum/knrs-counterexamples).
-/

-- Module 26: Support.Kernels.FinitePositivity
section KNRSMod26
/-!
# Positivity of finite weighted kernels

Positive semidefiniteness uses the matrix of the weighted quadratic form.
Consequently zero-mass states impose no extra restrictions on the kernel.
-/

open scoped BigOperators
open Matrix

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- Subtract the constant-one kernel. -/
def centered (K : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun x y => K x y - 1, fun x y => by
    change K x y - 1 = K y x - 1
    rw [K.symm x y]⟩

@[simp] theorem centered_apply (K : SymmetricKernel Ω) (x y : Ω) :
    K.centered x y = K x y - 1 := rfl

theorem isHermitian (K : SymmetricKernel Ω) : Matrix.IsHermitian K.val := by
  apply Matrix.IsHermitian.ext
  intro x y
  simpa only [star_trivial] using K.symm y x

end SymmetricKernel

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Integration of a real function against the finite probability weights. -/
def integral (μ : FiniteProbability Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

@[simp] theorem integral_one (μ : FiniteProbability Ω) :
    μ.integral (fun _ => 1) = 1 := by
  simpa only [integral, mul_one] using μ.total

/-- The matrix representing the weighted kernel quadratic form. -/
def weightedMatrix (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Matrix Ω Ω ℝ :=
  fun x y => μ.weight x * K x y * μ.weight y

theorem weightedMatrix_isHermitian (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    (μ.weightedMatrix K).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [weightedMatrix, star_trivial]
  rw [K.symm y x]
  ring

/-- Operator PSD for finite probability weights, including weights equal to zero. -/
def IsPSD (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Prop :=
  (μ.weightedMatrix K).PosSemidef

/-- The finite weighted bilinear form of a kernel. -/
def bilinear (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (f g : Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, μ.weight x * f x * K x y * μ.weight y * g y

theorem weightedMatrix_quadratic (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f : Ω → ℝ) :
    star f ⬝ᵥ (μ.weightedMatrix K *ᵥ f) = μ.bilinear K f f := by
  simp only [dotProduct, Matrix.mulVec, weightedMatrix, bilinear, Pi.star_apply,
    star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem isPSD_iff_bilinear_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    μ.IsPSD K ↔ ∀ f : Ω → ℝ, 0 ≤ μ.bilinear K f f := by
  simp only [IsPSD, Matrix.posSemidef_iff_dotProduct_mulVec,
    μ.weightedMatrix_isHermitian K, true_and, μ.weightedMatrix_quadratic K]

theorem bilinear_symm (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) : μ.bilinear K f g = μ.bilinear K g f := by
  unfold bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [K.symm y x]
  ring

theorem bilinear_sub_const_left (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) (c : ℝ) :
    μ.bilinear K (fun x => f x - c) g =
      μ.bilinear K f g - c * μ.bilinear K (fun _ => 1) g := by
  simp only [bilinear, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem bilinear_sub_const_right (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) (c : ℝ) :
    μ.bilinear K f (fun x => g x - c) =
      μ.bilinear K f g - c * μ.bilinear K f (fun _ => 1) := by
  rw [μ.bilinear_symm K f, μ.bilinear_sub_const_left,
    μ.bilinear_symm K g f, μ.bilinear_symm K (fun _ => 1) f]

theorem bilinear_one_right (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K f (fun _ => 1) = μ.integral f := by
  calc
    μ.bilinear K f (fun _ => 1) =
        ∑ x, μ.weight x * f x * (∑ y, μ.weight y * K x y) := by
      simp only [bilinear, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = μ.integral f := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ.weight x = 0
      · simp only [hx, zero_mul]
      · rw [hK x hx, mul_one]

theorem bilinear_one_left (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K (fun _ => 1) f = μ.integral f := by
  rw [μ.bilinear_symm, μ.bilinear_one_right K hK]

theorem bilinear_centered (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) :
    μ.bilinear K.centered f g = μ.bilinear K f g - μ.integral f * μ.integral g := by
  have hprod : μ.integral f * μ.integral g =
      ∑ x, ∑ y, μ.weight x * f x * μ.weight y * g y := by
    unfold integral
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hprod]
  simp only [bilinear, SymmetricKernel.centered_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem bilinear_centered_diagonal (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K.centered f f =
      μ.bilinear K (fun x => f x - μ.integral f) (fun x => f x - μ.integral f) := by
  rw [μ.bilinear_centered, μ.bilinear_sub_const_left,
    μ.bilinear_sub_const_right, μ.bilinear_sub_const_right,
    μ.bilinear_one_right K hK, μ.bilinear_one_left K hK,
    μ.bilinear_one_right K hK, μ.integral_one]
  ring

/-- A PSD Markov kernel remains PSD after subtracting the constant-one kernel.
Only rows on the support of the probability measure are normalized. -/
theorem isPSD_centered (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hPSD : μ.IsPSD K) (hMarkov : μ.IsMarkov K) : μ.IsPSD K.centered := by
  apply (μ.isPSD_iff_bilinear_nonneg K.centered).2
  intro f
  rw [μ.bilinear_centered_diagonal K hMarkov]
  exact (μ.isPSD_iff_bilinear_nonneg K).1 hPSD _

theorem bilinear_eq_weighted_dotProduct (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) :
    μ.bilinear K f g =
      (fun x => μ.weight x * f x) ⬝ᵥ (K.val *ᵥ fun y => μ.weight y * g y) := by
  simp only [bilinear, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem isPSD_of_posSemidef (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : Matrix.PosSemidef K.val) : μ.IsPSD K := by
  apply (μ.isPSD_iff_bilinear_nonneg K).2
  intro f
  rw [μ.bilinear_eq_weighted_dotProduct]
  simpa only [star_trivial] using
    hK.dotProduct_mulVec_nonneg (fun x => μ.weight x * f x)

/-- With positive weight at every state, weighted operator PSD is ordinary matrix PSD. -/
theorem isPSD_iff_posSemidef_of_positive (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hμ : ∀ x, 0 < μ.weight x) : μ.IsPSD K ↔ Matrix.PosSemidef K.val := by
  refine ⟨fun hK => ?_, μ.isPSD_of_posSemidef K⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg K.isHermitian
  intro f
  let g : Ω → ℝ := fun x => (μ.weight x)⁻¹ * f x
  have hg : (fun x => μ.weight x * g x) = f := by
    funext x
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hμ x)), one_mul]
  have h := (μ.isPSD_iff_bilinear_nonneg K).1 hK g
  rw [μ.bilinear_eq_weighted_dotProduct, hg] at h
  simpa only [star_trivial] using h

end FiniteProbability


end KNRSKernels
end KNRSMod26

-- Module 27: Support.Kernels.FiniteMeasure
section KNRSMod27
/-!
# Finite probabilities as Mathlib measures

The measure is constructed through `PMF.ofFintype`. On a finite measurable
space with measurable singletons, every real function has exactly the
weighted integral used by the finite-kernel layer. Zero weights are allowed.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace KNRSKernels
namespace FiniteProbability

variable {Ω Λ : Type*} [Fintype Ω]

/-- The Mathlib probability mass function associated to the real weights. -/
noncomputable def toPMF (μ : FiniteProbability Ω) : PMF Ω :=
  PMF.ofFintype (fun x => ENNReal.ofReal (μ.weight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => μ.nonneg x), μ.total]
    exact ENNReal.ofReal_one)

@[simp] theorem toPMF_apply (μ : FiniteProbability Ω) (x : Ω) :
    μ.toPMF x = ENNReal.ofReal (μ.weight x) := rfl

/-- The probability measure associated to the finite weights. -/
noncomputable def toMeasure [MeasurableSpace Ω] (μ : FiniteProbability Ω) : Measure Ω :=
  μ.toPMF.toMeasure

instance toMeasure_isProbabilityMeasure [MeasurableSpace Ω] (μ : FiniteProbability Ω) :
    IsProbabilityMeasure μ.toMeasure := by
  change IsProbabilityMeasure μ.toPMF.toMeasure
  infer_instance

section Discrete

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

@[simp] theorem toMeasure_singleton (μ : FiniteProbability Ω) (x : Ω) :
    μ.toMeasure {x} = ENNReal.ofReal (μ.weight x) := by
  exact μ.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x)

theorem toMeasure_eq_sum_dirac (μ : FiniteProbability Ω) :
    μ.toMeasure = ∑ x, ENNReal.ofReal (μ.weight x) • Measure.dirac x := by
  simpa only [Measure.sum_fintype, μ.toMeasure_singleton] using
    (Measure.sum_smul_dirac μ.toMeasure).symm

theorem integrable_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) :
    Integrable f μ.toMeasure := Integrable.of_finite

/-- The Bochner integral is exactly the finite weighted integral. -/
theorem integral_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂μ.toMeasure = μ.integral f := by
  simp only [toMeasure, PMF.integral_eq_sum, toPMF_apply,
    ENNReal.toReal_ofReal (μ.nonneg _), smul_eq_mul, integral]

section Product

variable [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]

@[simp] theorem toMeasure_prod_singleton (μ : FiniteProbability Ω)
    (ν : FiniteProbability Λ) (x : Ω) (y : Λ) :
    (μ.toMeasure.prod ν.toMeasure) {(x, y)} =
      ENNReal.ofReal (μ.weight x * ν.weight y) := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    μ.toMeasure_singleton, ν.toMeasure_singleton, ENNReal.ofReal_mul (μ.nonneg x)]

/-- Integration over the product measure is the double weighted sum. -/
theorem integral_prod_toMeasure (μ : FiniteProbability Ω) (ν : FiniteProbability Λ)
    (f : Ω × Λ → ℝ) :
    ∫ z, f z ∂(μ.toMeasure.prod ν.toMeasure) =
      ∑ x, ∑ y, μ.weight x * ν.weight y * f (x, y) := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_prod_type, measureReal_def, toMeasure_prod_singleton,
    ENNReal.toReal_ofReal (mul_nonneg (μ.nonneg _) (ν.nonneg _)), smul_eq_mul]

end Product

/-- The finite kernel mean agrees with its integral on the host square. -/
theorem integral_kernel_toMeasure (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    ∫ z : Ω × Ω, K z.1 z.2 ∂(μ.toMeasure.prod μ.toMeasure) = μ.mean K := by
  rw [μ.integral_prod_toMeasure μ]
  rfl

end Discrete

end FiniteProbability


end KNRSKernels
end KNRSMod27

-- Module 28: Support.Kernels.FiniteTensor
section KNRSMod28
/-!
# Tensor products of finite weighted kernels

The density identity is algebraic and retains zero-mass states, empty target
vertex types, and all simple graphs. Markov normalization is only required
on the support of each probability measure.
-/

open scoped BigOperators

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω Ξ V : Type*}

/-- The tensor product multiplies the kernel values in the two coordinates. -/
def tensor (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    SymmetricKernel (Ω × Ξ) where
  val x y := K x.1 y.1 * L x.2 y.2
  symm x y := by rw [K.symm x.1 y.1, L.symm x.2 y.2]

@[simp] theorem tensor_apply (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (x y : Ω × Ξ) : K.tensor L x y = K x.1 y.1 * L x.2 y.2 := rfl

theorem tensor_nonneg (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (hK : ∀ x y, 0 ≤ K x y) (hL : ∀ x y, 0 ≤ L x y) (x y : Ω × Ξ) :
    0 ≤ K.tensor L x y :=
  mul_nonneg (hK x.1 y.1) (hL x.2 y.2)

@[simp] theorem edgeValue_tensor (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (x : V → Ω × Ξ) (e : Sym2 V) :
    (K.tensor L).edgeValue x e =
      K.edgeValue (fun v => (x v).1) e * L.edgeValue (fun v => (x v).2) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω Ξ V : Type*} [Fintype Ω] [Fintype Ξ]

/-- Independent product of finite probability weights. -/
def prod (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ) :
    FiniteProbability (Ω × Ξ) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ν.total, mul_one, μ.total]

@[simp] theorem prod_weight (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (x : Ω × Ξ) : (μ.prod ν).weight x = μ.weight x.1 * ν.weight x.2 := rfl

@[simp] theorem assignmentMass_prod [Fintype V]
    (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ) (x : V → Ω × Ξ) :
    (μ.prod ν).assignmentMass x =
      μ.assignmentMass (fun v => (x v).1) * ν.assignmentMass (fun v => (x v).2) := by
  simp only [assignmentMass, prod_weight, Finset.prod_mul_distrib]

/-- Every tensor row integral is the product of its two row integrals. -/
theorem tensor_row (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) (x : Ω × Ξ) :
    (∑ y, (μ.prod ν).weight y * K.tensor L x y) =
      (∑ y, μ.weight y * K x.1 y) * (∑ y, ν.weight y * L x.2 y) := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  simp only [prod_weight, SymmetricKernel.tensor_apply]
  ring

theorem mean_tensor (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    (μ.prod ν).mean (K.tensor L) = μ.mean K * ν.mean L := by
  calc
    (μ.prod ν).mean (K.tensor L) =
        ∑ x, (μ.prod ν).weight x * (∑ y, (μ.prod ν).weight y * K.tensor L x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x : Ω × Ξ,
        (μ.weight x.1 * (∑ y, μ.weight y * K x.1 y)) *
          (ν.weight x.2 * (∑ y, ν.weight y * L x.2 y)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [prod_weight, tensor_row]
      ring
    _ = (∑ x, μ.weight x * (∑ y, μ.weight y * K x y)) *
        (∑ x, ν.weight x * (∑ y, ν.weight y * L x y)) := by
      rw [Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun x : Ω => μ.weight x * (∑ y, μ.weight y * K x y))
        (fun x : Ξ => ν.weight x * (∑ y, ν.weight y * L x y))).symm
    _ = μ.mean K * ν.mean L := by
      simp only [mean, Finset.mul_sum, mul_assoc]

theorem isMarkov_tensor (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (hK : μ.IsMarkov K) (hL : ν.IsMarkov L) :
    (μ.prod ν).IsMarkov (K.tensor L) := by
  intro x hx
  rw [prod_weight] at hx
  rw [tensor_row, hK x.1 (mul_ne_zero_iff.mp hx).1,
    hL x.2 (mul_ne_zero_iff.mp hx).2, mul_one]

end FiniteProbability

/-- Finite homomorphism densities multiply under independent tensor products. -/
theorem finiteDensity_tensor {Ω Ξ V : Type*} [Fintype Ω] [Fintype Ξ] [Fintype V]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    finiteDensity H (μ.prod ν) (K.tensor L) = finiteDensity H μ K * finiteDensity H ν L := by
  classical
  unfold finiteDensity
  calc
    (∑ x : V → Ω × Ξ, (μ.prod ν).assignmentMass x *
        ∏ e ∈ H.edgeFinset, (K.tensor L).edgeValue x e) =
        ∑ x : (V → Ω) × (V → Ξ),
          (μ.assignmentMass x.1 * ∏ e ∈ H.edgeFinset, K.edgeValue x.1 e) *
            (ν.assignmentMass x.2 * ∏ e ∈ H.edgeFinset, L.edgeValue x.2 e) := by
      apply Fintype.sum_equiv
        (Equiv.arrowProdEquivProdArrow V (fun _ => Ω) (fun _ => Ξ))
      intro x
      simp only [FiniteProbability.assignmentMass_prod, SymmetricKernel.edgeValue_tensor,
        Finset.prod_mul_distrib, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
      ring
    _ = (∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e) *
        (∑ x : V → Ξ, ν.assignmentMass x * ∏ e ∈ H.edgeFinset, L.edgeValue x e) := by
      rw [Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun x : V → Ω => μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e)
        (fun x : V → Ξ => ν.assignmentMass x * ∏ e ∈ H.edgeFinset, L.edgeValue x e)).symm

end KNRSKernels
end KNRSMod28

-- Module 29: Support.Kernels.FinitePowers
section KNRSMod29
/-!
# Finite tensor powers

Independent powers are indexed by an arbitrary finite type, including the
empty type. All identities and positivity statements retain zero-mass states.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- The independent kernel power with one coordinate for each element of `I`. -/
def power (K : SymmetricKernel Ω) (I : Type*) [Fintype I] :
    SymmetricKernel (I → Ω) where
  val x y := ∏ i, K (x i) (y i)
  symm x y := by
    apply Finset.prod_congr rfl
    intro i _
    exact K.symm (x i) (y i)

@[simp] theorem power_apply (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    (x y : I → Ω) : K.power I x y = ∏ i, K (x i) (y i) := rfl

theorem power_nonneg (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    (hK : ∀ x y, 0 ≤ K x y) (x y : I → Ω) : 0 ≤ K.power I x y :=
  Finset.prod_nonneg fun i _ => hK (x i) (y i)

@[simp] theorem edgeValue_power (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    {V : Type*} (x : V → I → Ω) (e : Sym2 V) :
    (K.power I).edgeValue x e = ∏ i, K.edgeValue (fun v => x v i) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Independent product probability on all assignments of `I` to the state space. -/
noncomputable def power (μ : FiniteProbability Ω) (I : Type*) [Fintype I] :
    FiniteProbability (I → Ω) where
  weight x := ∏ i, μ.weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ => μ.nonneg (x i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [μ.total, Finset.prod_const_one]

@[simp] theorem power_weight (μ : FiniteProbability Ω) (I : Type*) [Fintype I]
    (x : I → Ω) : (μ.power I).weight x = ∏ i, μ.weight (x i) := rfl

@[simp] theorem assignmentMass_power (μ : FiniteProbability Ω) (I : Type*) [Fintype I]
    {V : Type*} [Fintype V] (x : V → I → Ω) :
    (μ.power I).assignmentMass x = ∏ i, μ.assignmentMass (fun v => x v i) := by
  simp only [assignmentMass, power_weight]
  exact Finset.prod_comm

/-- Row integrals multiply over every coordinate, before imposing Markov normalization. -/
theorem power_row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (x : I → Ω) :
    (∑ y, (μ.power I).weight y * K.power I x y) =
      ∏ i, ∑ y, μ.weight y * K (x i) y := by
  simp only [power_weight, SymmetricKernel.power_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => μ.weight y * K (x i) y)).symm

theorem mean_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    (μ.power I).mean (K.power I) = μ.mean K ^ Fintype.card I := by
  calc
    (μ.power I).mean (K.power I) =
        ∑ x, (μ.power I).weight x * (∑ y, (μ.power I).weight y * K.power I x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x : I → Ω, ∏ i, μ.weight (x i) * (∑ y, μ.weight y * K (x i) y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [power_weight, power_row, Finset.prod_mul_distrib]
    _ = ∏ _ : I, ∑ x, μ.weight x * (∑ y, μ.weight y * K x y) :=
      (Fintype.prod_sum (fun (_ : I) x => μ.weight x * (∑ y, μ.weight y * K x y))).symm
    _ = ∏ _ : I, μ.mean K := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = μ.mean K ^ Fintype.card I := by simp only [Finset.prod_const, Finset.card_univ]

theorem isMarkov_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (hK : μ.IsMarkov K) :
    (μ.power I).IsMarkov (K.power I) := by
  intro x hx
  rw [power_weight] at hx
  rw [power_row]
  apply Finset.prod_eq_one
  intro i hi
  exact hK (x i) ((Finset.prod_ne_zero_iff.mp hx) i hi)

theorem weightedMatrix_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    (μ.power I).weightedMatrix (K.power I) =
      fun x y => ∏ i, μ.weightedMatrix K (x i) (y i) := by
  ext x y
  simp only [weightedMatrix, power_weight, SymmetricKernel.power_apply,
    Finset.prod_mul_distrib]

/-- Weighted PSD is preserved by all finite independent powers.
The proof applies Schur products to coordinate lifts of the weighted matrix. -/
theorem isPSD_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (hK : μ.IsPSD K) :
    (μ.power I).IsPSD (K.power I) := by
  change Matrix.PosSemidef ((μ.power I).weightedMatrix (K.power I))
  rw [weightedMatrix_power]
  have hcoord (i : I) : Matrix.PosSemidef
      (fun x y : I → Ω => μ.weightedMatrix K (x i) (y i)) :=
    (show (μ.weightedMatrix K).PosSemidef from hK).submatrix (fun x : I → Ω => x i)
  have hprod (s : Finset I) : Matrix.PosSemidef
      (fun x y : I → Ω => ∏ i ∈ s, μ.weightedMatrix K (x i) (y i)) := by
    induction s using Finset.induction_on with
    | empty =>
        have heq : (fun x y : I → Ω => ∏ i ∈ (∅ : Finset I), μ.weightedMatrix K (x i) (y i)) =
            Matrix.vecMulVec (fun _ : I → Ω => (1 : ℝ)) (star fun _ : I → Ω => (1 : ℝ)) := by
          ext x y; simp [Matrix.vecMulVec]
        rw [heq]
        exact Matrix.posSemidef_vecMulVec_self_star (fun _ : I → Ω => (1 : ℝ))
    | @insert i s hi ih =>
        have heq : (fun x y : I → Ω => ∏ j ∈ insert i s, μ.weightedMatrix K (x j) (y j)) =
            Matrix.hadamard (fun x y => μ.weightedMatrix K (x i) (y i))
              (fun x y => ∏ j ∈ s, μ.weightedMatrix K (x j) (y j)) := by
          ext x y; rw [Finset.prod_insert hi]; rfl
        rw [heq]
        exact (hcoord i).hadamard ih
  exact hprod Finset.univ

end FiniteProbability

/-- Every finite homomorphism density is multiplicative over all power coordinates. -/
theorem finiteDensity_power {Ω V : Type*} [Fintype Ω] [Fintype V]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    finiteDensity H (μ.power I) (K.power I) = finiteDensity H μ K ^ Fintype.card I := by
  calc
    finiteDensity H (μ.power I) (K.power I) =
        ∑ x : V → I → Ω, ∏ i,
          μ.assignmentMass (fun v => x v i) * ∏ e ∈ H.edgeFinset, K.edgeValue (fun v => x v i) e := by
      unfold finiteDensity
      apply Finset.sum_congr rfl
      intro x _
      simp only [FiniteProbability.assignmentMass_power, SymmetricKernel.edgeValue_power]
      rw [Finset.prod_comm (s := H.edgeFinset) (t := Finset.univ), Finset.prod_mul_distrib]
    _ = ∑ x : I → V → Ω, ∏ i,
        μ.assignmentMass (x i) * ∏ e ∈ H.edgeFinset, K.edgeValue (x i) e := by
      apply Fintype.sum_equiv (Equiv.piComm (fun (_ : V) (_ : I) => Ω))
      intro x
      rfl
    _ = ∏ _ : I, ∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e :=
      (Fintype.prod_sum (fun (_ : I) (x : V → Ω) =>
        μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e)).symm
    _ = finiteDensity H μ K ^ Fintype.card I := by
      simp only [finiteDensity, Finset.prod_const, Finset.card_univ]

end KNRSKernels
end KNRSMod29

-- Module 30: Support.Kernels.KernelDensity
section KNRSMod30
/-!
# Homomorphism density on measurable probability spaces

The definition uses a genuine finite product measure on an arbitrary measurable
host space. The finite-space theorem below identifies it with the weighted
finite sum, including zero weights and the empty target vertex type.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

/-- Homomorphism density as a Bochner integral over all vertex assignments.
The definition itself does not require a probability measure or kernel regularity. -/
noncomputable def kernelDensity (H : SimpleGraph V) (μ : Measure Ω)
    (K : SymmetricKernel Ω) : ℝ :=
  ∫ x : V → Ω, ∏ e ∈ H.edgeFinset, K.edgeValue x e ∂Measure.pi (fun _ : V => μ)

@[simp] theorem kernelDensity_const (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) :
    kernelDensity H μ (SymmetricKernel.const c) = c ^ H.edgeSet.ncard := by
  simp only [kernelDensity, SymmetricKernel.edgeValue_const, Finset.prod_const]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]
  simp

@[simp] theorem kernelDensity_bot (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) : kernelDensity (⊥ : SimpleGraph V) μ K = 1 := by
  simp [kernelDensity, SimpleGraph.edgeFinset]

namespace FiniteProbability

variable [Fintype Ω] [MeasurableSingletonClass Ω]

/-- The measure associated to the finite independent power is Mathlib's product measure. -/
theorem toMeasure_power (μ : FiniteProbability Ω) (I : Type*) [Fintype I] :
    (μ.power I).toMeasure = Measure.pi (fun _ : I => μ.toMeasure) := by
  apply Measure.ext_of_singleton
  intro x
  rw [(μ.power I).toMeasure_singleton, power_weight, Measure.pi_singleton]
  simp only [μ.toMeasure_singleton]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => μ.nonneg (x i))

end FiniteProbability

/-- On finite discrete probability spaces the integral density is exactly the
previous finite weighted density. No positivity or Markov hypothesis on the kernel is needed. -/
theorem kernelDensity_toMeasure [Fintype Ω] [MeasurableSingletonClass Ω]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    kernelDensity H μ.toMeasure K = finiteDensity H μ K := by
  unfold kernelDensity
  rw [← μ.toMeasure_power V, (μ.power V).integral_toMeasure]
  rfl


end KNRSKernels
end KNRSMod30

-- Module 31: Support.Kernels.KernelAnalytic
section KNRSMod31
/-!
# Kernel quadratic forms on probability spaces

These definitions use arbitrary measurable probability spaces and an already
chosen pointwise symmetric kernel representative. `KernelRepresentatives.lean`
constructs this representative from an almost-everywhere symmetric kernel.
The finite comparison theorems below assume measurable singletons and allow
zero probability weights.
-/

open scoped BigOperators Classical ENNReal
open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integral of a symmetric kernel over the host square. -/
noncomputable def kernelMean (μ : Measure Ω) (K : SymmetricKernel Ω) : ℝ :=
  ∫ z : Ω × Ω, K z.1 z.2 ∂μ.prod μ

/-- Nonnegativity of the kernel quadratic form on real `L²` functions. -/
def KernelPSD (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ f : Ω → ℝ, MemLp f 2 μ →
    0 ≤ ∫ z : Ω × Ω, f z.1 * K z.1 z.2 * f z.2 ∂μ.prod μ

/-- Row integrals are one almost everywhere with respect to the host measure. -/
def KernelMarkov (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ᵐ x ∂μ, ∫ y, K x y ∂μ = 1

/-- Bounded, nonnegative, PSD kernels in the chosen symmetric representative. -/
structure AdmissibleKernel (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop where
  bounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ)
  nonneg : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2
  psd : KernelPSD μ K

section Probability

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Essential boundedness makes the kernel integrable; Fubini then uses the Markov rows. -/
theorem kernelMean_eq_one (K : SymmetricKernel Ω)
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) : kernelMean μ K = 1 := by
  have hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ) :=
    MemLp.integrable (show (1 : ℝ≥0∞) ≤ ∞ from le_top) hbounded
  rw [kernelMean, MeasureTheory.integral_prod _ hint]
  calc
    (∫ x, ∫ y, K x y ∂μ ∂μ) = ∫ _ : Ω, (1 : ℝ) ∂μ := integral_congr_ae hMarkov
    _ = 1 := by simp

@[simp] theorem kernelMean_const (c : ℝ) :
    kernelMean μ (SymmetricKernel.const c) = c := by
  simp only [kernelMean, SymmetricKernel.const_apply, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- A nonnegative constant kernel has a nonnegative quadratic form. -/
theorem kernelPSD_const (c : ℝ) (hc : 0 ≤ c) :
    KernelPSD μ (SymmetricKernel.const c) := by
  intro f _
  simp only [SymmetricKernel.const_apply]
  have hfun : (fun z : Ω × Ω => f z.1 * c * f z.2) =
      (fun z : Ω × Ω => c * (f z.1 * f z.2)) := by
    funext z
    ring
  rw [hfun, integral_const_mul, integral_prod_mul]
  exact mul_nonneg hc (mul_self_nonneg _)

theorem admissibleKernel_const (c : ℝ) (hc : 0 ≤ c) :
    AdmissibleKernel μ (SymmetricKernel.const c) where
  bounded := memLp_const c
  nonneg := Filter.Eventually.of_forall fun _ => hc
  psd := kernelPSD_const μ c hc

theorem kernelMarkov_one : KernelMarkov μ (SymmetricKernel.const 1) := by
  unfold KernelMarkov
  filter_upwards [] with x
  simp only [SymmetricKernel.const_apply, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

end Probability

namespace FiniteProbability

variable [Fintype Ω] [MeasurableSingletonClass Ω]

/-- Every real function on the finite discrete host belongs to every `Lᵖ` space. -/
theorem memLp_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) (p : ℝ≥0∞) :
    MemLp f p μ.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable (∑ x, ‖f x‖)
  apply Filter.Eventually.of_forall
  intro x
  exact Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x)

/-- The integral quadratic form is exactly the finite weighted bilinear form. -/
theorem integral_quadratic_toMeasure (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (f : Ω → ℝ) :
    (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * f z.2 ∂μ.toMeasure.prod μ.toMeasure) =
      μ.bilinear K f f := by
  rw [μ.integral_prod_toMeasure μ]
  unfold bilinear
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Analytic PSD and finite weighted PSD coincide without positive-weight assumptions. -/
theorem kernelPSD_toMeasure_iff (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    KernelPSD μ.toMeasure K ↔ μ.IsPSD K := by
  rw [μ.isPSD_iff_bilinear_nonneg K]
  constructor
  · intro h f
    have hf := h f (μ.memLp_toMeasure f 2)
    rwa [μ.integral_quadratic_toMeasure K f] at hf
  · intro h f _
    rw [μ.integral_quadratic_toMeasure K f]
    exact h f

@[simp] theorem kernelMean_toMeasure (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    kernelMean μ.toMeasure K = μ.mean K :=
  μ.integral_kernel_toMeasure K

/-- Almost-everywhere Markov normalization is exactly normalization on positive-mass states. -/
theorem kernelMarkov_toMeasure_iff (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    KernelMarkov μ.toMeasure K ↔ μ.IsMarkov K := by
  unfold KernelMarkov
  rw [ae_iff_of_countable]
  simp only [μ.toMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
  constructor
  · intro h x hx
    have hi := h x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))
    rw [μ.integral_toMeasure] at hi
    exact hi
  · intro h x hx
    rw [μ.integral_toMeasure]
    exact h x (ne_of_gt hx)

end FiniteProbability

end KNRSKernels
end KNRSMod31

-- Module 32: Support.Kernels.KernelScaling
section KNRSMod32
/-!
# Scaling kernels and subtracting constant kernels

Density scaling holds for every real scalar, including zero and for graphs
without edges. Subtraction of a constant kernel subtracts a rank-one form.
-/

open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- Subtract the constant kernel `pJ`. -/
def subConst (K : SymmetricKernel Ω) (p : ℝ) : SymmetricKernel Ω where
  val x y := K x y - p
  symm x y := congrArg (fun a => a - p) (K.symm x y)

@[simp] theorem subConst_apply (K : SymmetricKernel Ω) (p : ℝ) (x y : Ω) :
    K.subConst p x y = K x y - p := rfl

/-- Add the constant kernel `pJ`. -/
def addConst (K : SymmetricKernel Ω) (p : ℝ) : SymmetricKernel Ω := K.subConst (-p)

@[simp] theorem addConst_apply (K : SymmetricKernel Ω) (p : ℝ) (x y : Ω) :
    K.addConst p x y = K x y + p := by simp only [addConst, subConst_apply, sub_neg_eq_add]

end SymmetricKernel

variable {Ω V : Type*} [MeasurableSpace Ω]

theorem kernelMean_scale (μ : Measure Ω) (K : SymmetricKernel Ω) (c : ℝ) :
    kernelMean μ (K.scale c) = c * kernelMean μ K := by
  simp only [kernelMean, SymmetricKernel.scale_apply, integral_const_mul]

theorem kernelDensity_scale [Fintype V] (H : SimpleGraph V) (μ : Measure Ω)
    (K : SymmetricKernel Ω) (c : ℝ) :
    kernelDensity H μ (K.scale c) = c ^ H.edgeSet.ncard * kernelDensity H μ K := by
  simp only [kernelDensity, SymmetricKernel.edgeValue_scale, Finset.prod_mul_distrib,
    Finset.prod_const, integral_const_mul]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]

theorem memLp_kernel_scale (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) p (μ.prod μ)) (c : ℝ) :
    MemLp (fun z : Ω × Ω => K.scale c z.1 z.2) p (μ.prod μ) := hK.const_mul c

theorem kernelPSD_scale (μ : Measure Ω) (K : SymmetricKernel Ω)
    (hK : KernelPSD μ K) (c : ℝ) (hc : 0 ≤ c) : KernelPSD μ (K.scale c) := by
  intro f hf
  have hfun : (fun z : Ω × Ω => f z.1 * K.scale c z.1 z.2 * f z.2) =
      (fun z : Ω × Ω => c * (f z.1 * K z.1 z.2 * f z.2)) := by
    funext z
    simp only [SymmetricKernel.scale_apply]
    ring
  rw [hfun, integral_const_mul]
  exact mul_nonneg hc (hK f hf)

theorem admissibleKernel_scale (μ : Measure Ω) (K : SymmetricKernel Ω)
    (hK : AdmissibleKernel μ K) (c : ℝ) (hc : 0 ≤ c) :
    AdmissibleKernel μ (K.scale c) where
  bounded := memLp_kernel_scale μ K ∞ hK.bounded c
  nonneg := hK.nonneg.mono fun _ hz => mul_nonneg hc hz
  psd := kernelPSD_scale μ K hK.psd c hc

section Probability

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem memLp_kernel_subConst (K : SymmetricKernel Ω) (q : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) q (μ.prod μ)) (p : ℝ) :
    MemLp (fun z : Ω × Ω => K.subConst p z.1 z.2) q (μ.prod μ) :=
  hK.sub (memLp_const p)

theorem memLp_kernel_addConst (K : SymmetricKernel Ω) (q : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) q (μ.prod μ)) (p : ℝ) :
    MemLp (fun z : Ω × Ω => K.addConst p z.1 z.2) q (μ.prod μ) :=
  memLp_kernel_subConst μ K q hK (-p)

theorem kernelMean_subConst (K : SymmetricKernel Ω)
    (hK : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) (p : ℝ) :
    kernelMean μ (K.subConst p) = kernelMean μ K - p := by
  simp only [kernelMean, SymmetricKernel.subConst_apply]
  rw [integral_sub hK (integrable_const p)]
  simp

omit [IsProbabilityMeasure μ] in
/-- Bounded kernels act integrably on pairs of integrable test functions. -/
theorem integrable_bilinear_of_bounded (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2) (μ.prod μ) := by
  have hi := (hf.mul_prod hg).mul_of_top_left hK
  convert hi using 1
  funext z
  simp only [Pi.mul_apply]
  ring

/-- Subtracting `pJ` subtracts `p` times the product of the two test integrals. -/
theorem integral_bilinear_subConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (p : ℝ) (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ z : Ω × Ω, f z.1 * K.subConst p z.1 z.2 * g z.2 ∂μ.prod μ) =
      (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ) -
        p * (∫ x, f x ∂μ) * (∫ y, g y ∂μ) := by
  have hfun : (fun z : Ω × Ω => f z.1 * K.subConst p z.1 z.2 * g z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2 - p * (f z.1 * g z.2)) := by
    funext z
    simp only [SymmetricKernel.subConst_apply]
    ring
  rw [hfun, integral_sub (integrable_bilinear_of_bounded μ K hK f g hf hg)
    ((hf.mul_prod hg).const_mul p), integral_const_mul, integral_prod_mul]
  ring

/-- Adding a nonnegative constant to a bounded PSD kernel preserves PSD. -/
theorem kernelPSD_addConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ K) (p : ℝ) (hp : 0 ≤ p) : KernelPSD μ (K.addConst p) := by
  intro f hf
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  rw [SymmetricKernel.addConst, integral_bilinear_subConst μ K hK (-p) f f hf1 hf1]
  simpa only [neg_mul, sub_neg_eq_add, mul_assoc] using
    (add_nonneg (hPSD f hf) (mul_nonneg hp (mul_self_nonneg (∫ x, f x ∂μ))))

/-- Centered positivity implies positivity after restoring a nonnegative constant. -/
theorem kernelPSD_of_subConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (p : ℝ) (hp : 0 ≤ p) (hPSD : KernelPSD μ (K.subConst p)) : KernelPSD μ K := by
  intro f hf
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  have hi := hPSD f hf
  rw [integral_bilinear_subConst μ K hK p f f hf1 hf1] at hi
  have hn : 0 ≤ p * (∫ x, f x ∂μ) * (∫ y, f y ∂μ) := by
    simpa only [mul_assoc] using mul_nonneg hp (mul_self_nonneg (∫ x, f x ∂μ))
  exact hn.trans (sub_nonneg.mp hi)

end Probability


end KNRSKernels
end KNRSMod32

-- Module 33: Support.Kernels.Graphons
section KNRSMod33
/-!
# Graphons and the regular-KNRS property

These definitions follow the fixed source's introduction (equations `local`
and `rknrs`). Regularity concerns the host graphon, not the degrees of the
finite graph. We use the already chosen symmetric representative and express
measurability and the graphon range up to almost-everywhere equality.

The implication from centered PSD to local density is indicator testing. The
reverse implication is not asserted in this module.
-/

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω]

/-- The host kernel has row integral `p` almost everywhere. -/
def KernelRegular (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∫ y, K x y ∂μ = p

/-- Every measurable host subset has the prescribed internal kernel density. -/
def LocallyDense (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  ∀ s : Set Ω, MeasurableSet s →
    p * (μ.real s) ^ 2 ≤ ∫ z in s ×ˢ s, K z.1 z.2 ∂μ.prod μ

/-- A graphon on the canonical Lebesgue probability space `[0,1]`. -/
structure IsGraphon (W : SymmetricKernel unitInterval) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable (fun z : unitInterval × unitInterval =>
    W z.1 z.2) (volume.prod volume)
  bounds : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume,
    0 ≤ W z.1 z.2 ∧ W z.1 z.2 ≤ 1

/-- The target graph lower bound tested on regular, locally dense graphon hosts. -/
def RegularKNRS [Fintype V] (H : SimpleGraph V) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ W : SymmetricKernel unitInterval,
    IsGraphon W → KernelRegular volume W p → LocallyDense volume W p →
      p ^ H.edgeSet.ncard ≤ kernelDensity H volume W

namespace IsGraphon

variable {W : SymmetricKernel unitInterval}

theorem nonneg (hW : IsGraphon W) :
    ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, 0 ≤ W z.1 z.2 :=
  hW.bounds.mono fun _ hz => hz.1

theorem le_one (hW : IsGraphon W) :
    ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, W z.1 z.2 ≤ 1 :=
  hW.bounds.mono fun _ hz => hz.2

theorem bounded (hW : IsGraphon W) :
    MemLp (fun z : unitInterval × unitInterval => W z.1 z.2) ∞ (volume.prod volume) := by
  apply MemLp.of_bound hW.aestronglyMeasurable 1
  filter_upwards [hW.bounds] with z hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2

theorem integrable (hW : IsGraphon W) :
    Integrable (fun z : unitInterval × unitInterval => W z.1 z.2) (volume.prod volume) :=
  MemLp.integrable (show (1 : ℝ≥0∞) ≤ ∞ from le_top) hW.bounded

end IsGraphon

theorem kernelRegular_one_iff (μ : Measure Ω) (K : SymmetricKernel Ω) :
    KernelRegular μ K 1 ↔ KernelMarkov μ K := Iff.rfl

namespace KernelRegular

variable {μ : Measure Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem scale (hK : KernelRegular μ K p) (c : ℝ) :
    KernelRegular μ (K.scale c) (c * p) := by
  filter_upwards [hK] with x hx
  simp only [SymmetricKernel.scale_apply, integral_const_mul, hx]

theorem markov_scale_inv (hK : KernelRegular μ K p) (hp : p ≠ 0) :
    KernelMarkov μ (K.scale p⁻¹) := by
  have hi := hK.scale p⁻¹
  rw [← kernelRegular_one_iff]
  simpa only [inv_mul_cancel₀ hp] using hi

variable [IsProbabilityMeasure μ]

theorem mean_eq (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    kernelMean μ K = p := by
  rw [kernelMean, integral_prod _ hint]
  calc
    (∫ x, ∫ y, K x y ∂μ ∂μ) = ∫ _ : Ω, p ∂μ := integral_congr_ae hK
    _ = p := by simp

theorem subConst (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) (c : ℝ) :
    KernelRegular μ (K.subConst c) (p - c) := by
  filter_upwards [hK, hint.prod_right_ae] with x hx hi
  simp only [SymmetricKernel.subConst_apply]
  rw [integral_sub hi (integrable_const c), hx]
  simp

/-- Centering a regular host gives zero row integrals. -/
theorem subConst_self (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    KernelRegular μ (K.subConst p) 0 := by
  simpa only [sub_self] using hK.subConst hint p

/-- A nonnegative integrable kernel with zero row integrals vanishes almost everywhere. -/
theorem ae_eq_zero_of_nonneg (hK : KernelRegular μ K 0)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hnonneg : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2) :
    (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 (hK.mean_eq hint)

end KernelRegular

namespace LocallyDense

variable {μ : Measure Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem scale (hK : LocallyDense μ K p) (c : ℝ) (hc : 0 ≤ c) :
    LocallyDense μ (K.scale c) (c * p) := by
  intro s hs
  simp only [SymmetricKernel.scale_apply, integral_const_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK s hs) hc

/-- Local density says precisely that the centered internal integrals are nonnegative. -/
theorem subConst_nonneg [IsProbabilityMeasure μ] (hK : LocallyDense μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (s : Set Ω) (hs : MeasurableSet s) :
    0 ≤ ∫ z in s ×ˢ s, K.subConst p z.1 z.2 ∂μ.prod μ := by
  simp only [SymmetricKernel.subConst_apply]
  rw [integral_sub hint.integrableOn (integrable_const p), setIntegral_const,
    measureReal_prod_prod, smul_eq_mul]
  apply sub_nonneg.mpr
  convert hK s hs using 1
  ring

end LocallyDense

/-- The kernel quadratic form of a set indicator is its internal integral. -/
theorem integral_kernel_indicator (μ : Measure Ω) (K : SymmetricKernel Ω)
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ z : Ω × Ω, s.indicator (fun _ => (1 : ℝ)) z.1 * K z.1 z.2 *
      s.indicator (fun _ => (1 : ℝ)) z.2 ∂μ.prod μ) =
      ∫ z in s ×ˢ s, K z.1 z.2 ∂μ.prod μ := by
  rw [← integral_indicator (hs.prod hs)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ s <;>
    simp [hx, hy, Set.mem_prod]

/-- Centered PSD implies local density by testing measurable set indicators. -/
theorem LocallyDense_of_kernelPSD_subConst (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (p : ℝ)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ (K.subConst p)) : LocallyDense μ K p := by
  intro s hs
  have hi := hPSD (s.indicator (fun _ => (1 : ℝ))) ((memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet)
  have hf : Integrable (s.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hsint : (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real s := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [integral_bilinear_subConst μ K hK p _ _ hf hf,
    integral_kernel_indicator μ K s hs, hsint] at hi
  simpa only [pow_two, mul_assoc] using sub_nonneg.mp hi

namespace IsGraphon

variable {W : SymmetricKernel unitInterval}

theorem ae_eq_zero (hW : IsGraphon W) (hreg : KernelRegular volume W 0) :
    (fun z : unitInterval × unitInterval => W z.1 z.2) =ᵐ[volume.prod volume] 0 :=
  hreg.ae_eq_zero_of_nonneg hW.integrable hW.nonneg

theorem ae_eq_one (hW : IsGraphon W) (hreg : KernelRegular volume W 1) :
    (fun z : unitInterval × unitInterval => W z.1 z.2) =ᵐ[volume.prod volume] 1 := by
  have hint : Integrable (fun z : unitInterval × unitInterval => 1 - W z.1 z.2)
      (volume.prod volume) := (integrable_const (1 : ℝ)).sub hW.integrable
  have hn : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, 0 ≤ 1 - W z.1 z.2 :=
    hW.le_one.mono fun _ hz => sub_nonneg.mpr hz
  have hi : (∫ z : unitInterval × unitInterval, 1 - W z.1 z.2 ∂volume.prod volume) = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hW.integrable]
    have hm := hreg.mean_eq hW.integrable
    change (∫ _ : unitInterval × unitInterval, (1 : ℝ) ∂volume.prod volume) -
      kernelMean volume W = 0
    simp [hm]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hint).1 hi
  filter_upwards [hz] with z hz
  exact (sub_eq_zero.mp hz).symm

end IsGraphon


end KNRSKernels
end KNRSMod33

-- Module 34: Support.Kernels.FiniteIntervalRealization
section KNRSMod34
/-!
# Realizing finite probabilities on the unit interval

Mathlib equips `unitInterval` with the restriction of real Lebesgue measure
to the closed unit interval, of total mass one. Its probability representation
theorem applies to finite spaces because their measurable singletons make
them discrete standard Borel spaces. Nonemptiness follows from total mass one;
zero weights require no special treatment.
-/

open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Every finite probability is the law of a measurable label on the standard unit interval. -/
theorem exists_measurePreserving_from_unitInterval (μ : FiniteProbability Ω) :
    ∃ f : unitInterval → Ω, MeasurePreserving f volume μ.toMeasure := by
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure μ.toMeasure
  obtain ⟨f, hf, hmap⟩ := μ.toMeasure.exists_measurable_map_eq
  exact ⟨f, hf, hmap⟩

end KNRSKernels
end KNRSMod34

-- Module 35: Support.Kernels.CoordinateMeasure
section KNRSMod35
/-!
# Two distinct coordinates of a finite product probability

No countable-generation, standard Borel, or atomlessness assumption is imposed
on the host measurable space. The coordinate projections are independent
under the finite product measure.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

/-- Two distinct coordinates have exactly the product law of the host measure. -/
theorem measurePreserving_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) :
    MeasurePreserving (fun x : V → Ω => (x u, x v))
      (Measure.pi (fun _ : V => μ)) (μ.prod μ) := by
  have hindep : iIndepFun (fun i (x : V → Ω) => x i)
      (Measure.pi (fun _ : V => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨(measurable_pi_apply u).prodMk (measurable_pi_apply v), ?_⟩
  have hmap := (hindep.indepFun huv).map_prod_eq_prod_map_map
    (measurable_pi_apply u).aemeasurable (measurable_pi_apply v).aemeasurable
  simpa only [(measurePreserving_eval (fun _ : V => μ) u).map_eq,
    (measurePreserving_eval (fun _ : V => μ) v).map_eq] using hmap

/-- Any almost-everywhere property on the host square pulls back to distinct coordinates. -/
theorem ae_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) {p : Ω × Ω → Prop}
    (hp : ∀ᵐ z ∂μ.prod μ, p z) :
    ∀ᵐ x ∂Measure.pi (fun _ : V => μ), p (x u, x v) :=
  (measurePreserving_coordinatePair μ u v huv).quasiMeasurePreserving.ae hp

theorem aestronglyMeasurable_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) {f : Ω × Ω → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    AEStronglyMeasurable (fun x : V → Ω => f (x u, x v))
      (Measure.pi (fun _ : V => μ)) :=
  hf.comp_quasiMeasurePreserving
    (measurePreserving_coordinatePair μ u v huv).quasiMeasurePreserving

/-- The pullback along two distinct coordinates preserves the integral. -/
theorem integral_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) (f : Ω × Ω → ℝ)
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    ∫ x : V → Ω, f (x u, x v) ∂Measure.pi (fun _ : V => μ) =
      ∫ z, f z ∂μ.prod μ := by
  have hcoord := measurePreserving_coordinatePair μ u v huv
  have hfmap : AEStronglyMeasurable f
      ((Measure.pi (fun _ : V => μ)).map (fun x : V → Ω => (x u, x v))) := by
    rwa [hcoord.map_eq]
  simpa only [hcoord.map_eq] using
    (MeasureTheory.integral_map hcoord.measurable.aemeasurable hfmap).symm


end KNRSKernels
end KNRSMod35

-- Module 36: Support.Kernels.KernelDensityBounds
section KNRSMod36
/-!
# Almost-everywhere invariance and boundedness of graph densities

Every edge uses two distinct vertex variables. This is why an a.e. statement
on the host square suffices, without any assumptions about the diagonal.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

theorem ae_edgeValue_congr (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K L : SymmetricKernel Ω)
    (hKL : (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] (fun z => L z.1 z.2))
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    (fun x : V → Ω => K.edgeValue x e) =ᵐ[Measure.pi (fun _ : V => μ)]
      (fun x => L.edgeValue x e) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact ae_coordinatePair μ u v huv hKL

theorem aestronglyMeasurable_edgeValue (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    AEStronglyMeasurable (fun x : V → Ω => K.edgeValue x e) (Measure.pi (fun _ : V => μ)) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact aestronglyMeasurable_coordinatePair μ u v huv hK

theorem aestronglyMeasurable_edgeProduct (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    AEStronglyMeasurable (fun x : V → Ω => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      (Measure.pi (fun _ : V => μ)) :=
  H.edgeFinset.aestronglyMeasurable_fun_prod (fun e he =>
    aestronglyMeasurable_edgeValue H μ K hK e he)

theorem kernelDensity_congr_ae (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K L : SymmetricKernel Ω)
    (hKL : (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] (fun z => L z.1 z.2)) :
    kernelDensity H μ K = kernelDensity H μ L := by
  apply integral_congr_ae
  filter_upwards [(H.edgeFinset.eventually_all).2
    (fun e he => ae_edgeValue_congr H μ K L hKL e he)] with x hx
  exact Finset.prod_congr rfl hx

theorem ae_edgeValue_bound (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M)
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ), |K.edgeValue x e| ≤ M := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact ae_coordinatePair μ u v huv hK

theorem ae_edgeProduct_bound (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ),
      |∏ e ∈ H.edgeFinset, K.edgeValue x e| ≤ M ^ H.edgeSet.ncard := by
  filter_upwards [(H.edgeFinset.eventually_all).2
    (fun e he => ae_edgeValue_bound H μ K M hK e he)] with x hx
  rw [Finset.abs_prod]
  calc
    (∏ e ∈ H.edgeFinset, |K.edgeValue x e|) ≤ ∏ _e ∈ H.edgeFinset, M :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hx
    _ = M ^ H.edgeSet.ncard := by
      rw [Finset.prod_const]
      exact congrArg (M ^ ·) (Set.ncard_eq_toFinset_card' H.edgeSet).symm

theorem integrable_edgeProduct (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (M : ℝ) (hbound : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    Integrable (fun x : V → Ω => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      (Measure.pi (fun _ : V => μ)) := by
  apply (MemLp.of_bound (p := 1) (aestronglyMeasurable_edgeProduct H μ K hK)
    (M ^ H.edgeSet.ncard) ?_).integrable le_rfl
  simpa only [Real.norm_eq_abs] using ae_edgeProduct_bound H μ K M hbound

theorem kernelDensity_nonneg (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2) :
    0 ≤ kernelDensity H μ K := by
  apply integral_nonneg_of_ae
  have he (e : Sym2 V) (he : e ∈ H.edgeFinset) :
      ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ), 0 ≤ K.edgeValue x e := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : u ≠ v := H.ne_of_adj (by simpa using he)
      exact ae_coordinatePair μ u v huv hK
  filter_upwards [(H.edgeFinset.eventually_all).2 he] with x hx
  exact Finset.prod_nonneg hx

theorem abs_kernelDensity_le (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hbound : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    |kernelDensity H μ K| ≤ M ^ H.edgeSet.ncard := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : V => μ))
    (show ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ),
      ‖∏ e ∈ H.edgeFinset, K.edgeValue x e‖ ≤ M ^ H.edgeSet.ncard by
        simpa only [Real.norm_eq_abs] using ae_edgeProduct_bound H μ K M hbound)
  simpa only [kernelDensity, Real.norm_eq_abs, probReal_univ, mul_one] using h

end KNRSKernels
end KNRSMod36

-- Module 37: Support.Kernels.KernelPullback
section KNRSMod37
/-!
# Pulling kernels back along measure-preserving maps

The host and target measurable spaces are arbitrary. In particular, the map
need not be injective, and no countability or atomlessness hypothesis is used.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω Ξ V : Type*}

/-- Pull a symmetric kernel back along a map of host spaces. -/
def pullback (K : SymmetricKernel Ξ) (f : Ω → Ξ) : SymmetricKernel Ω where
  val x y := K (f x) (f y)
  symm x y := K.symm (f x) (f y)

@[simp] theorem pullback_apply (K : SymmetricKernel Ξ) (f : Ω → Ξ) (x y : Ω) :
    K.pullback f x y = K (f x) (f y) := rfl

@[simp] theorem edgeValue_pullback (K : SymmetricKernel Ξ) (f : Ω → Ξ)
    (x : V → Ω) (e : Sym2 V) :
    (K.pullback f).edgeValue x e = K.edgeValue (fun v => f (x v)) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

variable {Ω Ξ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A.e. strong measurability is preserved under a measure-preserving pullback. -/
theorem aestronglyMeasurable_kernel_pullback (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ξ}
    (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    AEStronglyMeasurable (fun z : Ω × Ω => K.pullback f z.1 z.2) (μ.prod μ) :=
  hK.comp_quasiMeasurePreserving (hf.prod hf).quasiMeasurePreserving

/-- The mean depends only on the law of the host map. -/
theorem kernelMean_pullback (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ξ}
    (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    kernelMean μ (K.pullback f) = kernelMean ν K := by
  have hprod := hf.prod hf
  have hmap : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2)
      ((μ.prod μ).map (Prod.map f f)) := by rwa [hprod.map_eq]
  change (∫ z : Ω × Ω, K.val (f z.1) (f z.2) ∂μ.prod μ) = ∫ z : Ξ × Ξ, K.val z.1 z.2 ∂ν.prod ν
  rw [← hprod.map_eq]
  exact (integral_map hprod.measurable.aemeasurable hmap).symm

/-- Every finite graph density is invariant under a measure-preserving host map. -/
theorem kernelDensity_pullback [Fintype V] (H : SimpleGraph V)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    kernelDensity H μ (K.pullback f) = kernelDensity H ν K := by
  have hpi := measurePreserving_pi (fun _ : V => μ) (fun _ : V => ν) (fun _ => hf)
  have hmap : AEStronglyMeasurable (fun x : V → Ξ => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      ((Measure.pi (fun _ : V => μ)).map (fun x v => f (x v))) := by
    rw [hpi.map_eq]
    exact aestronglyMeasurable_edgeProduct H ν K hK
  simpa only [kernelDensity, SymmetricKernel.edgeValue_pullback, hpi.map_eq] using
    (integral_map hpi.measurable.aemeasurable hmap).symm

/-- Finite weighted kernels can be evaluated on any host with the prescribed label law. -/
theorem kernelDensity_pullback_finite [Fintype V] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) :
    kernelDensity H μ (K.pullback f) = finiteDensity H ν K := by
  rw [kernelDensity_pullback H μ ν.toMeasure hf K
    (measurable_of_countable _).aestronglyMeasurable, kernelDensity_toMeasure]


end KNRSKernels
end KNRSMod37

-- Module 38: Support.Kernels.FiniteAveraging
section KNRSMod38
/-!
# L¹ approximation by finite fiber averages

Labels of zero measure are retained. Division by their mass uses the ordinary
real inverse at zero, and their contribution to every integral is zero.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace KNRSKernels

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
  [Fintype ι] [MeasurableSingletonClass ι]

/-- Integration can be split over all fibers of a finite measurable label map. -/
theorem integral_eq_sum_fibers (μ : Measure α) {c : α → ι} (hc : Measurable c)
    (f : α → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i : ι, ∫ x in c ⁻¹' {i}, f x ∂μ := by
  have hcover : (⋃ i : ι, c ⁻¹' {i}) = Set.univ := by ext x; simp
  have h := integral_iUnion (fun i : ι => hc (measurableSet_singleton i))
    (pairwise_disjoint_fiber c)
    (show IntegrableOn f (⋃ i : ι, c ⁻¹' {i}) μ by simpa only [hcover, integrableOn_univ] using hf)
  simpa only [hcover, Measure.restrict_univ, tsum_fintype] using h

/-- Every real function of finitely many measurable labels is integrable in finite measure. -/
theorem integrable_comp_finite (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (a : ι → ℝ) :
    Integrable (fun x => a (c x)) μ := by
  apply (MemLp.of_bound (p := 1) ((measurable_of_finite a).comp hc).aestronglyMeasurable
    (∑ i : ι, ‖a i‖) ?_).integrable le_rfl
  exact Filter.Eventually.of_forall fun x =>
    Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ (c x))

/-- The average over the fiber containing a point, with value zero on null fibers. -/
noncomputable def fiberAverage (μ : Measure α) (c : α → ι) (f : α → ℝ) (x : α) : ℝ :=
  (∫ y in c ⁻¹' {c x}, f y ∂μ) / μ.real (c ⁻¹' {c x})

theorem integrable_fiberAverage (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) :
    Integrable (fiberAverage μ c f) μ :=
  integrable_comp_finite μ hc (fun i => (∫ y in c ⁻¹' {i}, f y ∂μ) / μ.real (c ⁻¹' {i}))

omit [Fintype ι] in
/-- On a single cell, averaging contracts the distance to any fixed constant. -/
theorem fiberAverage_cell_abs_sub_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ)
    (a : ι → ℝ) (i : ι) :
    (∫ x in c ⁻¹' {i}, |fiberAverage μ c f x - a (c x)| ∂μ) ≤
      ∫ x in c ⁻¹' {i}, |f x - a (c x)| ∂μ := by
  have hs := hc (measurableSet_singleton i)
  have hleft : (∫ x in c ⁻¹' {i}, |fiberAverage μ c f x - a (c x)| ∂μ) =
      μ.real (c ⁻¹' {i}) * |(∫ x in c ⁻¹' {i}, f x ∂μ) / μ.real (c ⁻¹' {i}) - a i| := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_congr_fun hs
    intro x hx
    have hx' : c x = i := hx
    simp only [fiberAverage, hx']
  have hright : (∫ x in c ⁻¹' {i}, |f x - a (c x)| ∂μ) =
      ∫ x in c ⁻¹' {i}, |f x - a i| ∂μ := by
    apply setIntegral_congr_fun hs
    intro x hx
    have hx' : c x = i := hx
    simp only [hx']
  rw [hleft, hright]
  by_cases hz : μ.real (c ⁻¹' {i}) = 0
  · rw [hz, zero_mul]
    exact integral_nonneg (fun x => abs_nonneg _)
  · have hnonneg : 0 ≤ μ.real (c ⁻¹' {i}) := measureReal_nonneg
    calc
      μ.real (c ⁻¹' {i}) * |(∫ x in c ⁻¹' {i}, f x ∂μ) / μ.real (c ⁻¹' {i}) - a i| =
          |(∫ x in c ⁻¹' {i}, f x ∂μ) - μ.real (c ⁻¹' {i}) * a i| := by
        conv_lhs => lhs; rw [← abs_of_nonneg hnonneg]
        rw [← abs_mul]
        congr 1
        rw [mul_sub, mul_div_cancel₀ _ hz]
      _ = |∫ x in c ⁻¹' {i}, f x - a i ∂μ| := by
        rw [integral_sub hf.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in c ⁻¹' {i}, |f x - a i| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - a i)

/-- Averaging contracts the L¹ distance to every function of the same labels. -/
theorem integral_abs_fiberAverage_sub_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ) (a : ι → ℝ) :
    (∫ x, |fiberAverage μ c f x - a (c x)| ∂μ) ≤ ∫ x, |f x - a (c x)| ∂μ := by
  rw [integral_eq_sum_fibers μ hc (fun x => |fiberAverage μ c f x - a (c x)|)
    ((integrable_fiberAverage μ hc f).sub (integrable_comp_finite μ hc a)).abs,
    integral_eq_sum_fibers μ hc (fun x => |f x - a (c x)|)
      (hf.sub (integrable_comp_finite μ hc a)).abs]
  exact Finset.sum_le_sum fun i _ => fiberAverage_cell_abs_sub_le μ hc f hf a i

/-- A good finite-grid approximant makes the corresponding averages good as well. -/
theorem integral_abs_sub_fiberAverage_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ) (a : ι → ℝ) :
    (∫ x, |f x - fiberAverage μ c f x| ∂μ) ≤ 2 * ∫ x, |f x - a (c x)| ∂μ := by
  have ha := integrable_comp_finite μ hc a
  have hA := integrable_fiberAverage μ hc f
  calc
    (∫ x, |f x - fiberAverage μ c f x| ∂μ) ≤
        ∫ x, |f x - a (c x)| + |fiberAverage μ c f x - a (c x)| ∂μ := by
      apply integral_mono (hf.sub hA).abs ((hf.sub ha).abs.add (hA.sub ha).abs)
      intro x
      have h := abs_add_le (f x - a (c x)) (a (c x) - fiberAverage μ c f x)
      simpa only [Pi.sub_apply, Pi.add_apply, sub_add_sub_cancel, abs_sub_comm (a (c x))] using h
    _ = (∫ x, |f x - a (c x)| ∂μ) + ∫ x, |fiberAverage μ c f x - a (c x)| ∂μ :=
      integral_add (hf.sub ha).abs (hA.sub ha).abs
    _ ≤ 2 * ∫ x, |f x - a (c x)| ∂μ := by
      have h := integral_abs_fiberAverage_sub_le μ hc f hf a
      linarith


end KNRSKernels
end KNRSMod38

-- Module 39: Support.Kernels.FiniteKernelPullback
section KNRSMod39
/-!
# Pulling finite weighted kernels back to arbitrary probability spaces

The integral of a test function over each label fiber, divided by that label's
weight, gives a finite test vector. Null fibers have zero integral, so this
construction preserves weighted quadratic forms without positive-weight
assumptions.
-/

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [Fintype Ξ] [MeasurableSingletonClass Ξ]

/-- Every finite kernel has a bounded pullback, for every finite `Lᵖ` exponent or `∞`. -/
theorem memLp_kernel_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (p : ℝ≥0∞) :
    MemLp (fun z : Ω × Ω => K.pullback f z.1 z.2) p (μ.prod μ) := by
  apply MemLp.of_bound
    (aestronglyMeasurable_kernel_pullback μ ν.toMeasure hf K
      (measurable_of_finite _).aestronglyMeasurable)
    (∑ i : Ξ × Ξ, ‖K i.1 i.2‖)
  exact Filter.Eventually.of_forall fun z =>
    Finset.single_le_sum (fun i _ => norm_nonneg (K i.1 i.2))
      (Finset.mem_univ (f z.1, f z.2))

/-- A pair of integrable test functions can be multiplied against a finite pullback. -/
theorem integrable_bilinear_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ) :
    Integrable (fun z : Ω × Ω => g z.1 * K.pullback f z.1 z.2 * h z.2) (μ.prod μ) := by
  have hi := (hg.mul_prod hh).mul_of_top_left (memLp_kernel_pullback_finite μ ν hf K ∞)
  convert hi using 1
  funext z
  simp only [Pi.mul_apply]
  ring

/-- Fiber means of a test function, retaining the coordinates of weight zero. -/
noncomputable def fiberTestVector (μ : Measure Ω) (ν : FiniteProbability Ξ)
    (f : Ω → Ξ) (g : Ω → ℝ) (i : Ξ) : ℝ :=
  (∫ x in f ⁻¹' {i}, g x ∂μ) / ν.weight i

theorem weight_mul_fiberTestVector (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (g : Ω → ℝ) (i : Ξ) :
    ν.weight i * fiberTestVector μ ν f g i = ∫ x in f ⁻¹' {i}, g x ∂μ := by
  by_cases hi : ν.weight i = 0
  · have hn : μ (f ⁻¹' {i}) = 0 := by
      rw [hf.measure_preimage (measurableSet_singleton i).nullMeasurableSet,
        ν.toMeasure_singleton, hi,
        ENNReal.ofReal_zero]
    simp only [fiberTestVector, hi, zero_mul, Measure.restrict_eq_zero.2 hn,
      integral_zero_measure]
  · exact mul_div_cancel₀ _ hi

/-- The pullback bilinear form equals the finite weighted form on fiber means. -/
theorem integral_bilinear_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ z : Ω × Ω, g z.1 * K.pullback f z.1 z.2 * h z.2 ∂μ.prod μ) =
      ν.bilinear K (fiberTestVector μ ν f g) (fiberTestVector μ ν f h) := by
  rw [integral_eq_sum_fibers (μ.prod μ) (c := Prod.map f f)
    (hf.measurable.prodMap hf.measurable) _
    (integrable_bilinear_pullback_finite μ ν hf K g h hg hh), Fintype.sum_prod_type]
  unfold FiniteProbability.bilinear
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hcell : (Prod.map f f) ⁻¹' {(i, j)} = (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}) := by
    ext z
    simp [Prod.map, Prod.mk.injEq]
  rw [hcell]
  calc
    (∫ z in (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}),
        g z.1 * K.pullback f z.1 z.2 * h z.2 ∂μ.prod μ) =
        ∫ z in (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}), (g z.1 * K i j) * h z.2 ∂μ.prod μ := by
      apply setIntegral_congr_fun ((hf.measurable (measurableSet_singleton i)).prod
        (hf.measurable (measurableSet_singleton j)))
      intro z hz
      simp only [SymmetricKernel.pullback_apply, show f z.1 = i from hz.1,
        show f z.2 = j from hz.2]
    _ = (∫ x in f ⁻¹' {i}, g x ∂μ) * K i j * (∫ y in f ⁻¹' {j}, h y ∂μ) := by
      rw [← Measure.prod_restrict, integral_prod_mul (fun x => g x * K i j) h,
        integral_mul_const]
    _ = ν.weight i * fiberTestVector μ ν f g i * K i j *
        ν.weight j * fiberTestVector μ ν f h j := by
      rw [← weight_mul_fiberTestVector μ ν hf g i,
        ← weight_mul_fiberTestVector μ ν hf h j]
      ring

/-- Finite weighted PSD is preserved by a measure-preserving pullback. -/
theorem kernelPSD_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hPSD : ν.IsPSD K) : KernelPSD μ (K.pullback f) := by
  intro g hg
  have hg1 : Integrable g μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hg
  rw [integral_bilinear_pullback_finite μ ν hf K g g hg1 hg1]
  exact ((ν.isPSD_iff_bilinear_nonneg K).1 hPSD) _

/-- Support-wise finite Markov normalization becomes almost-everywhere normalization. -/
theorem kernelMarkov_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hMarkov : ν.IsMarkov K) : KernelMarkov μ (K.pullback f) := by
  have hrows := hf.quasiMeasurePreserving.ae ((ν.kernelMarkov_toMeasure_iff K).2 hMarkov)
  filter_upwards [hrows] with x hx
  have hm : AEStronglyMeasurable (fun j => K (f x) j) (μ.map f) :=
    (measurable_of_finite _).aestronglyMeasurable
  have hi := (integral_map hf.measurable.aemeasurable hm).symm
  rw [hf.map_eq] at hi
  exact hi.trans hx

omit [MeasurableSingletonClass Ξ] in
/-- Nonnegativity transfers even when it is assumed only almost everywhere on the finite host. -/
theorem kernel_nonneg_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ)
    (hK : ∀ᵐ z : Ξ × Ξ ∂ν.toMeasure.prod ν.toMeasure, 0 ≤ K z.1 z.2) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K.pullback f z.1 z.2 :=
  (hf.prod hf).quasiMeasurePreserving.ae hK

/-- A finite nonnegative PSD kernel gives an admissible kernel on any prescribed host law. -/
theorem admissibleKernel_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hK : ∀ i j, 0 ≤ K i j) (hPSD : ν.IsPSD K) :
    AdmissibleKernel μ (K.pullback f) where
  bounded := memLp_kernel_pullback_finite μ ν hf K ∞
  nonneg := Filter.Eventually.of_forall fun z => hK (f z.1) (f z.2)
  psd := kernelPSD_pullback_finite μ ν hf K hPSD

/-- The analytic admissible-kernel interface also pulls back from a finite host. -/
theorem admissibleKernel_pullback_of_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hK : AdmissibleKernel ν.toMeasure K) :
    AdmissibleKernel μ (K.pullback f) where
  bounded := memLp_kernel_pullback_finite μ ν hf K ∞
  nonneg := kernel_nonneg_pullback_finite μ ν hf K hK.nonneg
  psd := kernelPSD_pullback_finite μ ν hf K ((ν.kernelPSD_toMeasure_iff K).1 hK.psd)


end KNRSKernels
end KNRSMod39

-- Module 40: Support.Kernels.KernelCentered
section KNRSMod40
/-!
# Centering bounded PSD Markov kernels

All kernels and test functions are controlled almost everywhere. Integrability
is proved before using linearity or Fubini, on arbitrary probability spaces.
The centered kernel is PSD but is not asserted to be nonnegative.
-/

open scoped ENNReal
open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real bilinear integral associated to a kernel. -/
noncomputable def kernelBilinear (μ : Measure Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) : ℝ :=
  ∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)

/-- Bounded kernels give integrable bilinear integrands for all `L²` tests. -/
theorem kernelBilinear_integrable
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2) (μ.prod μ) := by
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num) hf
  have hg1 : Integrable g μ := MemLp.integrable (by norm_num) hg
  have hprod := (hf1.mul_prod hg1).mul_of_top_right hbounded
  apply hprod.congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [Pi.mul_apply]
    ring

theorem kernelQuadratic_integrable
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * f z.2) (μ.prod μ) :=
  kernelBilinear_integrable μ K hbounded hf hf

theorem kernelBilinear_symm (f g : Ω → ℝ) :
    kernelBilinear μ K f g = kernelBilinear μ K g f := by
  unfold kernelBilinear
  calc
    (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ) =
        ∫ z : Ω × Ω,
          (fun w : Ω × Ω => g w.1 * K w.1 w.2 * f w.2) z.swap ∂μ.prod μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change f z.1 * K z.1 z.2 * g z.2 = g z.2 * K z.2 z.1 * f z.1
        rw [K.symm z.2 z.1]
        ring
    _ = ∫ z : Ω × Ω, g z.1 * K z.1 z.2 * f z.2 ∂μ.prod μ :=
      integral_prod_swap (μ := μ) (ν := μ) (fun z : Ω × Ω => g z.1 * K z.1 z.2 * f z.2)

theorem kernelBilinear_sub_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    kernelBilinear μ K (fun x => f x - g x) h =
      kernelBilinear μ K f h - kernelBilinear μ K g h := by
  have hfun : (fun z : Ω × Ω => (f z.1 - g z.1) * K z.1 z.2 * h z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * h z.2 - g z.1 * K z.1 z.2 * h z.2) := by
    funext z
    ring
  unfold kernelBilinear
  rw [hfun, integral_sub (kernelBilinear_integrable μ K hbounded hf hh)
    (kernelBilinear_integrable μ K hbounded hg hh)]

theorem kernelBilinear_sub_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    kernelBilinear μ K f (fun x => g x - h x) =
      kernelBilinear μ K f g - kernelBilinear μ K f h := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_sub_left μ K hbounded hg hh hf,
    kernelBilinear_symm μ K g f, kernelBilinear_symm μ K h f]

omit [IsProbabilityMeasure μ] in
theorem kernelBilinear_const_mul_left (c : ℝ) (f g : Ω → ℝ) :
    kernelBilinear μ K (fun x => c * f x) g = c * kernelBilinear μ K f g := by
  have hfun : (fun z : Ω × Ω => (c * f z.1) * K z.1 z.2 * g z.2) =
      (fun z : Ω × Ω => c * (f z.1 * K z.1 z.2 * g z.2)) := by
    funext z
    ring
  unfold kernelBilinear
  rw [hfun, integral_const_mul]

theorem kernelBilinear_const_mul_right (c : ℝ) (f g : Ω → ℝ) :
    kernelBilinear μ K f (fun x => c * g x) = c * kernelBilinear μ K f g := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_const_mul_left,
    kernelBilinear_symm μ K g f]

theorem kernelBilinear_sub_const_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) :
    kernelBilinear μ K (fun x => f x - c) g =
      kernelBilinear μ K f g - c * kernelBilinear μ K (fun _ => 1) g := by
  rw [kernelBilinear_sub_left μ K hbounded hf (memLp_const c) hg]
  have hc := kernelBilinear_const_mul_left μ K c (fun _ => 1) g
  simpa only [mul_one] using congrArg (fun t => kernelBilinear μ K f g - t) hc

theorem kernelBilinear_sub_const_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) :
    kernelBilinear μ K f (fun x => g x - c) =
      kernelBilinear μ K f g - c * kernelBilinear μ K f (fun _ => 1) := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_sub_const_left μ K hbounded hg hf c,
    kernelBilinear_symm μ K g f, kernelBilinear_symm μ K (fun _ => 1) f]

/-- The Markov identity is used only almost everywhere in the outer integral. -/
theorem kernelBilinear_one_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    kernelBilinear μ K f (fun _ => 1) = ∫ x, f x ∂μ := by
  have hint : Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2) (μ.prod μ) := by
    simpa only [mul_one] using kernelBilinear_integrable μ K hbounded hf (memLp_const (1 : ℝ))
  simp only [kernelBilinear, mul_one]
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hMarkov] with x hx
  rw [hx, mul_one]

theorem kernelBilinear_one_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    kernelBilinear μ K (fun _ => 1) g = ∫ x, g x ∂μ := by
  rw [kernelBilinear_symm μ K (fun _ => 1) g, kernelBilinear_one_right μ K hbounded hMarkov hg]

theorem kernelCentered_memLp
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ)) :
    MemLp (fun z : Ω × Ω => K.centered z.1 z.2) ∞ (μ.prod μ) := by
  convert hbounded.sub (memLp_const (1 : ℝ)) using 1
  rfl

/-- Centering the kernel subtracts the product of the test-function integrals. -/
theorem kernelBilinear_centered
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    kernelBilinear μ K.centered f g =
      kernelBilinear μ K f g - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hprod := (MemLp.integrable (by norm_num) hf).mul_prod
    (MemLp.integrable (by norm_num) hg)
  have hfun : (fun z : Ω × Ω => f z.1 * (K z.1 z.2 - 1) * g z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2 - f z.1 * g z.2) := by
    funext z
    ring
  simp only [kernelBilinear, SymmetricKernel.centered_apply]
  rw [hfun, integral_sub (kernelBilinear_integrable μ K hbounded hf hg) hprod,
    integral_prod_mul]

/-- Centering the kernel is the same quadratic form as centering the test function. -/
theorem kernelBilinear_centered_diagonal
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    kernelBilinear μ K.centered f f =
      kernelBilinear μ K (fun x => f x - ∫ y, f y ∂μ) (fun x => f x - ∫ y, f y ∂μ) := by
  let c : ℝ := ∫ y, f y ∂μ
  have hshift : MemLp (fun x => f x - c) 2 μ := hf.sub (memLp_const c)
  change kernelBilinear μ K.centered f f =
    kernelBilinear μ K (fun x => f x - c) (fun x => f x - c)
  rw [kernelBilinear_centered μ K hbounded hf hf,
    kernelBilinear_sub_const_left μ K hbounded hf hshift c,
    kernelBilinear_sub_const_right μ K hbounded hf hf c,
    kernelBilinear_sub_const_right μ K hbounded (memLp_const (1 : ℝ)) hf c,
    kernelBilinear_one_right μ K hbounded hMarkov hf,
    kernelBilinear_one_left μ K hbounded hMarkov hf,
    kernelBilinear_one_right μ K hbounded hMarkov (memLp_const (1 : ℝ))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  dsimp only [c]
  ring

/-- A bounded PSD Markov kernel remains PSD after subtracting the constant-one kernel. -/
theorem kernelPSD_centered
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ K) (hMarkov : KernelMarkov μ K) : KernelPSD μ K.centered := by
  intro f hf
  change 0 ≤ kernelBilinear μ K.centered f f
  rw [kernelBilinear_centered_diagonal μ K hbounded hMarkov hf]
  exact hPSD (fun x => f x - ∫ y, f y ∂μ) (hf.sub (memLp_const _))

end KNRSKernels
end KNRSMod40

-- Module 41: Support.Kernels.TypeClasses
section KNRSMod41
/-!
# Coordinate types

A word is classified by the multiplicity of each symbol. There are at
most `(r + 1)^k` possible profiles for length `r` over `k` symbols, and
any two words of the same type differ by a coordinate permutation.
-/

open scoped BigOperators Classical

namespace KNRSKernels
namespace CoordinateTypes

variable {I Ω : Type*} [Fintype I]

/-- A coordinate type records each symbol multiplicity, with its elementary bound. -/
noncomputable def profile (x : I → Ω) : Ω → Fin (Fintype.card I + 1) :=
  fun a => ⟨Fintype.card {i // x i = a},
    Nat.lt_succ_of_le (Fintype.card_subtype_le (fun i => x i = a))⟩

@[simp] theorem profile_val (x : I → Ω) (a : Ω) :
    (profile x a).val = Fintype.card {i // x i = a} := rfl

/-- Permuting coordinates preserves the type. -/
theorem profile_comp_perm (x : I → Ω) (e : Equiv.Perm I) :
    profile (x ∘ e) = profile x := by
  funext a
  apply Fin.ext
  exact Fintype.card_congr (e.subtypeEquiv (fun i => Iff.rfl))

/-- Equality of types is realized by an actual coordinate permutation. -/
theorem exists_perm_of_profile_eq {x y : I → Ω} (h : profile x = profile y) :
    ∃ e : Equiv.Perm I, ∀ i, x (e i) = y i := by
  have hc (a : Ω) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    exact (congrArg (fun p => (p a).val) h).symm
  let ef (a : Ω) : {i // y i = a} ≃ {i // x i = a} :=
    Fintype.equivOfCardEq (hc a)
  let e : Equiv.Perm I :=
    (Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv x))
  refine ⟨e, fun i => ?_⟩
  exact (ef (y i) ⟨i, rfl⟩).property

theorem profile_eq_iff_exists_perm (x y : I → Ω) :
    profile x = profile y ↔ ∃ e : Equiv.Perm I, ∀ i, x (e i) = y i := by
  refine ⟨exists_perm_of_profile_eq, ?_⟩
  rintro ⟨e, he⟩
  have hxy : x ∘ e = y := funext he
  rw [← hxy, profile_comp_perm]

/-- Product weights are constant within a coordinate type. -/
theorem prod_eq_of_profile_eq {M : Type*} [CommMonoid M] (w : Ω → M)
    {x y : I → Ω} (h : profile x = profile y) :
    (∏ i, w (x i)) = ∏ i, w (y i) := by
  obtain ⟨e, he⟩ := exists_perm_of_profile_eq h
  calc
    (∏ i, w (x i)) = ∏ i, w (x (e i)) := (Equiv.prod_comp e _).symm
    _ = ∏ i, w (y i) := by simp_rw [he]

/-- The ambient profile space has the following polynomial cardinality. -/
theorem card_profile_space [Fintype Ω] :
    Fintype.card (Ω → Fin (Fintype.card I + 1)) =
      (Fintype.card I + 1) ^ Fintype.card Ω := by
  simp

/-- In particular the set of nonempty coordinate types has at most that size. -/
theorem card_realized_profiles_le [Fintype Ω] :
    Fintype.card (Set.range (profile : (I → Ω) → Ω → Fin (Fintype.card I + 1))) ≤
      (Fintype.card I + 1) ^ Fintype.card Ω := by
  rw [← card_profile_space]
  exact Fintype.card_subtype_le _

end CoordinateTypes
end KNRSKernels
end KNRSMod41

-- Module 42: Support.Kernels.FiniteReweighting
section KNRSMod42
/-!
# Reweighting and restriction of finite kernels

Reweighting requires only inclusion of measure supports. Restrictions use the
conditional probability on a finite subset of positive mass. The density bound
allows every finite simple target, including empty targets and isolated vertices.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω V : Type*}

/-- Restrict a kernel to a finite subset of states. -/
def restrict (K : SymmetricKernel Ω) (s : Finset Ω) : SymmetricKernel s :=
  ⟨fun x y => K x.val y.val, fun x y => K.symm x.val y.val⟩

@[simp] theorem restrict_apply (K : SymmetricKernel Ω) (s : Finset Ω) (x y : s) :
    K.restrict s x y = K x.val y.val := rfl

theorem restrict_nonneg (K : SymmetricKernel Ω) (s : Finset Ω)
    (hK : ∀ x y, 0 ≤ K x y) : ∀ x y, 0 ≤ K.restrict s x y :=
  fun x y => hK x.val y.val

@[simp] theorem edgeValue_restrict (K : SymmetricKernel Ω) (s : Finset Ω)
    (x : V → s) (e : Sym2 V) :
    (K.restrict s).edgeValue x e = K.edgeValue (fun v => (x v).val) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω V : Type*} [Fintype Ω]

/-- PSD is preserved by a new measure whose support lies in the old support. -/
theorem isPSD_reweight (μ ν : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K)
    (hsupport : ∀ x, ν.weight x ≠ 0 → μ.weight x ≠ 0) : ν.IsPSD K := by
  apply (ν.isPSD_iff_bilinear_nonneg K).2
  intro f
  let g : Ω → ℝ := fun x => (μ.weight x)⁻¹ * (ν.weight x * f x)
  have hg : (fun x => μ.weight x * g x) = (fun x => ν.weight x * f x) := by
    funext x
    by_cases hx : ν.weight x = 0
    · simp only [g, hx, zero_mul, mul_zero]
    · dsimp only [g]
      rw [← mul_assoc, mul_inv_cancel₀ (hsupport x hx), one_mul]
  have h := (μ.isPSD_iff_bilinear_nonneg K).1 hK g
  rw [μ.bilinear_eq_weighted_dotProduct, hg] at h
  rw [ν.bilinear_eq_weighted_dotProduct]
  exact h

/-- Probability mass of a finite set of states. -/
def mass (μ : FiniteProbability Ω) (s : Finset Ω) : ℝ :=
  ∑ x ∈ s, μ.weight x

theorem mass_nonneg (μ : FiniteProbability Ω) (s : Finset Ω) : 0 ≤ μ.mass s :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

theorem mass_le_one (μ : FiniteProbability Ω) (s : Finset Ω) : μ.mass s ≤ 1 := by
  calc
    μ.mass s ≤ ∑ x, μ.weight x := Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.total

/-- The normalized conditional probability on a subset of positive mass. -/
noncomputable def condition (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) : FiniteProbability s where
  weight x := μ.weight x.val / μ.mass s
  nonneg x := div_nonneg (μ.nonneg x.val) (le_of_lt hs)
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_coe_sort]
    exact mul_inv_cancel₀ (ne_of_gt hs)

@[simp] theorem condition_weight (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) (x : s) :
    (μ.condition s hs).weight x = μ.weight x.val / μ.mass s := rfl

/-- Restricting to a subset and normalizing its measure preserves PSD. -/
theorem isPSD_condition (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K) (s : Finset Ω) (hs : 0 < μ.mass s) :
    (μ.condition s hs).IsPSD (K.restrict s) := by
  have hsub := (show (μ.weightedMatrix K).PosSemidef from hK).submatrix
    (fun x : s => x.val)
  have hmatrix : (μ.condition s hs).weightedMatrix (K.restrict s) =
      (μ.mass s)⁻¹ ^ 2 • (μ.weightedMatrix K).submatrix
        (fun x : s => x.val) (fun x : s => x.val) := by
    ext x y
    simp only [weightedMatrix, condition_weight, SymmetricKernel.restrict_apply,
      Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  change ((μ.condition s hs).weightedMatrix (K.restrict s)).PosSemidef
  rw [hmatrix]
  exact hsub.smul (sq_nonneg ((μ.mass s)⁻¹))

theorem condition_assignmentMass [Fintype V] (μ : FiniteProbability Ω)
    (s : Finset Ω) (hs : 0 < μ.mass s) (x : V → s) :
    μ.mass s ^ Fintype.card V * (μ.condition s hs).assignmentMass x =
      μ.assignmentMass (fun v => (x v).val) := by
  simp only [assignmentMass, condition_weight, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  calc
    μ.mass s ^ Fintype.card V * ((∏ v, μ.weight (x v).val) / μ.mass s ^ Fintype.card V) =
        (∏ v, μ.weight (x v).val) * (μ.mass s ^ Fintype.card V / μ.mass s ^ Fintype.card V) := by
      ring
    _ = ∏ v, μ.weight (x v).val := by
      rw [div_self (pow_ne_zero _ (ne_of_gt hs)), mul_one]

/-- The edge integral under conditional probability, before selecting any partition. -/
theorem condition_mean (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
      ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
  calc
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
        ∑ x : s, ∑ y : s, μ.weight x.val * μ.weight y.val * K x.val y.val := by
      simp only [mean, condition_weight, SymmetricKernel.restrict_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        μ.mass s ^ 2 * (μ.weight x.val / μ.mass s * (μ.weight y.val / μ.mass s) *
            K x.val y.val) = (μ.mass s / μ.mass s) ^ 2 *
            (μ.weight x.val * μ.weight y.val * K x.val y.val) := by ring
        _ = μ.weight x.val * μ.weight y.val * K x.val y.val := by
          rw [div_self (ne_of_gt hs)]
          ring
    _ = ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
      rw [Finset.sum_coe_sort s
        (fun x : Ω => ∑ y : s, μ.weight x * μ.weight y.val * K x y.val)]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_coe_sort s (fun y : Ω => μ.weight x * μ.weight y * K x y)

end FiniteProbability

section Density

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

/-- The mass-normalized restricted density is the original sum over assignments
whose values all lie in the selected subset. -/
theorem finiteDensity_condition_identity (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ Fintype.card V * finiteDensity H (μ.condition s hs) (K.restrict s) =
      ∑ x : V → s, μ.assignmentMass (fun v => (x v).val) *
        ∏ e ∈ H.edgeFinset, K.edgeValue (fun v => (x v).val) e := by
  simp only [finiteDensity, Finset.mul_sum, SymmetricKernel.edgeValue_restrict]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, μ.condition_assignmentMass s hs x]

/-- Restricting a nonnegative kernel costs at most the vertex power of the mass.
No nonemptiness, connectedness, or edge assumption is imposed on the target. -/
theorem finiteDensity_condition_le (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y)
    (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ Fintype.card V * finiteDensity H (μ.condition s hs) (K.restrict s) ≤
      finiteDensity H μ K := by
  let extend : (V → s) → (V → Ω) := fun x v => (x v).val
  let term : (V → Ω) → ℝ := fun x =>
    μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e
  have hinj : Function.Injective extend := by
    intro x y hxy
    funext v
    apply Subtype.ext
    exact congrFun hxy v
  have hnonneg : ∀ x, 0 ≤ term x := by
    intro x
    exact mul_nonneg (μ.assignmentMass_nonneg x)
      (Finset.prod_nonneg fun e _ => K.edgeValue_nonneg hK x e)
  rw [finiteDensity_condition_identity H μ K s hs]
  change (∑ x : V → s, term (extend x)) ≤ ∑ x : V → Ω, term x
  calc
    ∑ x : V → s, term (extend x) =
        ∑ x ∈ Finset.univ.image extend, term x :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ x : V → Ω, term x := Finset.sum_le_univ_sum_of_nonneg hnonneg

end Density


end KNRSKernels
end KNRSMod42
