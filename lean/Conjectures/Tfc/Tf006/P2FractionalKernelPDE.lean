import Conjectures.Tfc.Tf006.P2FractionalExtensionKernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual spatial Hessian and weighted PDE of the fundamental kernel

F044 / TF006, CS Section 2.2 and Cabre--Sire Proposition 3.9.
The positive-height squared norm gives genuine first and second Frechet
derivatives at every spatial point. The orthonormal Hessian trace and the
genuine second height derivative give the weighted extension equation.
The original Gamma factor is retained. This is the kernel PDE only:
legitimate differentiation of its L1 convolution is a separate consumer.
-/

noncomputable section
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
