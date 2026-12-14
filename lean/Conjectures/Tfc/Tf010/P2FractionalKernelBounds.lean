import Conjectures.Tfc.Tf010.P2FractionalExtensionKernel
import Conjectures.Tfc.Tf010.P2FractionalHeightDerivative
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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

private def innerLinear (N : ℕ) : Space N →L[ℝ] (Space N →L[ℝ] ℝ) := innerSL ℝ

def extendedRieszSpatialGradient (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) :
    Space N →L[ℝ] ℝ :=
  (rieszConstant N alpha * (alpha - (N : ℝ)) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) • innerSL ℝ x

def extendedRieszSpatialHessian (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  (rieszConstant N alpha * (alpha - (N : ℝ)) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) • innerLinear N +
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
end
end


section

/-!
# Actual derivative-row domination for the fundamental extension

F044 / TF006. These global-in-space bounds at positive height, and the
second-height bound on an actual positive-height neighborhood, pay the
genuine L1 convolution differentiation inputs. They are not the sharper
near-boundary estimates needed for the weighted gradient energy.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

def extendedRieszFirstBound (N : ℕ) (alpha y : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    ((y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) +
      (y ^ 2) ^ ((alpha - (N : ℝ)) / 2))

def extendedRieszSecondBound (N : ℕ) (alpha y : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * ((N : ℝ) + 3 - alpha) *
    (y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)

private theorem power_step {B p : ℝ} (hB : 0 < B) : B ^ (p - 1) * B = B ^ p := by
  calc
    B ^ (p - 1) * B = B ^ (p - 1) * B ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = B ^ ((p - 1) + 1) := by rw [← Real.rpow_add hB]
    _ = B ^ p := by congr 1; ring

theorem extendedRieszSpatialGradient_continuous (N : ℕ) (alpha : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : Space N => extendedRieszSpatialGradient N alpha x y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (extendedRieszSpatialGradient_hasFDerivAt N alpha x hy).continuousAt

private theorem continuous_sum_of_maps {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {a b : E → F} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => a x + b x) := ha.add hb

theorem extendedRieszSpatialHessian_continuous (N : ℕ) (alpha : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : Space N => extendedRieszSpatialHessian N alpha x y) := by
  have hb : Continuous (fun x : Space N => ‖x‖ ^ 2 + y ^ 2) :=
    (continuous_norm.pow 2).add continuous_const
  have hp (p : ℝ) : Continuous (fun x : Space N => (‖x‖ ^ 2 + y ^ 2) ^ p) :=
    hb.rpow_const (fun x => Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
      exact this.ne'))
  have hi : Continuous (fun x : Space N => innerSL ℝ x) :=
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).continuous
  have hA : Continuous (fun x : Space N =>
      (rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) •
        innerLinear N) :=
    ((hp _).const_mul _).smul (continuous_const (y := innerLinear N))
  have hD : Continuous (fun x : Space N =>
      (rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x) :=
    ((hp _).const_mul _).smul hi
  have hR : Continuous (fun x : Space N =>
      ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x).smulRight
          (innerSL ℝ x)) :=
    isBoundedBilinearMap_smulRight.continuous.comp (hD.prodMk hi)
  exact continuous_sum_of_maps (F := Space N →L[ℝ] (Space N →L[ℝ] ℝ)) hA hR

theorem extendedRieszHeightSecondDerivative_continuous_row (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Continuous (fun z : Space N => extendedRieszHeightSecondDerivative N alpha (x - z) y) := by
  have hb : Continuous (fun z : Space N => ‖x - z‖ ^ 2 + y ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hp (p : ℝ) : Continuous (fun z : Space N => (‖x - z‖ ^ 2 + y ^ 2) ^ p) :=
    hb.rpow_const (fun z => Or.inl (show ‖x - z‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x - z‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x - z‖, sq_pos_of_pos hy]
      exact this.ne'))
  exact ((hp _).add ((hp _).const_mul ((alpha - (N : ℝ) - 2) * y ^ 2))).const_mul
    (rieszConstant N alpha * (alpha - (N : ℝ)))

theorem extendedRieszSpatialGradient_norm {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ =
      rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ‖x‖ := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  simp only [extendedRieszSpatialGradient, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
    abs_of_neg (sub_neg.mpr haN), abs_of_pos (Real.rpow_pos_of_pos hb _), neg_sub]

/-- A finite bound at each positive height, uniform over all spatial points. -/
theorem extendedRieszSpatialGradient_uniform_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ ≤ extendedRieszFirstBound N alpha y := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  let p : ℝ := (alpha - (N : ℝ)) / 2
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hb : y ^ 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖]
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have hg : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hx : ‖x‖ ≤ 1 + B := by
    have hsq : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
    dsimp [B]
    nlinarith [sq_nonneg y, norm_nonneg x]
  rw [extendedRieszSpatialGradient_norm ha haN x hy]
  change rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ (p - 1) * ‖x‖ ≤ _
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ (p - 1) * (1 + B) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg hg (Real.rpow_nonneg hB.le _))
    _ = rieszConstant N alpha * ((N : ℝ) - alpha) * (B ^ (p - 1) + B ^ p) := by
      rw [mul_add, mul_one]
      rw [show rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ (p - 1) * B =
        (rieszConstant N alpha * ((N : ℝ) - alpha)) * (B ^ (p - 1) * B) by ring,
        power_step hB]
      ring
    _ ≤ extendedRieszFirstBound N alpha y := by
      apply mul_le_mul_of_nonneg_left _ hg
      exact add_le_add (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) hb (by linarith))
        (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) hb hp)

theorem extendedRieszSpatialHessian_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialHessian N alpha x y‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * ((N : ℝ) + 3 - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  let p : ℝ := (alpha - (N : ℝ)) / 2
  let g : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  let h : ℝ := (N : ℝ) + 2 - alpha
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hg : 0 ≤ g := by
    dsimp [g]
    exact mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hh : 0 ≤ h := by dsimp [h]; linarith
  let A : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
    (rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)) • innerSL ℝ
  let R : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
    ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
      B ^ (p - 2)) • innerSL ℝ x).smulRight (innerSL ℝ x)
  have hfirst : ‖A‖ ≤ g * B ^ (p - 1) := by
    have hc : ‖rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)‖ =
        g * B ^ (p - 1) := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
        abs_of_neg (sub_neg.mpr haN), abs_of_pos (Real.rpow_pos_of_pos hB _), neg_sub, g]
    apply ContinuousLinearMap.opNorm_le_bound A (mul_nonneg hg (Real.rpow_nonneg hB.le _))
    intro v
    change ‖(rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)) • innerSL ℝ v‖ ≤
      (g * B ^ (p - 1)) * ‖v‖
    rw [norm_smul, innerSL_apply_norm, hc]
  have hrank : ‖R‖ = g * h * B ^ (p - 2) * ‖x‖ ^ 2 := by
    dsimp only [R]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
      abs_of_neg (sub_neg.mpr haN),
      abs_of_neg (by linarith : alpha - (N : ℝ) - 2 < 0),
      abs_of_pos (Real.rpow_pos_of_pos hB _), neg_sub]
    dsimp [g, h]
    ring
  change ‖A + R‖ ≤ _
  calc
    ‖A + R‖ ≤ ‖A‖ + ‖R‖ := norm_add_le A R
    _ ≤ g * B ^ (p - 1) + g * h * B ^ (p - 2) * ‖x‖ ^ 2 := add_le_add hfirst hrank.le
    _ ≤ g * B ^ (p - 1) + g * h * B ^ (p - 2) * B := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (by dsimp [B]; nlinarith [sq_nonneg y])
        (mul_nonneg (mul_nonneg hg hh) (Real.rpow_nonneg hB.le _))
    _ = g * (1 + h) * B ^ (p - 1) := by
      have he : B ^ (p - 2) * B = B ^ (p - 1) := by
        have hpw := power_step (p := p - 1) hB
        have hexp : p - 1 - 1 = p - 2 := by ring
        rwa [hexp] at hpw
      calc
        g * B ^ (p - 1) + g * h * B ^ (p - 2) * B =
          g * B ^ (p - 1) + g * h * (B ^ (p - 2) * B) := by ring
        _ = g * B ^ (p - 1) + g * h * B ^ (p - 1) := by rw [he]
        _ = g * (1 + h) * B ^ (p - 1) := by ring
    _ = _ := by dsimp [g, h, B, p]; ring

theorem extendedRieszSpatialHessian_uniform_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialHessian N alpha x y‖ ≤ extendedRieszSecondBound N alpha y := by
  apply (extendedRieszSpatialHessian_norm_bound ha haN x hy).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy)
      (by nlinarith [sq_nonneg ‖x‖] : y ^ 2 ≤ ‖x‖ ^ 2 + y ^ 2) (by linarith))
    (mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (by linarith))

theorem extendedRieszHeightSecondDerivative_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszHeightSecondDerivative N alpha x y‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * ((N : ℝ) + 3 - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  let p : ℝ := (alpha - (N : ℝ)) / 2
  let g : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  let h : ℝ := (N : ℝ) + 2 - alpha
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hg : 0 ≤ g := by
    dsimp [g]
    exact mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have he : extendedRieszHeightSecondDerivative N alpha x y =
      rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1) +
      rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        y ^ 2 * B ^ (p - 2) := by
    dsimp [B, p, extendedRieszHeightSecondDerivative]
    ring
  have hfirst : ‖rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)‖ =
      g * B ^ (p - 1) := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
      abs_of_neg (sub_neg.mpr haN), abs_of_pos (Real.rpow_pos_of_pos hB _), neg_sub, g]
  have hsecond : ‖rieszConstant N alpha * (alpha - (N : ℝ)) *
      (alpha - (N : ℝ) - 2) * y ^ 2 * B ^ (p - 2)‖ =
      g * h * y ^ 2 * B ^ (p - 2) := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
      abs_of_neg (sub_neg.mpr haN),
      abs_of_neg (by linarith : alpha - (N : ℝ) - 2 < 0),
      abs_of_nonneg (sq_nonneg y), abs_of_pos (Real.rpow_pos_of_pos hB _), neg_sub]
    dsimp [g, h]
    ring
  have hstep : B ^ (p - 2) * B = B ^ (p - 1) := by
    have hpow := power_step (p := p - 1) hB
    have hexp : p - 1 - 1 = p - 2 := by ring
    rwa [hexp] at hpow
  rw [he]
  calc
    _ ≤ _ + _ := norm_add_le _ _
    _ = g * B ^ (p - 1) + g * h * y ^ 2 * B ^ (p - 2) := by rw [hfirst, hsecond]
    _ ≤ g * B ^ (p - 1) + g * h * B * B ^ (p - 2) := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB.le _)
      exact mul_le_mul_of_nonneg_left (by dsimp [B]; nlinarith [sq_nonneg ‖x‖])
        (mul_nonneg hg hh)
    _ = _ := by
      rw [show g * h * B * B ^ (p - 2) = g * h * (B ^ (p - 2) * B) by ring, hstep]
      dsimp [g, h, B, p]
      ring

/-- The actual second height kernel is uniformly dominated on y>=a>0. -/
theorem extendedRieszHeightSecondDerivative_uniform_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {a y : ℝ} (ha0 : 0 < a)
    (hy : a ≤ y) (x : Space N) :
    ‖extendedRieszHeightSecondDerivative N alpha x y‖ ≤ extendedRieszSecondBound N alpha a := by
  have hy0 : 0 < y := ha0.trans_le hy
  have hbase : a ^ 2 ≤ ‖x‖ ^ 2 + y ^ 2 := by
    have hprod : 0 ≤ (y - a) * (y + a) :=
      mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hy0.le ha0.le)
    nlinarith [sq_nonneg ‖x‖]
  apply (extendedRieszHeightSecondDerivative_norm_bound ha haN x hy0).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha0) hbase (by linarith))
    (mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (by linarith))

end TfcTf000.P2Fractional
end
end
