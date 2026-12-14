import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightMass1
import Conjectures.Tfc.Tf000.KernelIntegrability
import Conjectures.Tfc.Tf000.LocalIntegrability
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

-- TF006 quadratic fractional case with the common Newton and mass definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section

namespace TfcTf000.P2Fractional

def sourceRieszConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((N : ℝ) / 2 - s) /
    (Real.pi ^ ((N : ℝ) / 2) * (4 : ℝ) ^ s * Real.Gamma s)

def extensionConstant (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s - 1) * Real.Gamma s / Real.Gamma (1 - s)

def poissonConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((N : ℝ) / 2 + s) /
    (Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s)

theorem four_rpow_eq_two_twice (s : ℝ) : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
  calc
    (4 : ℝ) ^ s = ((2 : ℝ) ^ (2 : ℝ)) ^ s := by norm_num
    _ = (2 : ℝ) ^ (2 * s) := (Real.rpow_mul (by norm_num) 2 s).symm

theorem sourceRieszConstant_eq_original (N : ℕ) (s : ℝ) :
    sourceRieszConstant N s = rieszConstant N (2 * s) := by
  have hnum : (N : ℝ) / 2 - s = ((N : ℝ) - 2 * s) / 2 := by ring
  have hden : 2 * s / 2 = s := by ring
  unfold sourceRieszConstant rieszConstant
  rw [four_rpow_eq_two_twice, hnum, hden]

theorem extensionConstant_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < extensionConstant s := by
  unfold extensionConstant
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
      (Real.Gamma_pos_of_pos hs))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hs1))

theorem poissonConstant_pos {N : ℕ} {s : ℝ} (hs : 0 < s) :
    0 < poissonConstant N s := by
  unfold poissonConstant
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by positivity)
  · exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hs)

theorem riesz_extension_dual_coefficient {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) :
    extensionConstant s * rieszConstant N (2 * s) * ((N : ℝ) - 2 * s) =
      poissonConstant N (1 - s) := by
  have harg : 0 < (N : ℝ) / 2 - s := by linarith
  have hg : Real.Gamma ((N : ℝ) / 2 + (1 - s)) =
      ((N : ℝ) / 2 - s) * Real.Gamma ((N : ℝ) / 2 - s) := by
    have heq : (N : ℝ) / 2 + (1 - s) = ((N : ℝ) / 2 - s) + 1 := by ring
    rw [heq, Real.Gamma_add_one harg.ne']
  have hpow : (2 : ℝ) ^ (2 * s - 1) = (2 : ℝ) ^ (2 * s) / 2 := by
    rw [Real.rpow_sub (by norm_num)]
    norm_num
  have hpi : Real.pi ^ ((N : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have htwo : (2 : ℝ) ^ (2 * s) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hgs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hg1s : Real.Gamma (1 - s) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr hs1)).ne'
  rw [← sourceRieszConstant_eq_original]
  unfold extensionConstant sourceRieszConstant poissonConstant
  rw [four_rpow_eq_two_twice, hg, hpow]
  field_simp [hpi, htwo, hgs, hg1s]

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def extendedRieszKernel (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2)

def extendedRieszHeightDerivative (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * (alpha - (N : ℝ)) * y *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)

def poissonKernel (N : ℕ) (s : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  poissonConstant N s * y ^ (2 * s) *
    (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * s) / 2)

def rieszExtension {N : ℕ} (alpha : ℝ) (rho : Profile N) (x : Space N) (y : ℝ) : ℝ :=
  ∫ z, extendedRieszKernel N alpha (x - z) y * rho z ∂lebesgue N

theorem extendedRieszKernel_trace {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (x : Space N) : extendedRieszKernel N alpha x 0 = rieszKernel N alpha x := by
  rw [congrFun (rieszKernel_eq_norm_rpow haN) x, extendedRieszKernel]
  simp only [zero_pow two_ne_zero, add_zero]
  congr 1
  calc
    (‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2) =
        (‖x‖ ^ (2 : ℝ)) ^ ((alpha - (N : ℝ)) / 2) := by rw [Real.rpow_two]
    _ = ‖x‖ ^ ((2 : ℝ) * ((alpha - (N : ℝ)) / 2)) :=
      (Real.rpow_mul (norm_nonneg x) _ _).symm
    _ = ‖x‖ ^ (alpha - (N : ℝ)) := by congr 1; ring

theorem extendedRieszKernel_pos {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    0 < extendedRieszKernel N alpha x y := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  exact mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos hb _)

theorem extendedRieszKernel_uniform_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    extendedRieszKernel N alpha x y ≤
      rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2) := by
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos ha haN).le
  apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy)
    (le_add_of_nonneg_left (sq_nonneg ‖x‖))
  linarith

theorem extendedRieszKernel_continuous_row (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun z => extendedRieszKernel N alpha (x - z) y) := by
  have hb : Continuous (fun z : Space N => ‖x - z‖ ^ 2 + y ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hp := hb.rpow_const (p := (alpha - (N : ℝ)) / 2) (fun z =>
    Or.inl (show ‖x - z‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x - z‖ ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg ‖x - z‖, sq_pos_of_pos hy]
      exact this.ne'))
  exact hp.const_mul (rieszConstant N alpha)

theorem rieszExtension_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszKernel N alpha (x - z) y * rho z)
      (lebesgue N) := by
  let B : ℝ := rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2)
  apply (hrho.norm.const_mul B).mono'
    ((extendedRieszKernel_continuous_row N alpha x hy).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  change ‖extendedRieszKernel N alpha (x - z) y * rho z‖ ≤ B * ‖rho z‖
  rw [norm_mul, Real.norm_eq_abs,
    abs_of_pos (extendedRieszKernel_pos ha haN (x - z) hy)]
  exact mul_le_mul_of_nonneg_right (extendedRieszKernel_uniform_bound ha haN (x - z) hy)
    (norm_nonneg _)

theorem rieszExtension_at_zero {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (x : Space N) :
    rieszExtension alpha rho x 0 =
      ∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [extendedRieszKernel_trace haN]

theorem extendedRieszKernel_hasDerivAt_height (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => extendedRieszKernel N alpha x t)
      (extendedRieszHeightDerivative N alpha x y) y := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hd : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t ^ 2) (2 * y) y := by
    have hbase := (hasDerivAt_const y (‖x‖ ^ 2)).add ((hasDerivAt_id y).pow 2)
    change HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t ^ 2)
      (0 + (2 : ℝ) * y ^ (1 : ℕ) * 1) y at hbase
    simpa only [pow_one, mul_one, zero_add] using hbase
  have h := (hd.rpow_const (p := (alpha - (N : ℝ)) / 2) (Or.inl hb.ne')).const_mul
    (rieszConstant N alpha)
  apply h.congr_deriv
  unfold extendedRieszHeightDerivative
  ring

theorem extendedRieszKernel_deriv_height (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    deriv (fun t => extendedRieszKernel N alpha x t) y =
      extendedRieszHeightDerivative N alpha x y :=
  (extendedRieszKernel_hasDerivAt_height N alpha x hy).deriv

theorem extendedRieszKernel_normalized_dual {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    -extensionConstant s * y ^ (1 - 2 * s) *
        extendedRieszHeightDerivative N (2 * s) x y =
      poissonKernel N (1 - s) x y := by
  have he : (2 * s - (N : ℝ)) / 2 - 1 = -((N : ℝ) + 2 * (1 - s)) / 2 := by ring
  have hpower : y ^ (1 - 2 * s) * y = y ^ (2 * (1 - s)) := by
    calc
      y ^ (1 - 2 * s) * y = y ^ (1 - 2 * s) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = y ^ ((1 - 2 * s) + 1) := (Real.rpow_add hy _ _).symm
      _ = y ^ (2 * (1 - s)) := by congr 1; ring
  unfold extendedRieszHeightDerivative poissonKernel
  rw [he]
  calc
    -extensionConstant s * y ^ (1 - 2 * s) *
        (rieszConstant N (2 * s) * (2 * s - (N : ℝ)) * y *
          (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2)) =
        (extensionConstant s * rieszConstant N (2 * s) * ((N : ℝ) - 2 * s)) *
          (y ^ (1 - 2 * s) * y) *
          (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2) := by ring
    _ = poissonConstant N (1 - s) * y ^ (2 * (1 - s)) *
        (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2) := by
      rw [riesz_extension_dual_coefficient hs hs1 hN, hpower]

end TfcTf000.P2Fractional
end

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

noncomputable section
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
end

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

theorem extendedRieszSpatialHessian_continuous (N : ℕ) (alpha : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : Space N => extendedRieszSpatialHessian N alpha x y) := by
  haveI : ContinuousAdd (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : IsTopologicalAddGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toContinuousAdd
  have hb : Continuous (fun x : Space N => ‖x‖ ^ 2 + y ^ 2) :=
    (continuous_norm.pow 2).add continuous_const
  have hp (p : ℝ) : Continuous (fun x : Space N => (‖x‖ ^ 2 + y ^ 2) ^ p) :=
    hb.rpow_const (fun x => Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
      exact this.ne'))
  have hi : Continuous (fun x : Space N => innerSL ℝ x) :=
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).continuous
  let L : Space N →L[ℝ] (Space N →L[ℝ] ℝ) := innerSL ℝ
  have hA : Continuous (fun x : Space N =>
      (rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) • L) :=
    ((hp _).const_mul _).smul continuous_const
  have hD : Continuous (fun x : Space N =>
      (rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x) :=
    ((hp _).const_mul _).smul hi
  have hR : Continuous (fun x : Space N =>
      ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x).smulRight
          (innerSL ℝ x)) :=
    isBoundedBilinearMap_smulRight.continuous.comp (hD.prodMk hi)
  change Continuous (fun x : Space N =>
      (rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) • L +
      ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x).smulRight
          (innerSL ℝ x))
  exact hA.add hR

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
    (rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)) • (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ))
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

noncomputable section
open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

local instance (N : ℕ) : ContinuousENorm (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  infer_instance

private theorem density_smul_row_integrable {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {g : Space N → F} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (x : Space N) :
    Integrable (fun z => rho z • g (x - z)) (lebesgue N) := by
  have hshift : Continuous (fun z : Space N => x - z) := continuous_const.sub continuous_id
  have hm : AEStronglyMeasurable (fun z : Space N => rho z • g (x - z)) (lebesgue N) :=
    hrho.aestronglyMeasurable.smul (hg.comp hshift).aestronglyMeasurable
  apply (hrho.norm.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  change ‖rho z • g (x - z)‖ ≤ C * ‖rho z‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem density_convolution_hasFDerivAt {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {g : Space N → F}
    {g' : Space N → (Space N →L[ℝ] F)} (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ z, HasFDerivAt g (g' z) z) {C D : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) (hD : ∀ z, ‖g' z‖ ≤ D) (x : Space N) :
    HasFDerivAt (fun x : Space N => ∫ z, rho z • g (x - z) ∂lebesgue N)
      (∫ z, rho z • g' (x - z) ∂lebesgue N) x := by
  let A : Space N → Space N → F := fun x z => rho z • g (x - z)
  let A' : Space N → Space N → (Space N →L[ℝ] F) := fun x z => rho z • g' (x - z)
  have hm : ∀ᶠ x : Space N in 𝓝 x, AEStronglyMeasurable (A x) (lebesgue N) :=
    Eventually.of_forall fun x => (density_smul_row_integrable hrho hg hC x).aestronglyMeasurable
  have hI : Integrable (A x) (lebesgue N) := density_smul_row_integrable hrho hg hC x
  have hDmeas : AEStronglyMeasurable (A' x) (lebesgue N) :=
    (density_smul_row_integrable hrho hg' hD x).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂lebesgue N, ∀ w ∈ (univ : Set (Space N)),
      ‖A' w z‖ ≤ D * ‖rho z‖ := by
    apply Eventually.of_forall
    intro z w hw
    change ‖rho z • g' (w - z)‖ ≤ D * ‖rho z‖
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hD (w - z)) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hdiff : ∀ᵐ z ∂lebesgue N, ∀ w ∈ (univ : Set (Space N)),
      HasFDerivAt (fun v : Space N => A v z) (A' w z) w := by
    apply Eventually.of_forall
    intro z w hw
    apply HasFDerivAt.of_isLittleOTVS
    have hshift : Tendsto (fun v : Space N => v - z) (𝓝 w) (𝓝 (w - z)) :=
      (continuous_id.sub continuous_const).tendsto w
    have hrem := (hd (w - z)).isLittleOTVS.comp_tendsto hshift
    have hrem' : (fun v : Space N =>
        g (v - z) - g (w - z) - g' (w - z) (v - w)) =o[ℝ; 𝓝 w]
          (fun v : Space N => v - w) := by
      refine hrem.congr (fun v => ?_) (fun v => ?_)
      · dsimp only [Function.comp_def]
        rw [show (v - z) - (w - z) = v - w by abel]
      · dsimp only [Function.comp_def]
        abel
    have hmap := (rho z • ContinuousLinearMap.id ℝ F).isBigOTVS_comp
      (f := fun v : Space N => g (v - z) - g (w - z) - g' (w - z) (v - w)) (l := 𝓝 w)
    exact (hmap.trans_isLittleOTVS hrem').congr_left fun v => by
      simp only [Function.comp_def, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_sub, A, A']
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := A) (F' := A')
    (μ := lebesgue N) (x₀ := x) (s := univ)
    (bound := fun z => D * ‖rho z‖) (by simp) hm hI hDmeas hbound (hrho.norm.const_mul D) hdiff

theorem extendedRieszSpatialGradient_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => rho z • extendedRieszSpatialGradient N alpha (x - z) y)
      (lebesgue N) :=
  density_smul_row_integrable hrho (extendedRieszSpatialGradient_continuous N alpha hy)
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy) x

theorem extendedRieszSpatialHessian_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => rho z • extendedRieszSpatialHessian N alpha (x - z) y)
      (lebesgue N) := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  exact density_smul_row_integrable (F := Space N →L[ℝ] (Space N →L[ℝ] ℝ))
    (g := fun z : Space N => extendedRieszSpatialHessian N alpha z y)
    hrho (extendedRieszSpatialHessian_continuous N alpha hy)
    (fun z => extendedRieszSpatialHessian_uniform_norm_bound ha haN z hy) x

theorem rieszExtension_hasFDerivAt_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun w : Space N => rieszExtension alpha rho w y)
      (∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N) x := by
  have hg : Continuous (fun w : Space N => extendedRieszKernel N alpha w y) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (extendedRieszKernel_hasFDerivAt_spatial N alpha w hy).continuousAt
  have hC : ∀ z : Space N, ‖extendedRieszKernel N alpha z y‖ ≤
      rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2) := by
    intro z
    rw [Real.norm_of_nonneg (extendedRieszKernel_pos ha haN z hy).le]
    exact extendedRieszKernel_uniform_bound ha haN z hy
  have h := density_convolution_hasFDerivAt hrho hg
    (extendedRieszSpatialGradient_continuous N alpha hy)
    (fun z => extendedRieszKernel_hasFDerivAt_spatial N alpha z hy) hC
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy) x
  have he : (fun w : Space N => ∫ z, rho z • extendedRieszKernel N alpha (w - z) y ∂lebesgue N) =
      fun w : Space N => rieszExtension alpha rho w y := by
    funext w
    unfold rieszExtension
    simp only [smul_eq_mul, mul_comm]
  rwa [he] at h

theorem rieszExtension_fderiv_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y) x =
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N :=
  (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).fderiv

theorem rieszExtension_fderiv_hasFDerivAt_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y))
      (∫ z, rho z • extendedRieszSpatialHessian N alpha (x - z) y ∂lebesgue N) x := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  have h := density_convolution_hasFDerivAt (F := Space N →L[ℝ] ℝ) hrho
    (extendedRieszSpatialGradient_continuous N alpha hy)
    (extendedRieszSpatialHessian_continuous N alpha hy)
    (fun z => extendedRieszSpatialGradient_hasFDerivAt N alpha z hy)
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy)
    (fun z => extendedRieszSpatialHessian_uniform_norm_bound ha haN z hy) x
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun w => rieszExtension_fderiv_spatial ha haN hrho w hy

private theorem spatialHessian_trace (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y)
    (b : OrthonormalBasis (Fin N) ℝ (Space N)) :
    (∑ i : Fin N, extendedRieszSpatialHessian N alpha x y (b i) (b i)) =
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, (extendedRieszKernel_fderiv_hasFDerivAt N alpha x hy).fderiv,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem rieszExtension_laplacian_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z)
      (lebesgue N) ∧
    Δ (fun w : Space N => rieszExtension alpha rho w y) x =
      ∫ z, Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z ∂lebesgue N := by
  classical
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  let H : Space N → (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    fun z => rho z • extendedRieszSpatialHessian N alpha (x - z) y
  have hint : Integrable H (lebesgue N) := extendedRieszSpatialHessian_row_integrable ha haN hrho x hy
  have hint1 : ∀ i : Fin N, Integrable (fun z => H z (b i)) (lebesgue N) := fun i =>
    (ContinuousLinearMap.apply ℝ (Space N →L[ℝ] ℝ) (b i)).integrable_comp hint
  have hint2 : ∀ i : Fin N, Integrable (fun z => H z (b i) (b i)) (lebesgue N) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hint1 i)
  have htrace : ∀ z : Space N, (∑ i : Fin N, H z (b i) (b i)) =
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z := by
    intro z
    simp only [H, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, spatialHessian_trace N alpha (x - z) hy b]
    ring
  have hI : Integrable (fun z => ∑ i : Fin N, H z (b i) (b i)) (lebesgue N) :=
    integrable_finsetSum Finset.univ (fun i _ => hint2 i)
  refine ⟨hI.congr (Eventually.of_forall htrace), ?_⟩
  have hsecond := rieszExtension_fderiv_hasFDerivAt_spatial ha haN hrho x hy
  have happly : ∀ i : Fin N, (∫ z, H z ∂lebesgue N) (b i) (b i) =
      ∫ z, H z (b i) (b i) ∂lebesgue N := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint (b i),
      ContinuousLinearMap.integral_apply (hint1 i) (b i)]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, hsecond.fderiv, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∑ i : Fin N, (∫ z, H z ∂lebesgue N) (b i) (b i)) = _
  simp only [happly]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint2 i)]
  exact integral_congr_ae (Eventually.of_forall htrace)

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

theorem laplaceGamma_row_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(b * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := a - 1) (b := b) (by linarith) zero_lt_one hb
  simpa only [Real.rpow_one, neg_mul] using h

theorem laplaceGamma_row_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, t ^ (a - 1) * Real.exp (-(b * t))) =
      b ^ (-a) * Real.Gamma a := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb, one_div,
    ← Real.rpow_neg_eq_inv_rpow]

theorem bracketGamma_integrable (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Space N => (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)))
      (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hn : (Module.finrank ℝ (Space N) : ℝ) < (N : ℝ) + 2 * s := by
    simp only [finrank_euclideanSpace_fin]
    linarith
  have he : -((N : ℝ) + 2 * s) / 2 = -((N : ℝ) / 2 + s) := by ring
  simpa only [he] using
    (integrable_rpow_neg_one_add_norm_sq (μ := lebesgue N) hn)

set_option maxHeartbeats 1000000 in

theorem gammaGaussian_joint_integrable (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun p : Space N × ℝ => p.2 ^ ((N : ℝ) / 2 + s - 1) *
        Real.exp (-((1 + ‖p.1‖ ^ 2) * p.2)))
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have ha : 0 < (N : ℝ) / 2 + s := by positivity
  let f : Space N × ℝ → ℝ := fun p =>
    p.2 ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-((1 + ‖p.1‖ ^ 2) * p.2))
  have hm : Measurable f := by dsimp [f]; fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · refine Eventually.of_forall fun x => ?_
    exact laplaceGamma_row_integrable (a := (N : ℝ) / 2 + s) (b := 1 + ‖x‖ ^ 2)
      ha (by positivity)
  · have hrow : ∀ x : Space N,
        (∫ t : ℝ in Ioi 0, ‖f (x, t)‖) =
          Real.Gamma ((N : ℝ) / 2 + s) *
            (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) := by
      intro x
      calc
        _ = ∫ t : ℝ in Ioi 0, t ^ ((N : ℝ) / 2 + s - 1) *
            Real.exp (-((1 + ‖x‖ ^ 2) * t)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp [f]
          exact Real.norm_of_nonneg (mul_nonneg
            (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
        _ = _ := by
          rw [laplaceGamma_row_integral ha (by positivity : 0 < 1 + ‖x‖ ^ 2)]
          ring
    apply ((bracketGamma_integrable N hs).const_mul (Real.Gamma ((N : ℝ) / 2 + s))).congr
    exact Eventually.of_forall fun x => (hrow x).symm

theorem bracketGamma_integral (N : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x : Space N, (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N) =
      Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s / Real.Gamma ((N : ℝ) / 2 + s) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have ha : 0 < (N : ℝ) / 2 + s := by positivity
  have hGa : Real.Gamma ((N : ℝ) / 2 + s) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  let f : Space N → ℝ → ℝ := fun x t =>
    t ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t))
  have hf : Integrable (Function.uncurry f)
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    gammaGaussian_joint_integrable N hs
  have hleft : (∫ x : Space N, (∫ t : ℝ in Ioi 0, f x t) ∂lebesgue N) =
      Real.Gamma ((N : ℝ) / 2 + s) *
        (∫ x : Space N, (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N) := by
    calc
      _ = ∫ x : Space N, Real.Gamma ((N : ℝ) / 2 + s) *
          (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        dsimp [f]
        rw [laplaceGamma_row_integral ha (by positivity : 0 < 1 + ‖x‖ ^ 2)]
        ring
      _ = _ := integral_const_mul _ _
  have hright : (∫ t : ℝ in Ioi 0, ∫ x : Space N, f x t ∂lebesgue N) =
      Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s := by
    calc
      _ = ∫ t : ℝ in Ioi 0,
          Real.pi ^ ((N : ℝ) / 2) * (t ^ (s - 1) * Real.exp (-t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have htpos : 0 < t := mem_Ioi.mp ht
        have hg : (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2) ∂lebesgue N) =
            (Real.pi / t) ^ ((N : ℝ) / 2) := by
          change (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2)) = _
          simpa only [finrank_euclideanSpace_fin] using
            (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space N) htpos)
        calc
          _ = (t ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-t)) *
              (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2) ∂lebesgue N) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            apply Eventually.of_forall
            intro x
            dsimp [f]
            rw [show -((1 + ‖x‖ ^ 2) * t) = -t + (-t * ‖x‖ ^ 2) by ring,
              Real.exp_add]
            ring
          _ = _ := by
            rw [hg, Real.div_rpow Real.pi_pos.le htpos.le,
              div_eq_mul_inv (Real.pi ^ ((N : ℝ) / 2)) (t ^ ((N : ℝ) / 2)),
              ← Real.rpow_neg htpos.le]
            have hp : t ^ ((N : ℝ) / 2 + s - 1) * t ^ (-((N : ℝ) / 2)) =
                t ^ (s - 1) := by
              rw [← Real.rpow_add htpos]
              congr 1
              ring
            calc
              _ = Real.pi ^ ((N : ℝ) / 2) *
                  (t ^ ((N : ℝ) / 2 + s - 1) * t ^ (-((N : ℝ) / 2))) *
                  Real.exp (-t) := by ring
              _ = _ := by rw [hp]; ring
      _ = _ := by
        rw [integral_const_mul, Real.Gamma_eq_integral hs]
        congr 1
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        ring
  have heq := hleft.symm.trans ((integral_integral_swap hf).trans hright)
  apply (eq_div_iff hGa).2
  simpa only [mul_comm] using heq

end TfcTf000.P2Fractional
end

noncomputable section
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
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def energyNearExponent (alpha : ℝ) : ℝ := 2 * alpha / (alpha + 2)

def rieszGradientEnvelope (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2)

def energyKernelPoissonCoefficient (N : ℕ) (alpha nu : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * 2 ^ ((alpha - nu) / 2) /
    poissonConstant N ((1 - nu) / 2)

theorem energyNearExponent_bounds {alpha : ℝ} (ha : 0 < alpha) (ha2 : alpha < 2) :
    0 < energyNearExponent alpha ∧ alpha / 2 < energyNearExponent alpha ∧
      energyNearExponent alpha < alpha ∧ energyNearExponent alpha < 1 := by
  have hden : 0 < alpha + 2 := by linarith
  dsimp only [energyNearExponent]
  refine ⟨div_pos (by linarith) hden, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ hden).2
    nlinarith [mul_pos ha (sub_pos.mpr ha2)]
  · apply (div_lt_iff₀ hden).2
    nlinarith [sq_pos_of_pos ha]
  · apply (div_lt_iff₀ hden).2
    linarith

private theorem gradient_power_half_step {B : ℝ} (hB : 0 < B) (p : ℝ) :
    B ^ (p - 1) * Real.sqrt B = B ^ (p - 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB]
  congr 1
  ring

theorem extendedRieszSpatialGradient_energy_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ ≤ rieszGradientEnvelope N alpha x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hx : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
    (Real.le_sqrt (norm_nonneg x) hB.le).2 (by nlinarith [sq_nonneg y])
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  rw [extendedRieszSpatialGradient_norm ha haN x hy]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) *
          Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg hc (Real.rpow_nonneg hB.le _))
    _ = rieszGradientEnvelope N alpha x y := by
      rw [mul_assoc, gradient_power_half_step hB]
      unfold rieszGradientEnvelope
      congr 2
      ring

theorem extendedRieszHeightDerivative_energy_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszHeightDerivative N alpha x y‖ ≤ rieszGradientEnvelope N alpha x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hyB : y ≤ Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
    (Real.le_sqrt hy.le hB.le).2 (by nlinarith [sq_nonneg ‖x‖])
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  rw [extendedRieszHeightDerivative_norm ha haN x hy]
  calc
    _ = rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * y := by ring
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) *
          Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hyB (mul_nonneg hc (Real.rpow_nonneg hB.le _))
    _ = rieszGradientEnvelope N alpha x y := by
      rw [mul_assoc, gradient_power_half_step hB]
      unfold rieszGradientEnvelope
      congr 2
      ring

theorem energyPower_poisson_factorization (N : ℕ) {nu : ℝ} (hnu1 : nu < 1)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    (‖x‖ ^ 2 + y ^ 2) ^ ((nu - (N : ℝ) - 1) / 2) =
      y ^ (nu - 1) / poissonConstant N ((1 - nu) / 2) *
        poissonKernel N ((1 - nu) / 2) x y := by
  have hc : poissonConstant N ((1 - nu) / 2) ≠ 0 :=
    (poissonConstant_pos (N := N) (by linarith : 0 < (1 - nu) / 2)).ne'
  have he : -((N : ℝ) + 2 * ((1 - nu) / 2)) / 2 =
      (nu - (N : ℝ) - 1) / 2 := by ring
  have hpy : y ^ (nu - 1) * y ^ (2 * ((1 - nu) / 2)) = 1 := by
    rw [← Real.rpow_add hy, show nu - 1 + 2 * ((1 - nu) / 2) = 0 by ring,
      Real.rpow_zero]
  unfold poissonKernel
  rw [he]
  calc
    _ = (y ^ (nu - 1) * y ^ (2 * ((1 - nu) / 2))) *
        (poissonConstant N ((1 - nu) / 2) / poissonConstant N ((1 - nu) / 2)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((nu - (N : ℝ) - 1) / 2) := by
      rw [hpy, div_self hc]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

theorem energyKernelPoissonCoefficient_pos {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu1 : nu < 1) :
    0 < energyKernelPoissonCoefficient N alpha nu := by
  unfold energyKernelPoissonCoefficient
  exact div_pos (mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
    (poissonConstant_pos (N := N) (by linarith : 0 < (1 - nu) / 2))

theorem rieszGradientEnvelope_poisson_bound {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu : nu ≤ alpha) (hnu1 : nu < 1)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha x y ≤ rieszConstant N alpha * ((N : ℝ) - alpha) +
      energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
        poissonKernel N ((1 - nu) / 2) x y := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hdelta : 0 ≤ (alpha - nu) / 2 := by linarith
  have hpow : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤
      1 + 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) := by
    by_cases hb : B ≤ 2
    · have he : B ^ ((alpha - (N : ℝ) - 1) / 2) =
          B ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hB]
        congr 1
        ring
      rw [he]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB.le hb hdelta)
        (Real.rpow_nonneg hB.le _)).trans (by linarith)
    · have hb1 : 1 ≤ B := by linarith
      have hsmall : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hb1
            (show (alpha - (N : ℝ) - 1) / 2 ≤ 0 by linarith)
      have hpos : 0 ≤ 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hB.le _)
      linarith
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  change rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ ((alpha - (N : ℝ) - 1) / 2) ≤ _
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (1 + 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2)) :=
      mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by
      dsimp only [B]
      rw [energyPower_poisson_factorization N hnu1 x hy]
      simp only [energyKernelPoissonCoefficient, div_eq_mul_inv]
      ring

theorem energyNear_square_weights_integrable {alpha : ℝ} (ha : 0 < alpha) (ha2 : alpha < 2) :
    IntegrableOn (fun y : ℝ => y ^ (1 - alpha) *
      (1 + y ^ (energyNearExponent alpha - 1)) ^ 2) (Ioc 0 1) ∧
    IntegrableOn (fun y : ℝ => y ^ (1 - alpha) * (y ^ (alpha - 1)) ^ 2) (Ioc 0 1) := by
  have hnu := (energyNearExponent_bounds ha ha2).2.1
  have h1 : IntegrableOn (fun y : ℝ => y ^ (1 - alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have h2 : IntegrableOn (fun y : ℝ => y ^ (energyNearExponent alpha - alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have h3 : IntegrableOn (fun y : ℝ => y ^ (2 * energyNearExponent alpha - alpha - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  constructor
  · apply (h1.add ((h2.const_mul 2).add h3)).congr_fun _ measurableSet_Ioc
    intro y hy
    change y ^ (1 - alpha) + (2 * y ^ (energyNearExponent alpha - alpha) +
      y ^ (2 * energyNearExponent alpha - alpha - 1)) =
        y ^ (1 - alpha) * (1 + y ^ (energyNearExponent alpha - 1)) ^ 2
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    have hp1 : y ^ (1 - alpha) * y ^ (energyNearExponent alpha - 1) =
        y ^ (energyNearExponent alpha - alpha) := by
      rw [← Real.rpow_add hypos]
      congr 1
      ring
    have hp2 : y ^ (1 - alpha) * (y ^ (energyNearExponent alpha - 1)) ^ 2 =
        y ^ (2 * energyNearExponent alpha - alpha - 1) := by
      rw [pow_two, ← mul_assoc, ← Real.rpow_add hypos, ← Real.rpow_add hypos]
      congr 1
      ring
    calc
      _ = y ^ (1 - alpha) + (2 * (y ^ (1 - alpha) *
          y ^ (energyNearExponent alpha - 1)) + y ^ (1 - alpha) *
          (y ^ (energyNearExponent alpha - 1)) ^ 2) := by rw [hp1, hp2]
      _ = _ := by ring
  · have h : IntegrableOn (fun y : ℝ => y ^ (alpha - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
    apply h.congr_fun _ measurableSet_Ioc
    intro y hy
    change y ^ (alpha - 1) = y ^ (1 - alpha) * (y ^ (alpha - 1)) ^ 2
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    rw [pow_two, ← mul_assoc, ← Real.rpow_add hypos, ← Real.rpow_add hypos]
    congr 1
    ring

theorem energyFar_height_weight_integrable {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) :
    IntegrableOn (fun y : ℝ => y ^ (alpha - (N : ℝ) - 1)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one

end TfcTf000.P2Fractional
end

noncomputable section

namespace TfcTf000.P2Fractional

def OriginalSlice (params : Parameters) : Prop :=
  1 ≤ params.N ∧ 0 < params.alpha ∧ params.alpha < 2 ∧
  params.alpha < (params.N : ℝ) ∧ params.p = 2 ∧
  4 * (params.N : ℝ) / ((params.N : ℝ) + params.alpha) < params.q ∧ params.q < 4

def fractionalOrder (alpha : ℝ) : ℝ := alpha / 2

def plasmaExponent (q : ℝ) : ℝ := 2 / (q - 2)

theorem OriginalSlice.isAdmissible {params : Parameters} (h : OriginalSlice params) :
    params.IsAdmissible := by
  rcases h with ⟨hN, ha, ha2, haN, hp, hq, hq4⟩
  have hNr : 0 < (params.N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [hp]
    apply (div_lt_iff₀ hNr).2
    linarith
  · rw [hp]
    convert hq using 1 <;> ring

theorem OriginalSlice.p_eq_two {params : Parameters} (h : OriginalSlice params) :
    params.p = 2 := h.2.2.2.2.1

theorem OriginalSlice.q_lt_four {params : Parameters} (h : OriginalSlice params) :
    params.q < 4 := h.2.2.2.2.2.2

theorem OriginalSlice.order_pos_lt_one {params : Parameters} (h : OriginalSlice params) :
    0 < fractionalOrder params.alpha ∧ fractionalOrder params.alpha < 1 := by
  rcases h with ⟨hN, ha, ha2, haN, hp, hq, hq4⟩
  dsimp [fractionalOrder]
  constructor <;> linarith

theorem OriginalSlice.dimension_gt_twice_order {params : Parameters}
    (h : OriginalSlice params) :
    2 * fractionalOrder params.alpha < (params.N : ℝ) := by
  dsimp [fractionalOrder]
  linarith [h.2.2.2.1]

theorem OriginalSlice.exponent_gt_one {params : Parameters} (h : OriginalSlice params) :
    1 < plasmaExponent params.q := by
  have hd : 0 < params.q - 2 := sub_pos.mpr h.isAdmissible.q_gt_two
  dsimp [plasmaExponent]
  apply (lt_div_iff₀ hd).2
  linarith [h.q_lt_four]

theorem OriginalSlice.exponent_subcritical {params : Parameters} (h : OriginalSlice params) :
    plasmaExponent params.q <
      ((params.N : ℝ) + 2 * fractionalOrder params.alpha) /
        ((params.N : ℝ) - 2 * fractionalOrder params.alpha) := by
  have hp := h.isAdmissible
  have hd : 0 < params.q - 2 := sub_pos.mpr hp.q_gt_two
  have hdiff : 0 < (params.N : ℝ) - params.alpha := sub_pos.mpr hp.alpha_lt_N
  have hlo : 4 * (params.N : ℝ) < params.q * ((params.N : ℝ) + params.alpha) :=
    (div_lt_iff₀ hp.N_add_alpha_pos).1 h.2.2.2.2.2.1
  dsimp [plasmaExponent, fractionalOrder]
  have htwice : 2 * (params.alpha / 2) = params.alpha := by ring
  rw [htwice]
  apply (div_lt_div_iff₀ hd hdiff).2
  nlinarith

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TfcTf000.P2Fractional

open OriginalPositiveInverse RadialBoundary

theorem ground_potential_lt_one_outside {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : w.supportRadius < ‖x‖) :
    potential params u x < 1 := by
  have hs := ground_support_p_eq_two w hu hp2
  have hR : 0 < w.supportRadius := hs.1
  have hxpos : 0 < ‖x‖ := lt_trans hR hx
  let theta : Space params.N := ‖x‖⁻¹ • x
  have htheta : ‖theta‖ = 1 := by
    simp only [theta, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos]
    exact inv_mul_cancel₀ hxpos.ne'
  have hxray : ‖x‖ • theta = x := by
    dsimp [theta]
    rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  have hboundary : potential params u (w.supportRadius • theta) = 1 := by
    apply hs.2.2.2.2.2
    rw [norm_smul, htheta, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hlt := (TfcTf000.P2Mass.ground_potential_strictAntiOn_general hu w htheta)
    (show w.supportRadius ∈ Ici 0 from hR.le)
    (show ‖x‖ ∈ Ici 0 from norm_nonneg x) hx
  change potential params u (‖x‖ • theta) <
    potential params u (w.supportRadius • theta) at hlt
  rwa [hxray, hboundary] at hlt

theorem ground_potential_le_one_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : w.supportRadius ≤ ‖x‖) :
    potential params u x ≤ 1 := by
  by_cases hlt : w.supportRadius < ‖x‖
  · exact (ground_potential_lt_one_outside w hu hp2 hlt).le
  · have heq : ‖x‖ = w.supportRadius := le_antisymm (le_of_not_gt hlt) hx
    exact (ground_support_p_eq_two w hu hp2).2.2.2.2.2 x heq |>.le

theorem ground_potential_gt_one_iff {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    1 < potential params u x ↔ ‖x‖ < w.supportRadius := by
  constructor
  · intro hx
    apply lt_of_not_ge
    intro hn
    exact not_le_of_gt hx (ground_potential_le_one_exterior w hu hp2 hn)
  · exact ground_potential_gt_one_p_eq_two w hu hp2

theorem ground_canonical_eq_global_inverse {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    quadraticGroundRepresentative (params := params) w =
      fun x => quadraticInverse params.q (potential params u x) := by
  funext x
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · exact Set.indicator_of_mem hx _
  · have hn : w.supportRadius ≤ ‖x‖ := by
      have : ¬ ‖x‖ < w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt this
    have hpot := ground_potential_le_one_exterior w hu hp2 hn
    have hzero : max (potential params u x - 1) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hpot)
    have hexp : (params.q - 2)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hu.isAdmissible.q_gt_two).ne'
    simp only [quadraticGroundRepresentative, Set.indicator_of_notMem hx,
      Pi.zero_apply, quadraticInverse, hzero, Real.zero_rpow hexp]

theorem ground_ae_global_inverse {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    u =ᵐ[lebesgue params.N] fun x => quadraticInverse params.q (potential params u x) := by
  rw [← ground_canonical_eq_global_inverse w hu hp2]
  exact (ground_canonical_p_eq_two w hu hp2).1

theorem ground_canonical_nonnegative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    0 ≤ quadraticGroundRepresentative (params := params) w x := by
  rw [ground_canonical_eq_global_inverse w hu hp2]
  exact Real.rpow_nonneg (le_max_right _ _) _

theorem ground_canonical_square_eq_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    (quadraticGroundRepresentative (params := params) w x) ^ 2 =
      max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
  rw [ground_canonical_eq_global_inverse w hu hp2]
  unfold quadraticInverse
  calc
    (max (potential params u x - 1) 0 ^ (params.q - 2)⁻¹) ^ 2 =
        (max (potential params u x - 1) 0 ^ (params.q - 2)⁻¹) ^ (2 : ℝ) :=
      (Real.rpow_two _).symm
    _ = max (potential params u x - 1) 0 ^ ((params.q - 2)⁻¹ * (2 : ℝ)) :=
      (Real.rpow_mul (le_max_right _ _) _ _).symm
    _ = max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
      congr 1
      unfold plasmaExponent
      rw [div_eq_mul_inv]
      ring

theorem ground_density_ae_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    absPow params.p u =ᵐ[lebesgue params.N]
      fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
  filter_upwards [(ground_canonical_p_eq_two w hu hp2).1] with x hx
  change |u x| ^ params.p = _
  rw [hp2, Real.rpow_two, sq_abs, hx]
  exact ground_canonical_square_eq_positivePart w hu hp2 x

theorem ground_positivePart_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Integrable (fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q)
      (lebesgue params.N) :=
  (hu.isSolution.density_integrable hu.isAdmissible).congr
    (ground_density_ae_positivePart w hu hp2)

theorem ground_positivePart_memLp_top {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    MemLp (fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q)
      ∞ (lebesgue params.N) :=
  (memLp_congr_ae (ground_density_ae_positivePart w hu hp2)).1
    (hu.isSolution.density_memLp_top hu.isAdmissible)

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TfcTf000.P2Fractional

open OriginalPositiveInverse RadialBoundary

def plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  fun x => (quadraticGroundRepresentative (params := params) w x) ^ 2

theorem plasmaDensity_continuous {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Continuous (plasmaDensity (params := params) w) :=
  (ground_canonical_p_eq_two w hu hp2).2.1.pow 2

theorem plasmaDensity_nonnegative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (x : Space params.N) :
    0 ≤ plasmaDensity (params := params) w x := sq_nonneg _

theorem plasmaDensity_zero_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) {x : Space params.N} (hx : w.supportRadius ≤ ‖x‖) :
    plasmaDensity (params := params) w x = 0 := by
  have hn : x ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
    simpa only [Metric.mem_ball, dist_zero_right] using not_lt.mpr hx
  simp only [plasmaDensity, quadraticGroundRepresentative, indicator_of_notMem hn,
    Pi.zero_apply, zero_pow two_ne_zero]

theorem plasmaDensity_hasCompactSupport {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : HasCompactSupport (plasmaDensity (params := params) w) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space params.N) w.supportRadius)
  intro x hx
  have hn : w.supportRadius < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact plasmaDensity_zero_exterior w hn.le

theorem plasmaDensity_eq_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    plasmaDensity (params := params) w x =
      max (potential params u x - 1) 0 ^ plasmaExponent params.q :=
  ground_canonical_square_eq_positivePart w hu hp2 x

theorem original_density_ae_plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    absPow params.p u =ᵐ[lebesgue params.N] plasmaDensity (params := params) w := by
  filter_upwards [(ground_canonical_p_eq_two w hu hp2).1] with x hx
  change |u x| ^ params.p = (quadraticGroundRepresentative (params := params) w x) ^ 2
  rw [hp2, Real.rpow_two, sq_abs, hx]

theorem plasmaDensity_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Integrable (plasmaDensity (params := params) w) (lebesgue params.N) :=
  (hu.isSolution.density_integrable hu.isAdmissible).congr
    (original_density_ae_plasmaDensity w hu hp2)

theorem plasmaDensity_pointwise_bound {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖plasmaDensity (params := params) w x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (plasmaDensity_hasCompactSupport (params := params) w).exists_bound_of_continuous
    (plasmaDensity_continuous w hu hp2)
  exact ⟨K, le_trans (norm_nonneg _) (hK 0), hK⟩

theorem plasmaDensity_memLp_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    MemLp (plasmaDensity (params := params) w) 2 (lebesgue params.N) := by
  have hc := plasmaDensity_continuous w hu hp2
  have hi := plasmaDensity_integrable w hu hp2
  obtain ⟨K, hK, hb⟩ := plasmaDensity_pointwise_bound w hu hp2
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  apply (hi.norm.const_mul K).mono' (hc.pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖plasmaDensity (params := params) w x ^ 2‖ ≤
    K * ‖plasmaDensity (params := params) w x‖
  rw [norm_pow]
  have hn := norm_nonneg (plasmaDensity (params := params) w x)
  nlinarith [hb x]

theorem plasmaDensity_integral_pos {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < ∫ x, plasmaDensity (params := params) w x ∂lebesgue params.N := by
  rw [← integral_congr_ae (original_density_ae_plasmaDensity w hu hp2)]
  exact hu.isSolution.density_integral_pos hu.isAdmissible

theorem plasmaDensity_pos_at_origin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < plasmaDensity (params := params) w 0 := by
  have hpos : 0 < quadraticGroundRepresentative (params := params) w 0 :=
    ((ground_canonical_p_eq_two w hu hp2).2.2.1 0).mpr
      (by simpa only [norm_zero] using (ground_support_p_eq_two w hu hp2).1)
  exact sq_pos_of_pos hpos

theorem ground_potential_same_norm {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y :=
  TfcTf000.P2Mass.original_potential_same_norm hu.isSolution hu.isAdmissible w hxy

theorem ground_potential_row_plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    Integrable (fun z => rieszKernel params.N params.alpha (x - z) *
      plasmaDensity (params := params) w z) (lebesgue params.N) := by
  apply (hu.isSolution.potential_row_integrable hu.isAdmissible x).congr
  filter_upwards [original_density_ae_plasmaDensity w hu hp2] with z hz
  rw [hz]

theorem ground_potential_eq_plasmaDensity_convolution {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) (x : Space params.N) :
    potential params u x =
      ∫ z, rieszKernel params.N params.alpha (x - z) *
        plasmaDensity (params := params) w z ∂lebesgue params.N := by
  apply integral_congr_ae
  filter_upwards [original_density_ae_plasmaDensity w hu hp2] with z hz
  rw [hz]

theorem ground_potential_bound_by_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (x : Space params.N) :
    ‖potential params u x‖ ≤ potential params u 0 := by
  rw [Real.norm_eq_abs, abs_of_pos (hu.isSolution.potential_pos hu.isAdmissible x)]
  by_cases hx : x = 0
  · rw [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let theta : Space params.N := ‖x‖⁻¹ • x
    have htheta : ‖theta‖ = 1 := by
      simp only [theta, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos]
      exact inv_mul_cancel₀ hxpos.ne'
    have hxray : ‖x‖ • theta = x := by
      dsimp [theta]
      rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    have hlt := (TfcTf000.P2Mass.ground_potential_strictAntiOn_general hu w htheta)
      (show (0 : ℝ) ∈ Ici 0 from (show (0 : ℝ) ≤ 0 from le_rfl))
      (show ‖x‖ ∈ Ici 0 from norm_nonneg x) hxpos
    simpa only [zero_smul, hxray] using hlt.le

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def poissonExtension {N : ℕ} (s : ℝ) (f : Profile N) (x : Space N) (y : ℝ) : ℝ :=
  ∫ z, poissonKernel N s z y * f (x - z) ∂lebesgue N

theorem poissonExtension_eq_source_row (N : ℕ) (s : ℝ) (f : Profile N)
    (x : Space N) (y : ℝ) :
    poissonExtension s f x y =
      ∫ z, poissonKernel N s (x - z) y * f z ∂lebesgue N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  unfold poissonExtension
  have h := integral_sub_left_eq_self
    (fun z : Space N => poissonKernel N s z y * f (x - z)) (lebesgue N) x
  simpa only [sub_sub_cancel] using h.symm

theorem poissonExtension_scaled (N : ℕ) (s : ℝ) (f : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    poissonExtension s f x y =
      ∫ z, poissonKernel N s z 1 * f (x - y • z) ∂lebesgue N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let G : Space N → ℝ := fun z => poissonKernel N s z 1 * f (x - y • z)
  have he : (fun z : Space N => poissonKernel N s z y * f (x - z)) =
      fun z => y ^ (-(N : ℝ)) * G (y⁻¹ • z) := by
    funext z
    dsimp [G]
    rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul, poissonKernel_inv_smul N s z hy]
    ring
  unfold poissonExtension
  rw [he, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg (lebesgue N) G hy.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [Real.rpow_neg hy.le, Real.rpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero N hy.ne'), one_mul]

theorem poissonExtension_row_integrable (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N s z y * f (x - z)) (lebesgue N) := by
  have hk := poissonKernel_integrable N hs hy
  have hm : AEStronglyMeasurable
      (fun z : Space N => poissonKernel N s z y * f (x - z)) (lebesgue N) :=
    (poissonKernel_continuous N s hy).aestronglyMeasurable.mul
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hk.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq
    (mul_comm _ _)

theorem poissonExtension_bound (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) {y : ℝ} (hy : 0 < y) : ‖poissonExtension s f x y‖ ≤ C := by
  have hi := poissonExtension_row_integrable N hs hf hC x hy
  have hk := poissonKernel_integrable N hs hy
  calc
    _ ≤ ∫ z, ‖poissonKernel N s z y * f (x - z)‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * poissonKernel N s z y ∂lebesgue N := by
      apply integral_mono_ae hi.norm (hk.const_mul C)
      apply Eventually.of_forall
      intro z
      change ‖poissonKernel N s z y * f (x - z)‖ ≤ C * poissonKernel N s z y
      rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
      exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq
        (mul_comm _ _)
    _ = C := by rw [integral_const_mul, poissonKernel_integral N hs hy, mul_one]

theorem poissonExtension_tendsto_trace (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) :
    Tendsto (fun y : ℝ => poissonExtension s f x y) (𝓝[>] 0) (𝓝 (f x)) := by
  have hmeas : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun z : Space N => poissonKernel N s z 1 * f (x - y • z))
        (lebesgue N) := by
    apply Eventually.of_forall
    intro y
    have hshift : Continuous (fun z : Space N => x - y • z) := by fun_prop
    have hfshift : Continuous (fun z : Space N => f (x - y • z)) := hf.comp hshift
    have hk : Continuous (fun z : Space N => poissonKernel N s z 1) :=
      poissonKernel_continuous N s zero_lt_one
    have hprod : Continuous (fun z : Space N => poissonKernel N s z 1 * f (x - y • z)) :=
      hk.mul hfshift
    exact hprod.aestronglyMeasurable
  have hbound : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖poissonKernel N s z 1 * f (x - y • z)‖ ≤ C * poissonKernel N s z 1 := by
    apply Eventually.of_forall
    intro y
    apply Eventually.of_forall
    intro z
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z zero_lt_one).le]
    exact (mul_le_mul_of_nonneg_left (hC (x - y • z))
      (poissonKernel_pos N hs z zero_lt_one).le).trans_eq (mul_comm _ _)
  have hpoint : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z))
        (𝓝 0) (𝓝 (poissonKernel N s z 1 * f x)) := by
    apply Eventually.of_forall
    intro z
    have hshift : Continuous (fun y : ℝ => x - y • z) := by fun_prop
    have hfshift : Continuous (fun y : ℝ => f (x - y • z)) := hf.comp hshift
    have hc : Continuous (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z)) :=
      hfshift.const_mul (poissonKernel N s z 1)
    have ht : Tendsto (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z))
        (𝓝 0) (𝓝 (poissonKernel N s z 1 * f (x - (0 : ℝ) • z))) :=
      hc.continuousAt.tendsto
    simpa only [zero_smul, sub_zero] using ht
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun z : Space N => C * poissonKernel N s z 1) hmeas hbound
    ((poissonKernel_integrable_one N hs).const_mul C) hpoint
  rw [integral_mul_const, poissonKernel_integral_one N hs, one_mul] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (poissonExtension_scaled N s f x (mem_Ioi.mp hy)).symm

theorem ground_poissonExtension_tendsto_density {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) {s : ℝ} (hs : 0 < s) (x : Space params.N) :
    Tendsto (fun y : ℝ => poissonExtension s (plasmaDensity (params := params) w) x y)
      (𝓝[>] 0) (𝓝 (plasmaDensity (params := params) w x)) := by
  obtain ⟨C, hCpos, hC⟩ := plasmaDensity_pointwise_bound w hu hp2
  exact poissonExtension_tendsto_trace params.N hs (plasmaDensity_continuous w hu hp2) hC x

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem dualPoisson_source_row_integrable {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N (1 - s) (x - z) y * rho z) (lebesgue N) := by
  have hI := (rieszExtension_hasDerivAt_height (by linarith : 0 < 2 * s) hN hrho x hy).1
  apply (hI.const_mul (-extensionConstant s * y ^ (1 - 2 * s))).congr
  apply Eventually.of_forall
  intro z
  change (-extensionConstant s * y ^ (1 - 2 * s)) *
    (extendedRieszHeightDerivative N (2 * s) (x - z) y * rho z) =
      poissonKernel N (1 - s) (x - z) y * rho z
  rw [← mul_assoc, extendedRieszKernel_normalized_dual hs hs1 hN (x - z) hy]

theorem rieszExtension_normalized_flux_eq_poisson {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    -extensionConstant s * y ^ (1 - 2 * s) *
        deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y =
      poissonExtension (1 - s) rho x y := by
  rw [rieszExtension_deriv_height (by linarith : 0 < 2 * s) hN hrho x hy,
    poissonExtension_eq_source_row N (1 - s) rho x y]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (-extensionConstant s * y ^ (1 - 2 * s)) *
    (extendedRieszHeightDerivative N (2 * s) (x - z) y * rho z) =
      poissonKernel N (1 - s) (x - z) y * rho z
  rw [← mul_assoc, extendedRieszKernel_normalized_dual hs hs1 hN (x - z) hy]

theorem rieszExtension_tendsto_normalized_flux {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hcont : Continuous rho)
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) :
    Tendsto (fun y : ℝ => -extensionConstant s * y ^ (1 - 2 * s) *
      deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y)
      (𝓝[>] 0) (𝓝 (rho x)) := by
  have h := poissonExtension_tendsto_trace N (sub_pos.mpr hs1) hcont hC x
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho x (mem_Ioi.mp hy)).symm

theorem rieszExtension_deriv_height_bound {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hcont : Continuous rho)
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y‖ ≤
      (C / extensionConstant s) * y ^ (2 * s - 1) := by
  have hd : 0 < extensionConstant s := extensionConstant_pos hs hs1
  have hp : 0 < y ^ (1 - 2 * s) := Real.rpow_pos_of_pos hy _
  have h := poissonExtension_bound N (sub_pos.mpr hs1) hcont hC x hy
  rw [← rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho x hy] at h
  simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hd, abs_of_pos hp] at h
  have hquot : ‖deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y‖ ≤
      C / (extensionConstant s * y ^ (1 - 2 * s)) := by
    apply (le_div_iff₀ (mul_pos hd hp)).2
    simpa only [Real.norm_eq_abs, mul_comm] using h
  have hinv : (y ^ (1 - 2 * s))⁻¹ = y ^ (2 * s - 1) := by
    rw [← Real.rpow_neg hy.le]
    congr 1
    ring
  calc
    _ ≤ C / (extensionConstant s * y ^ (1 - 2 * s)) := hquot
    _ = _ := by
      rw [div_mul_eq_div_div,
        div_eq_mul_inv (C / extensionConstant s) (y ^ (1 - 2 * s)), hinv]

theorem ground_rieszExtension_tendsto_normalized_flux {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (x : Space params.N) :
    Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) * y ^ (1 - params.alpha) *
      deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y)
      (𝓝[>] 0) (𝓝 (plasmaDensity (params := params) w x)) := by
  obtain ⟨C, hCpos, hC⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  have h := rieszExtension_tendsto_normalized_flux hs.1 hs.2 hp.dimension_gt_twice_order
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_continuous w hu hp.p_eq_two) hC x
  simpa only [hAlpha] using h

theorem ground_rieszExtension_height_gradient_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      ‖deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ≤
        C * y ^ (params.alpha - 1) := by
  obtain ⟨K, hK, hb⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hd := extensionConstant_pos hs.1 hs.2
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  refine ⟨K / extensionConstant (fractionalOrder params.alpha), div_nonneg hK hd.le, ?_⟩
  intro x y hy
  have h := rieszExtension_deriv_height_bound hs.1 hs.2 hp.dimension_gt_twice_order
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_continuous w hu hp.p_eq_two) hb x hy
  simpa only [hAlpha] using h

end TfcTf000.P2Fractional
end
