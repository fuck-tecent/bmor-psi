import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Conjectures.Tfc.Tf008.Pack06

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual derivative-row domination for the fundamental extension

F044 / TF006. These global-in-space bounds at positive height, and the
second-height bound on an actual positive-height neighborhood, pay the
genuine L1 convolution differentiation inputs. They are not the sharper
near-boundary estimates needed for the weighted gradient energy.
-/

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
  let iS : Space N →L[ℝ] (Space N →L[ℝ] ℝ) := innerSL ℝ
  let A : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
    (rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)) • iS
  let R : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
    ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
      B ^ (p - 2)) • iS x).smulRight (iS x)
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
end S01

section S02
/-!
# Probability densities and the actual square-root competitor

Step 4 of the existing U-P2-MASS proof.  The density domain below is the
literal nonnegative L1/L^(q/2) probability domain.  Every such density gives
an actual original real L2/Lq profile of the derived ground mass.  Finiteness
of the original Riesz interaction is then supplied by UniversalIntegrability.
-/

open MeasureTheory
open scoped ENNReal

namespace TfcTf000.P2Mass

def DensityDomain (params : Parameters) (sigma : Profile params.N) : Prop :=
  NonnegativeAE sigma ∧ Integrable sigma (lebesgue params.N) ∧
    (∫ x, sigma x ∂lebesgue params.N) = 1 ∧
    MemLp sigma (ENNReal.ofReal (entropyExponent params)) (lebesgue params.N)

def normalizedDensity {N : ℕ} (u : Profile N) : Profile N :=
  fun x => (massL2 u)⁻¹ * |u x| ^ 2

def liftDensity {N : ℕ} (A : ℝ) (sigma : Profile N) : Profile N :=
  fun x => Real.sqrt (A * sigma x)

theorem normalizedDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    DensityDomain params (normalizedDensity u) := by
  have hA := hu.massL2_pos hnz
  refine ⟨Filter.Eventually.of_forall (fun x =>
    mul_nonneg (inv_nonneg.mpr hA.le) (sq_nonneg |u x|)),
    hu.massL2_integrable.const_mul _, ?_, ?_⟩
  · change (∫ x, (massL2 u)⁻¹ * |u x| ^ 2 ∂lebesgue params.N) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hA.ne'
  · have hexp : ENNReal.ofReal (entropyExponent params) = ENNReal.ofReal params.q / 2 := by
      unfold entropyExponent
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hpower : MemLp (fun x => |u x| ^ 2)
        (ENNReal.ofReal (entropyExponent params)) (lebesgue params.N) := by
      rw [hexp]
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two] using
        hu.2.norm_rpow_div (2 : ℝ≥0∞)
    exact hpower.const_mul _

theorem ground_normalizedDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) : DensityDomain params (normalizedDensity u) :=
  normalizedDensity_domain hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1

theorem density_entropy_integrable {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma) :
    Integrable (fun x => sigma x ^ entropyExponent params) (lebesgue params.N) := by
  have hm : 0 < entropyExponent params := by
    unfold entropyExponent
    exact div_pos hparams.q_pos two_pos
  have hint := hsigma.2.2.2.integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hm) ENNReal.ofReal_ne_top
  apply hint.congr
  filter_upwards [hsigma.1] with x hx
  simp only [ENNReal.toReal_ofReal hm.le, Real.norm_eq_abs, abs_of_nonneg hx]

theorem liftDensity_nonnegative {N : ℕ} (A : ℝ) (sigma : Profile N) (x : Space N) :
    0 ≤ liftDensity A sigma x := Real.sqrt_nonneg _

theorem liftDensity_square {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    (fun x => liftDensity A sigma x ^ 2) =ᵐ[lebesgue params.N] fun x => A * sigma x := by
  filter_upwards [hsigma.1] with x hx
  exact Real.sq_sqrt (mul_nonneg hA hx)

theorem liftDensity_q_power {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    absPow params.q (liftDensity A sigma) =ᵐ[lebesgue params.N]
      fun x => A ^ entropyExponent params * sigma x ^ entropyExponent params := by
  filter_upwards [hsigma.1] with x hx
  unfold absPow liftDensity entropyExponent
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.rpow_div_two_eq_sqrt params.q (mul_nonneg hA hx), Real.mul_rpow hA hx]

/-- The full L2/Lq legality of the square-root competitor is proved. -/
theorem liftDensity_admissible {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma)
    {A : ℝ} (hA : 0 ≤ A) : AdmissibleFunction params (liftDensity A sigma) := by
  have hmeas : AEStronglyMeasurable (liftDensity A sigma) (lebesgue params.N) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hsigma.2.1.1.const_mul A)
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr ?_, ?_⟩
  · exact (hsigma.2.1.const_mul A).congr (liftDensity_square hsigma hA).symm
  · apply (integrable_norm_rpow_iff hmeas
      (ENNReal.ofReal_ne_zero_iff.mpr hparams.q_pos) ENNReal.ofReal_ne_top).mp
    have hint := (density_entropy_integrable hparams hsigma).const_mul
      (A ^ entropyExponent params)
    apply hint.congr
    have heq := liftDensity_q_power hsigma hA
    filter_upwards [heq] with x hx
    simpa only [ENNReal.toReal_ofReal hparams.q_pos.le, Real.norm_eq_abs, absPow] using hx.symm

theorem liftDensity_massL2 {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    massL2 (liftDensity A sigma) = A := by
  unfold massL2
  have heq := liftDensity_square hsigma hA
  have habs : (fun x => |liftDensity A sigma x| ^ 2) =ᵐ[lebesgue params.N]
      fun x => A * sigma x := by
    filter_upwards [heq] with x hx
    simpa only [sq_abs] using hx
  rw [integral_congr_ae habs, integral_const_mul, hsigma.2.2.1, mul_one]

theorem liftDensity_localLq {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    localLq params.q (liftDensity A sigma) = A ^ entropyExponent params *
      ∫ x, sigma x ^ entropyExponent params ∂lebesgue params.N := by
  unfold localLq
  rw [integral_congr_ae (liftDensity_q_power hsigma hA), integral_const_mul]

theorem liftDensity_nonzero {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma)
    {A : ℝ} (hA : 0 < A) : NonzeroAE (liftDensity A sigma) := by
  intro hzero
  have hz := (liftDensity_admissible hparams hsigma hA.le).massL2_eq_zero_iff.mpr hzero
  rw [liftDensity_massL2 hsigma hA.le] at hz
  exact hA.ne' hz

theorem normalizedDensity_liftDensity {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    normalizedDensity (liftDensity A sigma) =ᵐ[lebesgue params.N] sigma := by
  have hsq := liftDensity_square hsigma hA.le
  filter_upwards [hsq] with x hx
  unfold normalizedDensity
  rw [liftDensity_massL2 hsigma hA.le, sq_abs, hx]
  field_simp [hA.ne']

theorem liftDensity_normalizedDensity {N : ℕ} {u : Profile N}
    (hu : NonnegativeAE u) (hA : 0 < massL2 u) :
    liftDensity (massL2 u) (normalizedDensity u) =ᵐ[lebesgue N] u := by
  filter_upwards [hu] with x hx
  unfold liftDensity normalizedDensity
  have hcancel : massL2 u * ((massL2 u)⁻¹ * |u x| ^ 2) = |u x| ^ 2 := by
    field_simp [hA.ne']
  rw [hcancel, Real.sqrt_sq_eq_abs, abs_abs, abs_of_nonneg hx]

end TfcTf000.P2Mass
end S02
