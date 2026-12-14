import Conjectures.Tfc.Tf006.P2FractionalExtensionKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine height differentiation of the Riesz convolution

F044 / TF006, the CS/Cabre--Sire fundamental extension. On an actual
positive-height neighborhood, the literal derivative kernel has a finite
uniform bound. An L1 density pays the differentiation theorem's every
measurability, integrability, pointwise derivative and domination input.
No differentiability or boundary flux of the integral is postulated.
-/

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
