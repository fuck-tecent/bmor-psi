import Conjectures.Tfc.Tf000.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The original Gamma-Riesz kernel on the original Euclidean measure

Claim TfcTf000-F008: local integrability used by the existing shell proof, S0--S2.
The literal original coefficient and origin-zero representative are retained.
The optional convolution result concerns only an a.e.-bounded compactly
supported density. It supplies no universal L2/Lq HLS finiteness theorem,
double-interaction identity, ground-state jump law, or endpoint limit.
-/

noncomputable section

open MeasureTheory Set

namespace TfcTf000

/-- Positivity of the literal source coefficient for every 0 < alpha < N. -/
theorem rieszConstant_pos {N : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) : 0 < rieszConstant N alpha := by
  unfold rieszConstant
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by linarith)
  · exact mul_pos
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
      (Real.Gamma_pos_of_pos (by linarith))

/-- The original kernel is nonnegative at every point, including its chosen origin. -/
theorem rieszKernel_nonneg {N : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) (x : Space N) : 0 ≤ rieszKernel N alpha x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [rieszKernel_eq_of_ne_zero N alpha hx]
    exact mul_nonneg (rieszConstant_pos halpha halphaN).le
      (Real.rpow_nonneg (norm_nonneg x) _)

/-- Away from the origin, both the literal coefficient and norm power are positive. -/
theorem rieszKernel_pos_of_ne_zero {N : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    0 < rieszKernel N alpha x := by
  rw [rieszKernel_eq_of_ne_zero N alpha hx]
  exact mul_pos (rieszConstant_pos halpha halphaN)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)

/-- Changing the finite origin value preserves measurability of the representative. -/
theorem rieszKernelWithOrigin_measurable (N : ℕ) (alpha originValue : ℝ) :
    Measurable (rieszKernelWithOrigin N alpha originValue) := by
  unfold rieszKernelWithOrigin
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_id measurable_const
  · exact measurable_const
  · exact measurable_const.mul ((measurable_norm : Measurable fun x : Space N => ‖x‖).pow (measurable_const (a := alpha - (N : ℝ))))

theorem rieszKernel_measurable (N : ℕ) (alpha : ℝ) : Measurable (rieszKernel N alpha) :=
  rieszKernelWithOrigin_measurable N alpha 0

/-- For alpha < N, the norm power's totalized value agrees with the zero-origin kernel. -/
theorem rieszKernel_eq_norm_rpow {N : ℕ} {alpha : ℝ} (halphaN : alpha < (N : ℝ)) :
    rieszKernel N alpha = fun x => rieszConstant N alpha * ‖x‖ ^ (alpha - (N : ℝ)) := by
  funext x
  by_cases hx : x = 0
  · have hexp : alpha - (N : ℝ) ≠ 0 := by linarith
    simp [hx, Real.zero_rpow hexp]
  · exact rieszKernel_eq_of_ne_zero N alpha hx

/-- Exact norm envelope with the unmodified Gamma coefficient. -/
theorem norm_rieszKernel {N : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) (x : Space N) :
    ‖rieszKernel N alpha x‖ = rieszConstant N alpha * ‖x‖ ^ (alpha - (N : ℝ)) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (rieszKernel_nonneg halpha halphaN x),
    rieszKernel_eq_norm_rpow halphaN]

/-- Local integrability of the literal source kernel, for each fixed admissible alpha. -/
theorem rieszKernel_locallyIntegrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (halpha : 0 < alpha) (halphaN : alpha < (N : ℝ)) :
    LocallyIntegrable (rieszKernel N alpha) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by
    unfold lebesgue
    infer_instance
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsing : (N : ℝ) - alpha < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa [Space] using (by linarith : (N : ℝ) - alpha < (N : ℝ))
  apply locallyIntegrable_of_norm_le_rpow hdim hsing
    (C := rieszConstant N alpha) ?_ (rieszKernel_measurable N alpha).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [norm_rieszKernel halpha halphaN]
    simp only [neg_sub, le_refl])

/-- Every Euclidean ball has a finite absolute kernel integral, including balls at zero. -/
theorem rieszKernel_integrableOn_ball {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (halpha : 0 < alpha) (halphaN : alpha < (N : ℝ)) (r : ℝ) :
    IntegrableOn (rieszKernel N alpha) (Metric.ball 0 r) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by
    unfold lebesgue
    infer_instance
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsing : (N : ℝ) - alpha < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa [Space] using (by linarith : (N : ℝ) - alpha < (N : ℝ))
  apply integrableOn_ball_of_norm_le_rpow hdim hsing
    (C := rieszConstant N alpha) ?_ (rieszKernel_measurable N alpha).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [norm_rieszKernel halpha halphaN]
    simp only [neg_sub, le_refl])

/-- In particular, compact-region kernel integrals are actual integrable Bochner integrals. -/
theorem rieszKernel_integrableOn_isCompact {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (halpha : 0 < alpha) (halphaN : alpha < (N : ℝ)) {K : Set (Space N)}
    (hK : IsCompact K) : IntegrableOn (rieszKernel N alpha) K (lebesgue N) :=
  (rieszKernel_locallyIntegrable hN halpha halphaN).integrableOn_isCompact hK

/-- Each bounded compact density has a finite original-kernel convolution at every point.
No continuity of the density is assumed. -/
theorem rieszKernel_convolution_integrable_of_bounded_compact_density
    {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) {rho : Space N → ℝ}
    (hrho : AEStronglyMeasurable rho (lebesgue N)) (hc : HasCompactSupport rho)
    {M : ℝ} (hbound : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ M) (x : Space N) :
    Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) := by
  letI : (lebesgue N).IsNegInvariant := by
    unfold lebesgue
    infer_instance
  letI : (lebesgue N).IsAddLeftInvariant := by
    unfold lebesgue
    infer_instance
  let K : Set (Space N) := (fun y : Space N => x - y) '' tsupport rho
  have hK : IsCompact K := hc.image (continuous_const.sub continuous_id)
  have hk : Integrable (K.indicator (rieszKernel N alpha)) (lebesgue N) :=
    (integrable_indicator_iff hK.measurableSet).2
      (rieszKernel_integrableOn_isCompact hN halpha halphaN hK)
  have hprod := (hk.comp_sub_left x).mul_bdd hrho hbound
  apply hprod.congr
  filter_upwards [] with y
  by_cases hy : y ∈ tsupport rho
  · have hxy : x - y ∈ K := ⟨y, hy, rfl⟩
    simp only [indicator_of_mem hxy]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- The local kernel interface specialized to the exact original parameter domain. -/
theorem Parameters.IsAdmissible.rieszKernel_locallyIntegrable {params : Parameters}
    (hparams : params.IsAdmissible) :
    LocallyIntegrable (rieszKernel params.N params.alpha) (lebesgue params.N) :=
  TfcTf000.rieszKernel_locallyIntegrable hparams.1 hparams.2.1 hparams.2.2.1

end TfcTf000
