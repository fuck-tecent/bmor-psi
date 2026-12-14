import Conjectures.Tfc.Tf028.AlphaZeroCriticalFarConvergence
import Conjectures.Tfc.Tf028.AlphaZeroCriticalFatou
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-trial Gamma interaction expansion

F040, original (6.1). A measurable real L1/L2 trial with an actual linear
translation-error bound has a finite zero-alpha near energy. Genuine DCT
pays the near limit. The actual L1 bounded-kernel pair criterion pays an
integrable correlation majorant for the whole far limit. The proved exact
original Gamma first-order identity then yields the literal interaction
quotient limit. These explicit analytic inputs are later paid by the
concrete finite combination of interior ball indicators; they are not
extra hypotheses of the original critical separation theorem.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem correlation_measurable_of_measurable {N : ℕ} {rho : Profile N}
    (hrho : Measurable rho) : Measurable (correlation rho) := by
  have hF : Measurable (fun zx : Space N × Space N => rho zx.2 * rho (zx.2 - zx.1)) :=
    (hrho.comp measurable_snd).mul (hrho.comp (measurable_snd.sub measurable_fst))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem translationError_measurable_of_measurable {N : ℕ} {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) :
    Measurable (translationError rho) := by
  have heq : translationError rho = fun z => 2 * massL2 rho - 2 * correlation rho z := by
    funext z
    exact translationError_eq h2 z
  rw [heq]
  exact measurable_const.sub (measurable_const.mul (correlation_measurable_of_measurable hrho))

/-- A proved linear displacement estimate pays the actual singular near
integrability at alpha=0. No zero-alpha finiteness is an input. -/
theorem fixedTrial_zero_near_integrable {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Integrable (fun z => criticalNearKernel N 0 z * translationError rho z) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : Profile N := fun z => criticalNearKernel N 0 z * translationError rho z
  have hmeas : Measurable f :=
    ((measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball).mul
      (translationError_measurable_of_measurable hrho h2)
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hdecay : ∀ᵐ z ∂(lebesgue N).restrict (Metric.ball (0 : Space N) 1),
      ‖f z‖ ≤ C * ‖z‖ ^ (-((N : ℝ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with z hz hz0
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hp : ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ = ‖z‖ ^ (-((N : ℝ) - 1)) := by
      calc
        _ = ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖z‖ ^ ((0 - (N : ℝ)) + 1) := (Real.rpow_add hn _ _).symm
        _ = _ := by congr 1; ring
    change ‖criticalNearKernel N 0 z * translationError rho z‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (criticalNearIntegrand_nonneg 0 rho z),
      criticalNearKernel, indicator_of_mem hz]
    calc
      _ ≤ ‖z‖ ^ (0 - (N : ℝ)) * (C * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hlinear z) (Real.rpow_nonneg (norm_nonneg z) _)
      _ = C * (‖z‖ ^ (0 - (N : ℝ)) * ‖z‖) := by ring
      _ = _ := by rw [hp]
  have hI : IntegrableOn f (Metric.ball (0 : Space N) 1) (lebesgue N) :=
    integrableOn_ball_of_norm_le_rpow (by simpa only [finrank_euclideanSpace_fin] using hN)
      (by simp only [finrank_euclideanSpace_fin]; linarith) hdecay hmeas.aestronglyMeasurable
  have hsupp : (Metric.ball (0 : Space N) 1).indicator f = f := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, f, criticalNearKernel, indicator_of_notMem hz, zero_mul]
  simpa only [hsupp] using hI.integrable_indicator measurableSet_ball

theorem fixedTrial_near_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun alpha : ℝ => nearTranslationIntegral alpha rho) (𝓝[>] (0 : ℝ))
      (𝓝 (nearTranslationIntegral 0 rho)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let bound : Profile N := fun z => criticalNearKernel N 0 z * translationError rho z
  have hI : Integrable bound (lebesgue N) := fixedTrial_zero_near_integrable hN hrho h2 hlinear
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => criticalNearKernel N alpha z * translationError rho z) (lebesgue N) := by
    apply Eventually.of_forall
    intro alpha
    exact (((measurable_norm.pow_const (alpha - (N : ℝ))).indicator measurableSet_ball).mul
      (translationError_measurable_of_measurable hrho h2)).aestronglyMeasurable
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖criticalNearKernel N alpha z * translationError rho z‖ ≤ bound z := by
    filter_upwards [self_mem_nhdsWithin] with alpha ha
    filter_upwards [hne] with z hz0
    rw [Real.norm_eq_abs, abs_of_nonneg (criticalNearIntegrand_nonneg alpha rho z)]
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hn1 : ‖z‖ ≤ 1 := by
        exact (show ‖z‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hz).le
      have hp := Real.rpow_le_rpow_of_exponent_ge hn hn1
        (show 0 - (N : ℝ) ≤ alpha - (N : ℝ) by linarith [show 0 < alpha from ha])
      simpa only [bound, criticalNearKernel, indicator_of_mem hz, translationError] using
        mul_le_mul_of_nonneg_right hp (massL2_nonneg (rho - translate z rho))
    · simp only [bound, criticalNearKernel, indicator_of_notMem hz, zero_mul, le_refl]
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => criticalNearKernel N alpha z * translationError rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (bound z)) := by
    filter_upwards [hne] with z hz0
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hp := (Real.continuousAt_const_rpow (norm_pos_iff.mpr hz0).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [bound, criticalNearKernel, indicator_of_mem hz, Function.comp_def] using
        hp.mul (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => translationError rho z)
          (𝓝[>] (0 : ℝ)) (𝓝 (translationError rho z)))
    · simp only [bound, criticalNearKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hI hpoint

/-- L1 pays an actual integrable majorant for the whole signed correlation. -/
theorem correlation_integrable_of_L1 {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) : Integrable (correlation rho) (lebesgue N) := by
  have h := weighted_correlation_integrable
    (pairIntegrable_L1_bounded (K := fun _ : Space N => (1 : ℝ)) h1 measurable_const
      zero_le_one (fun _ => by norm_num))
  simpa only [one_mul] using h

theorem fixedTrial_far_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h1 : Integrable rho (lebesgue N)) :
    Tendsto (fun alpha : ℝ => farCorrelationIntegral alpha rho) (𝓝[>] (0 : ℝ))
      (𝓝 (farCorrelationIntegral 0 rho)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => criticalFarKernel N alpha z * correlation rho z) (lebesgue N) :=
    Eventually.of_forall fun alpha =>
      ((criticalFarKernel_measurable N alpha).mul
        (correlation_measurable_of_measurable hrho)).aestronglyMeasurable
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < (N : ℝ) :=
    (gt_mem_nhds hNr).filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖criticalFarKernel N alpha z * correlation rho z‖ ≤ |correlation rho z| := by
    filter_upwards [hsmall] with alpha ha
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (criticalFarKernel_abs_le_one ha.le z) (abs_nonneg (correlation rho z))
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => criticalFarKernel N alpha z * correlation rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalFarKernel N 0 z * correlation rho z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hn : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hp := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [criticalFarKernel, indicator_of_mem hz, Function.comp_def] using
        hp.mul (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => correlation rho z)
          (𝓝[>] (0 : ℝ)) (𝓝 (correlation rho z)))
    · simp only [criticalFarKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence (fun z => |correlation rho z|)
    hmeas hbound (by simpa only [Real.norm_eq_abs] using (correlation_integrable_of_L1 h1).norm) hpoint

theorem fixedTrial_pair_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (h2 : MemLp rho 2 (lebesgue N)) (h1 : Integrable rho (lebesgue N)) :
    Integrable (pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hn := pairIntegrable_L2_L1 h2 (rieszNear_integrable hN ha haN)
  have hf := pairIntegrable_L1_bounded h1 (criticalFarKernel_measurable N alpha)
    zero_le_one (criticalFarKernel_abs_le_one haN.le)
  apply (hn.add (hf.const_mul (rieszConstant N alpha))).congr
  exact Eventually.of_forall fun z => by
    simp only [pairIntegrand, Pi.add_apply]
    rw [congrFun (rieszKernel_eq_near_add_far N alpha) (z.1 - z.2),
      congrFun (rieszFar_eq_coefficient_raw haN) (z.1 - z.2)]
    ring

/-- Actual source fixed-trial expansion in the full real alpha variable,
with original Gamma coefficient and no supplied expansion or J value. -/
theorem fixedTrial_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    (h1 : Integrable rho (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun alpha : ℝ =>
      (pairEnergy (rieszKernel N alpha) rho rho - massL2 rho) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm rho)) := by
  have hn := fixedTrial_near_tendsto hN hrho h2 hlinear
  have hf := fixedTrial_far_tendsto hN hrho h1
  have hc := rieszConstant_div_alpha_tendsto hN
  have hm := kernelMassFactor_first_order hN
  have hlim := ((hm.mul_const (massL2 rho)).sub ((hc.div_const 2).mul hn)).add (hc.mul hf)
  have hresult : Tendsto (fun alpha : ℝ =>
      ((kernelMassFactor N alpha - 1) / alpha) * massL2 rho -
        (rieszConstant N alpha / (2 * alpha)) * nearTranslationIntegral alpha rho +
        (rieszConstant N alpha / alpha) * farCorrelationIntegral alpha rho)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm rho)) := by
    convert hlim using 1
    · funext alpha
      ring
    · dsimp only [criticalForm]
      ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < (N : ℝ) :=
    (gt_mem_nhds hNr).filter_mono nhdsWithin_le_nhds
  apply hresult.congr'
  filter_upwards [self_mem_nhdsWithin, hsmall] with alpha ha haN
  exact (pairEnergy_first_order_identity hN ha haN h2
    (fixedTrial_pair_integrable hN ha haN h2 h1)).2.symm

/-- The actual volume-one ball pays every analytic fixed-trial input. -/
theorem ballTrial_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun alpha : ℝ => (pairEnergy (rieszKernel N alpha) (ballTrial N) (ballTrial N) - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (ballTrial N))) := by
  simpa only [ballTrial_massL2 hN] using fixedTrial_pairEnergy_first_order_tendsto hN
    (ballTrial_measurable N) (ballTrial_memLp N 2) (ballTrial_integrable N)
    (ballTrial_translationError_linear hN)

end TfcTf000.AlphaZero
