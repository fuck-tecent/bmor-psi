import Conjectures.Tfc.Tf039.AlphaZeroBallDifference
import Conjectures.Tfc.Tf039.AlphaZeroCriticalFarTails
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual ball boundary layer and finite zero-alpha critical integrals

F040, original shape-proof (5.2) and (6.1). The literal ball translation
error is bounded by the volume of the annulus of thickness norm z. Haar
ball scaling and the elementary difference-of-powers bound give an actual
linear modulus in every N>=1, including intervals. The singular zero-alpha
near integrand is then dominated by an integrable power on B1. The far
integral is paid by the actual ball L1 moment and bounded bare far kernel.
No logarithmic regularity, correlation rate, finiteness or profile limit
is a premise. This file does not construct the improving critical trial.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem ball_real_of_pos (N : ℕ) {R : ℝ} (hR : 0 < R) :
    (lebesgue N).real (Metric.ball (0 : Space N) R) = R ^ N * unitVolume N := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hR
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), unitVolume] using congrArg ENNReal.toReal h

private theorem ballIndicator_integral (N : ℕ) (R : ℝ) :
    (∫ x, TfcTf000.ballIndicator N R x ∂lebesgue N) =
      (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  unfold TfcTf000.ballIndicator
  rw [integral_indicator_const (1 : ℝ) measurableSet_ball, smul_eq_mul, mul_one]

/-- The literal squared difference vanishes inside the smaller ball and
outside the larger ball; on the annulus it is at most one. -/
theorem ballIndicator_translation_layer {N : ℕ} {R : ℝ} (hR : 0 < R)
    (z x : Space N) :
    |TfcTf000.ballIndicator N R x - TfcTf000.ballIndicator N R (x - z)| ^ 2 ≤
      TfcTf000.ballIndicator N (R + ‖z‖) x - TfcTf000.ballIndicator N (R - ‖z‖) x := by
  have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - z) z
  by_cases hin : ‖x‖ < R - ‖z‖
  · have hx : x ∈ Metric.ball (0 : Space N) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [norm_nonneg z]
    have hshift : x - z ∈ Metric.ball (0 : Space N) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      exact (norm_sub_le x z).trans_lt (by linarith)
    have hinner : x ∈ Metric.ball (0 : Space N) (R - ‖z‖) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hin
    have houter : x ∈ Metric.ball (0 : Space N) (R + ‖z‖) := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [norm_nonneg z]
    simp only [TfcTf000.ballIndicator, indicator_of_mem hx, indicator_of_mem hshift,
      indicator_of_mem hinner, indicator_of_mem houter]
    norm_num
  · have hinner : x ∉ Metric.ball (0 : Space N) (R - ‖z‖) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hin
    by_cases hout : ‖x‖ < R + ‖z‖
    · have houter : x ∈ Metric.ball (0 : Space N) (R + ‖z‖) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hout
      by_cases hx : x ∈ Metric.ball (0 : Space N) R <;>
        by_cases hshift : x - z ∈ Metric.ball (0 : Space N) R <;>
        simp [TfcTf000.ballIndicator, indicator_of_mem, indicator_of_notMem, hx, hshift,
          houter, hinner]
    · have hx : x ∉ Metric.ball (0 : Space N) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith [norm_nonneg z]
      have hshift : x - z ∉ Metric.ball (0 : Space N) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      have houter : x ∉ Metric.ball (0 : Space N) (R + ‖z‖) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hout
      simp only [TfcTf000.ballIndicator, indicator_of_notMem hx, indicator_of_notMem hshift,
        indicator_of_notMem hinner, indicator_of_notMem houter]
      norm_num

theorem ballIndicator_translation_volume_bound {N : ℕ} {R : ℝ} (hR : 0 < R)
    (z : Space N) :
    translationError (TfcTf000.ballIndicator N R) z ≤
      (lebesgue N).real (Metric.ball (0 : Space N) (R + ‖z‖)) -
        (lebesgue N).real (Metric.ball (0 : Space N) (R - ‖z‖)) := by
  have hf := TfcTf000.ballIndicator_memLp N 2 R
  have hI : Integrable
      (fun x => |TfcTf000.ballIndicator N R x - TfcTf000.ballIndicator N R (x - z)| ^ 2)
      (lebesgue N) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, translate] using
      (hf.sub (memLp_translate hf z)).integrable_norm_pow (p := 2) (by decide)
  have houter : Integrable (TfcTf000.ballIndicator N (R + ‖z‖)) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 _)
  have hinner : Integrable (TfcTf000.ballIndicator N (R - ‖z‖)) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 _)
  have hmajor : Integrable (fun x =>
      TfcTf000.ballIndicator N (R + ‖z‖) x - TfcTf000.ballIndicator N (R - ‖z‖) x) (lebesgue N) :=
    (houter.sub hinner).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hI hmajor
    (Eventually.of_forall fun x => ballIndicator_translation_layer hR z x)
  rw [integral_sub houter hinner, ballIndicator_integral, ballIndicator_integral] at hle
  exact hle

private theorem symmetric_radius_power_bound (N : ℕ) {R s : ℝ}
    (hR : 0 < R) (hs : 0 ≤ s) (hsmall : s ≤ R / 2) :
    (R + s) ^ N - (R - s) ^ N ≤ 2 * (N : ℝ) * (2 * R) ^ (N - 1) * s := by
  have ha : 0 ≤ R + s := by linarith
  have hb : 0 ≤ R - s := by linarith
  have hmax : max |R + s| |R - s| ≤ 2 * R := by
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact max_le (by linarith) (by linarith)
  have hpow : max |R + s| |R - s| ^ (N - 1) ≤ (2 * R) ^ (N - 1) :=
    pow_le_pow_left₀ ((abs_nonneg (R + s)).trans (le_max_left _ _)) hmax _
  have habs : |(R + s) - (R - s)| = 2 * s := by
    rw [show (R + s) - (R - s) = 2 * s by ring, abs_of_nonneg (by linarith)]
  calc
    _ ≤ |(R + s) ^ N - (R - s) ^ N| := le_abs_self _
    _ ≤ |(R + s) - (R - s)| * (N : ℝ) * max |R + s| |R - s| ^ (N - 1) :=
      abs_pow_sub_pow_le (R + s) (R - s) N
    _ ≤ (2 * s) * (N : ℝ) * (2 * R) ^ (N - 1) := by
      rw [habs]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

def ballLayerConstant (N : ℕ) : ℝ :=
  2 * (N : ℝ) * (2 * unitRadius N) ^ (N - 1) * unitVolume N + 8 / unitRadius N

theorem ballLayerConstant_pos (N : ℕ) : 0 < ballLayerConstant N := by
  unfold ballLayerConstant
  have hR := unitRadius_pos N
  have hV := unitVolume_pos N
  positivity

/-- This global linear bound is derived for the actual volume-one ball,
including N=1. The large-displacement part uses its proved unit moment. -/
theorem ballTrial_translationError_linear {N : ℕ} (hN : 1 ≤ N) (z : Space N) :
    translationError (ballTrial N) z ≤ ballLayerConstant N * ‖z‖ := by
  let R := unitRadius N
  have hR : 0 < R := unitRadius_pos N
  have hV := unitVolume_pos N
  have hcoefficient : 0 ≤ 2 * (N : ℝ) * (2 * R) ^ (N - 1) * unitVolume N := by positivity
  by_cases hs : ‖z‖ ≤ R / 2
  · have hinner : 0 < R - ‖z‖ := by linarith
    have houter : 0 < R + ‖z‖ := by positivity
    have hv := ballIndicator_translation_volume_bound hR z
    rw [ball_real_of_pos N houter, ball_real_of_pos N hinner] at hv
    have hp := mul_le_mul_of_nonneg_right
      (symmetric_radius_power_bound N hR (norm_nonneg z) hs) hV.le
    have hsmall : translationError (ballTrial N) z ≤
        (2 * (N : ℝ) * (2 * R) ^ (N - 1) * unitVolume N) * ‖z‖ := by
      change translationError (TfcTf000.ballIndicator N R) z ≤ _
      calc
        _ ≤ (R + ‖z‖) ^ N * unitVolume N - (R - ‖z‖) ^ N * unitVolume N := hv
        _ = ((R + ‖z‖) ^ N - (R - ‖z‖) ^ N) * unitVolume N := by ring
        _ ≤ (2 * (N : ℝ) * (2 * R) ^ (N - 1) * ‖z‖) * unitVolume N := hp
        _ = _ := by ring
    exact hsmall.trans (mul_le_mul_of_nonneg_right (by
      change _ ≤ _ + 8 / R
      exact le_add_of_nonneg_right (div_nonneg (by norm_num) hR.le)) (norm_nonneg z))
  · have hcorr := correlation_abs_le (ballTrial_memLp N 2) z
    rw [ballTrial_massL2 hN] at hcorr
    have hfour : translationError (ballTrial N) z ≤ 4 := by
      rw [translationError_eq (ballTrial_memLp N 2), ballTrial_massL2 hN]
      linarith [neg_le_of_abs_le hcorr]
    have hlarge : 4 ≤ (8 / R) * ‖z‖ := by
      have hs' : R / 2 < ‖z‖ := lt_of_not_ge hs
      have hquot : 4 ≤ (8 * ‖z‖) / R := (le_div_iff₀ hR).2 (by linarith)
      convert hquot using 1 <;> ring
    exact hfour.trans (hlarge.trans (mul_le_mul_of_nonneg_right (by
      change 8 / R ≤ _ + 8 / R
      exact le_add_of_nonneg_left hcoefficient) (norm_nonneg z)))

theorem ballTrial_correlation_measurable (N : ℕ) : Measurable (correlation (ballTrial N)) := by
  have hF : Measurable (fun zx : Space N × Space N =>
      ballTrial N zx.2 * ballTrial N (zx.2 - zx.1)) :=
    ((ballTrial_measurable N).comp measurable_snd).mul
      ((ballTrial_measurable N).comp (measurable_snd.sub measurable_fst))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem ballTrial_translationError_measurable (N : ℕ) :
    Measurable (translationError (ballTrial N)) := by
  have heq : translationError (ballTrial N) =
      fun z => 2 * massL2 (ballTrial N) - 2 * correlation (ballTrial N) z := by
    funext z
    exact translationError_eq (ballTrial_memLp N 2) z
  rw [heq]
  exact measurable_const.sub (measurable_const.mul (ballTrial_correlation_measurable N))

/-- The genuine zero-alpha singular near integral is finite because its
actual ball translation error cancels one power of the radial singularity. -/
theorem ballTrial_zero_near_integrable {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun z => criticalNearKernel N 0 z * translationError (ballTrial N) z)
      (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : Profile N := fun z => criticalNearKernel N 0 z * translationError (ballTrial N) z
  have hmeas : Measurable f :=
    ((measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball).mul
      (ballTrial_translationError_measurable N)
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hdecay : ∀ᵐ z ∂(lebesgue N).restrict (Metric.ball (0 : Space N) 1),
      ‖f z‖ ≤ ballLayerConstant N * ‖z‖ ^ (-((N : ℝ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with z hz hz0
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hK : 0 ≤ ‖z‖ ^ (0 - (N : ℝ)) := Real.rpow_nonneg (norm_nonneg z) _
    have hDelta : 0 ≤ translationError (ballTrial N) z := massL2_nonneg _
    have hp : ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ = ‖z‖ ^ (-((N : ℝ) - 1)) := by
      calc
        _ = ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖z‖ ^ ((0 - (N : ℝ)) + 1) := (Real.rpow_add hn _ _).symm
        _ = _ := by congr 1; ring
    change ‖criticalNearKernel N 0 z * translationError (ballTrial N) z‖ ≤ _
    rw [criticalNearKernel, indicator_of_mem hz, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hK hDelta)]
    calc
      _ ≤ ‖z‖ ^ (0 - (N : ℝ)) * (ballLayerConstant N * ‖z‖) :=
        mul_le_mul_of_nonneg_left (ballTrial_translationError_linear hN z) hK
      _ = ballLayerConstant N * (‖z‖ ^ (0 - (N : ℝ)) * ‖z‖) := by ring
      _ = _ := by rw [hp]
  have hI : IntegrableOn f (Metric.ball (0 : Space N) 1) (lebesgue N) :=
    integrableOn_ball_of_norm_le_rpow (by simpa only [finrank_euclideanSpace_fin] using hN)
      (by simp only [finrank_euclideanSpace_fin]; linarith) hdecay hmeas.aestronglyMeasurable
  have hsupport : (Metric.ball (0 : Space N) 1).indicator f = f := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, f, criticalNearKernel, indicator_of_notMem hz, zero_mul]
  have hglobal := hI.integrable_indicator measurableSet_ball
  rw [hsupport] at hglobal
  exact hglobal

/-- The bare zero-alpha far kernel is bounded on its actual support. -/
theorem criticalFarKernel_zero_abs_le_one (N : ℕ) (z : Space N) :
    |criticalFarKernel N 0 z| ≤ 1 := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hn : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hp := Real.rpow_le_rpow_of_nonpos zero_lt_one hn
      (show 0 - (N : ℝ) ≤ 0 from sub_nonpos.mpr (Nat.cast_nonneg N))
    simpa only [criticalFarKernel, indicator_of_mem hz,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), Real.one_rpow] using hp
  · simp only [criticalFarKernel, indicator_of_notMem hz, abs_zero, zero_le_one]

theorem ballTrial_zero_far_integrable (N : ℕ) :
    Integrable (fun z => criticalFarKernel N 0 z * correlation (ballTrial N) z) (lebesgue N) :=
  weighted_correlation_integrable (pairIntegrable_L1_bounded (ballTrial_integrable N)
    (criticalFarKernel_measurable N 0) zero_le_one (criticalFarKernel_zero_abs_le_one N))

/-- Both actual integrals defining the source J(b) are finite, with no
regularity or finiteness premise on the ball indicator. -/
theorem ballTrial_criticalForm_integrals_finite {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun z => criticalNearKernel N 0 z * translationError (ballTrial N) z) (lebesgue N) ∧
      Integrable (fun z => criticalFarKernel N 0 z * correlation (ballTrial N) z) (lebesgue N) :=
  ⟨ballTrial_zero_near_integrable hN, ballTrial_zero_far_integrable N⟩

end TfcTf000.AlphaZero
