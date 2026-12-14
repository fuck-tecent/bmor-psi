import Conjectures.Tfc.Tf153.Tf000Group1
import Conjectures.Tfc.Tf153.Tf039Group1
import Conjectures.Tfc.Tf153.Tf039Group2
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf039 by epiclolia (ef69c7130), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf039.AlphaZeroCriticalBallLayer
section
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
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroCriticalCorrelation
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual correlation convergence from an alleged critical density ball limit

F040, original shape-proof (5.1). Cauchy--Schwarz and actual translation
isometry give a displacement-UNIFORM bound for genuine Euclidean integrals.
The original-state consumer derives both unit L2 density masses from the
actual critical normalization and derives the ball's unit mass. The density
limit is the alleged limit used conditionally in the source contradiction;
no correlation/translation-error limit is supplied as an input. This module
alone proves neither a far integral limit nor the final separation.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def crossCorrelation {N : ℕ} (f g : Profile N) (z : Space N) : ℝ :=
  ∫ x, f x * g (x - z) ∂lebesgue N

theorem crossCorrelation_integrable {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    Integrable (fun x => f x * g (x - z)) (lebesgue N) :=
  (hf.integrable_mul (memLp_translate hg z)).congr (Eventually.of_forall fun _ => rfl)

theorem crossCorrelation_abs_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    |crossCorrelation f g z| ≤ massL2 f ^ ((1 : ℝ) / 2) * massL2 g ^ ((1 : ℝ) / 2) := by
  have hholder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hH := integral_mul_norm_le_Lp_mul_Lq (E := ℝ) (f := f) (g := translate z g)
    hholder (by simpa using hf) (by simpa using memLp_translate hg z)
  have hA : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂lebesgue N) = massL2 f := by
    simp only [Real.norm_eq_abs, Real.rpow_two, massL2]
  have hG : (∫ x, ‖translate z g x‖ ^ (2 : ℝ) ∂lebesgue N) = massL2 g := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, massL2] using massL2_translate z g
  rw [hA, hG] at hH
  calc
    _ ≤ ∫ x, |f x| * |g (x - z)| ∂lebesgue N := by
      simpa only [crossCorrelation, Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x => f x * g (x - z))
    _ ≤ _ := by simpa only [Real.norm_eq_abs, translate] using hH

theorem correlation_sub_cross {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    correlation f z - correlation g z =
      crossCorrelation (f - g) f z + crossCorrelation g (f - g) z := by
  have hD := hf.sub hg
  have hIf := correlation_integrable hf z
  have hIg := correlation_integrable hg z
  have hI1 := crossCorrelation_integrable hD hf z
  have hI2 := crossCorrelation_integrable hg hD z
  unfold correlation crossCorrelation
  rw [← integral_sub hIf hIg, ← integral_add hI1 hI2]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change f x * f (x - z) - g x * g (x - z) =
      (f x - g x) * f (x - z) + g x * (f (x - z) - g (x - z))
    ring

/-- The source estimate is derived for arbitrary real finite-L2 densities. -/
theorem correlation_difference_bound {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    |correlation f z - correlation g z| ≤ massL2 (f - g) ^ ((1 : ℝ) / 2) *
      (massL2 f ^ ((1 : ℝ) / 2) + massL2 g ^ ((1 : ℝ) / 2)) := by
  rw [correlation_sub_cross hf hg z]
  calc
    _ ≤ |crossCorrelation (f - g) f z| + |crossCorrelation g (f - g) z| := abs_add_le _ _
    _ ≤ massL2 (f - g) ^ ((1 : ℝ) / 2) * massL2 f ^ ((1 : ℝ) / 2) +
        massL2 g ^ ((1 : ℝ) / 2) * massL2 (f - g) ^ ((1 : ℝ) / 2) := by
      exact add_le_add (crossCorrelation_abs_le (hf.sub hg) hf z) (crossCorrelation_abs_le hg (hf.sub hg) z)
    _ = _ := by ring

theorem unit_correlation_difference_bound {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (hMf : massL2 f = 1) (hMg : massL2 g = 1) (z : Space N) :
    |correlation f z - correlation g z| ≤ 2 * massL2 (f - g) ^ ((1 : ℝ) / 2) := by
  have h := correlation_difference_bound hf hg z
  simp only [hMf, hMg, Real.one_rpow] at h
  nlinarith

theorem unit_translationError_difference_bound {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (hMf : massL2 f = 1) (hMg : massL2 g = 1) (z : Space N) :
    |translationError f z - translationError g z| ≤ 4 * massL2 (f - g) ^ ((1 : ℝ) / 2) := by
  have h := unit_correlation_difference_bound hf hg hMf hMg z
  have heq : translationError f z - translationError g z =
      -2 * (correlation f z - correlation g z) := by
    rw [translationError_eq hf z, translationError_eq hg z, hMf, hMg]
    ring
  rw [heq, abs_mul]
  norm_num
  linarith

theorem uniform_correlation_of_unit_density_limit {ι : Type*} {l : Filter ι}
    {N : ℕ} {f : ι → Profile N} {g : Profile N}
    (hf : ∀ᶠ i in l, MemLp (f i) 2 (lebesgue N) ∧ massL2 (f i) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun i => massL2 (f i - g)) l (𝓝 (0 : ℝ))) :
    ∀ epsilon > 0, ∀ᶠ i in l, ∀ z : Space N,
      |correlation (f i) z - correlation g z| < epsilon := by
  have hmodulus : Tendsto (fun i => 2 * massL2 (f i - g) ^ ((1 : ℝ) / 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 (2 : ℝ))).mul
        (hlimit.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2))
  intro epsilon hepsilon
  filter_upwards [hf, hmodulus.eventually (gt_mem_nhds hepsilon)] with i hi hsmall
  intro z
  exact (unit_correlation_difference_bound hi.1 hg hi.2 hMg z).trans_lt hsmall

theorem translationError_tendsto_of_unit_density_limit {ι : Type*} {l : Filter ι}
    {N : ℕ} {f : ι → Profile N} {g : Profile N}
    (hf : ∀ᶠ i in l, MemLp (f i) 2 (lebesgue N) ∧ massL2 (f i) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun i => massL2 (f i - g)) l (𝓝 (0 : ℝ))) (z : Space N) :
    Tendsto (fun i => translationError (f i) z) l (𝓝 (translationError g z)) := by
  have hmodulus : Tendsto (fun i => 4 * massL2 (f i - g) ^ ((1 : ℝ) / 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (4 : ℝ)) l (𝓝 (4 : ℝ))).mul
        (hlimit.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound : ∀ᶠ i in l, |translationError (f i) z - translationError g z| ≤
      4 * massL2 (f i - g) ^ ((1 : ℝ) / 2) := by
    filter_upwards [hf] with i hi
    exact unit_translationError_difference_bound hi.1 hg hi.2 hMg z
  have habs := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmodulus
    (Eventually.of_forall fun _ => abs_nonneg _) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using habs

/-- The alleged critical ball limit is used ONLY conditionally here, as in
source Section 5. Actual original states pay every correlation input. -/
theorem original_ground_critical_correlation_of_ball_limit {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ} {alpha : ι → ℝ} {u : ι → Profile N}
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p (2 * p) (alpha i)) (u i))
    (hlimit : Tendsto (fun i => massL2
      (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N)) - ballTrial N))
      l (𝓝 (0 : ℝ))) :
    (∀ epsilon > 0, ∀ᶠ i in l, ∀ z : Space N,
      |correlation (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N))) z -
        correlation (ballTrial N) z| < epsilon) ∧
    (∀ z : Space N, Tendsto (fun i => translationError
      (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N))) z)
      l (𝓝 (translationError (ballTrial N) z))) := by
  have hf : ∀ᶠ i in l,
      MemLp (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N))) 2 (lebesgue N) ∧
        massL2 (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N))) = 1 := by
    filter_upwards [hu] with i hi
    exact ⟨(ground_normalized_density_data hi (by rfl)).1, (ground_critical_density_moments hi rfl).2⟩
  have hg := ballTrial_memLp N 2
  have hMg := ballTrial_massL2 hN
  exact ⟨uniform_correlation_of_unit_density_limit hf hg hMg hlimit,
    fun z => translationError_tendsto_of_unit_density_limit hf hg hMg hlimit z⟩

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroCriticalFarConvergence
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Whole far integral convergence for actual critical ground sequences

F040, original shape-proof (5.1) and the far term of (5.3). Actual unit L2
density moments and the paid correlation estimate yield pointwise moving
correlation convergence. On each finite ball the bare far kernel is at
most one, so genuine dominated convergence pays the annulus limit. The
already-proved common far-tail modulus removes the tail with its radius
chosen before alpha and every actual ground. The limiting ball's compact
correlation support pays its zero tail. Only the alleged density-ball L2
limit is a conditional antecedent, exactly as in the source contradiction.
No far-integral limit, compactness, rate or uniform seminorm is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def cappedFarIntegrand {N : ℕ} (alpha R : ℝ) (rho : Profile N) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator
    (fun z => criticalFarKernel N alpha z * correlation rho z)

theorem criticalFarKernel_abs_le_one {N : ℕ} {alpha : ℝ}
    (haN : alpha ≤ (N : ℝ)) (z : Space N) :
    |criticalFarKernel N alpha z| ≤ 1 := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hn : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hp := Real.rpow_le_rpow_of_nonpos zero_lt_one hn (sub_nonpos.mpr haN)
    simpa only [criticalFarKernel, indicator_of_mem hz,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), Real.one_rpow] using hp
  · simp only [criticalFarKernel, indicator_of_notMem hz, abs_zero, zero_le_one]

theorem criticalFarKernel_tendsto {N : ℕ} {alpha : ℕ → ℝ}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ))) (z : Space N) :
    Tendsto (fun n => criticalFarKernel N (alpha n) z) atTop (𝓝 (criticalFarKernel N 0 z)) := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hn : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hpow := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
      (ha.sub_const (N : ℝ))
    simpa only [criticalFarKernel, indicator_of_mem hz, Function.comp_def] using hpow
  · simp only [criticalFarKernel, indicator_of_notMem hz]
    exact tendsto_const_nhds

private theorem correlation_tendsto_of_unit_density_limit {N : ℕ}
    {rho : ℕ → Profile N} {g : Profile N}
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun n => massL2 (rho n - g)) atTop (𝓝 (0 : ℝ))) (z : Space N) :
    Tendsto (fun n => correlation (rho n) z) atTop (𝓝 (correlation g z)) := by
  have huniform := uniform_correlation_of_unit_density_limit (Eventually.of_forall hrho) hg hMg hlimit
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [huniform epsilon hepsilon] with n hn
  simpa only [Real.dist_eq] using hn z

/-- Actual finite-annulus DCT from the literal density error. Its generic
integrability premise is paid by the original-ground consumer below. -/
theorem critical_far_cap_tendsto_of_unit_density_limit {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {rho : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (haN : ∀ n, alpha n ≤ (N : ℝ))
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hfar : ∀ n, Integrable
      (fun z => criticalFarKernel N (alpha n) z * correlation (rho n) z) (lebesgue N))
    (hlimit : Tendsto (fun n => massL2 (rho n - ballTrial N)) atTop (𝓝 (0 : ℝ))) (R : ℝ) :
    Tendsto (fun n => ∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) atTop
      (𝓝 (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)) := by
  have hF : ∀ n, AEStronglyMeasurable (cappedFarIntegrand (alpha n) R (rho n)) (lebesgue N) :=
    fun n => (hfar n).aestronglyMeasurable.indicator measurableSet_ball
  have hbound : ∀ n, ∀ z : Space N,
      ‖cappedFarIntegrand (alpha n) R (rho n) z‖ ≤ TfcTf000.ballIndicator N R z := by
    intro n z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := criticalFarKernel_abs_le_one (haN n) z
      have hC := correlation_abs_le (hrho n).1 z
      rw [(hrho n).2] at hC
      simp only [cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_mem hz,
        Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul hK hC (abs_nonneg _) zero_le_one
    · simp only [cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_notMem hz, norm_zero, le_refl]
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => cappedFarIntegrand (alpha n) R (rho n) z) atTop
      (𝓝 (cappedFarIntegrand 0 R (ballTrial N) z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := criticalFarKernel_tendsto ha z
      have hC := correlation_tendsto_of_unit_density_limit hrho (ballTrial_memLp N 2)
        (ballTrial_massL2 hN) hlimit z
      simpa only [cappedFarIntegrand, indicator_of_mem hz] using hK.mul hC
    · simp only [cappedFarIntegrand, indicator_of_notMem hz]
      exact tendsto_const_nhds
  exact tendsto_integral_of_dominated_convergence (TfcTf000.ballIndicator N R) hF
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R))
    (fun n => Eventually.of_forall (hbound n)) hpoint

theorem farCorrelationIntegral_eq_cap_add_tail {N : ℕ} {alpha R : ℝ} {rho : Profile N}
    (hi : Integrable (fun z => criticalFarKernel N alpha z * correlation rho z) (lebesgue N)) :
    farCorrelationIntegral alpha rho =
      (∫ z, cappedFarIntegrand alpha R rho z ∂lebesgue N) +
        (∫ z, criticalTailKernel N alpha R z * correlation rho z ∂lebesgue N) := by
  have hcap : Integrable (cappedFarIntegrand alpha R rho) (lebesgue N) :=
    hi.indicator measurableSet_ball
  have htail : Integrable (fun z => criticalTailKernel N alpha R z * correlation rho z) (lebesgue N) := by
    apply (hi.indicator (show MeasurableSet (Metric.ball (0 : Space N) R)ᶜ from
      measurableSet_ball.compl)).congr
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ (Metric.ball (0 : Space N) R)ᶜ
      · simp only [criticalTailKernel, indicator_of_mem hz]
      · simp only [criticalTailKernel, indicator_of_notMem hz, zero_mul]
  rw [← integral_add hcap htail]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change criticalFarKernel N alpha z * correlation rho z =
      cappedFarIntegrand alpha R rho z + criticalTailKernel N alpha R z * correlation rho z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hzc : z ∉ (Metric.ball (0 : Space N) R)ᶜ := not_not.mpr hz
      simp only [cappedFarIntegrand, indicator_of_mem hz, criticalTailKernel,
        indicator_of_notMem hzc, zero_mul, add_zero]
    · have hzc : z ∈ (Metric.ball (0 : Space N) R)ᶜ := hz
      simp only [cappedFarIntegrand, indicator_of_notMem hz, criticalTailKernel,
        indicator_of_mem hzc, zero_add]

theorem ballTrial_far_cap_eq_full {N : ℕ} {R : ℝ} (hR : 2 * unitRadius N ≤ R) :
    (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N) =
      farCorrelationIntegral 0 (ballTrial N) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change cappedFarIntegrand 0 R (ballTrial N) z = criticalFarKernel N 0 z * correlation (ballTrial N) z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · simp only [cappedFarIntegrand, indicator_of_mem hz]
    · have hn : R ≤ ‖z‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hC := ballTrial_correlation_eq_zero_of_norm_ge (hR.trans hn)
      simp only [cappedFarIntegrand, indicator_of_notMem hz, hC, mul_zero]

/-- Every original critical sequence pays the domain, unit-density and
common-tail inputs. The only conditional limit is the alleged density-ball
L2 convergence used in the source's contradiction argument. -/
theorem original_ground_critical_far_tendsto_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => farCorrelationIntegral (alpha n)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))))
      atTop (𝓝 (farCorrelationIntegral 0 (ballTrial N))) := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  let a := alphaZeroWindow N p
  have ha0 : 0 < a := alphaZeroWindow_pos hN hp
  have haN : a < (N : ℝ) := alphaZeroWindow_lt_N hN hp
  have hac : a < (N : ℝ) * (p - 1) := alphaZeroWindow_lt_critical hN hp
  have hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1 := by
    intro n
    exact ⟨(ground_normalized_density_data (hu n) (by rfl)).1,
      (ground_critical_density_moments (hu n) rfl).2⟩
  have hfar : ∀ n, Integrable
      (fun z => criticalFarKernel N (alpha n) z * correlation (rho n) z) (lebesgue N) := by
    intro n
    have hraw := (ground_critical_first_order_identity (hu n) rfl).2.1
    exact Eq.mp (by rfl) hraw
  have hwindow : ∀ᶠ n in atTop, alpha n ≤ a :=
    (ha.eventually (gt_mem_nhds ha0)).mono fun n hn => hn.le
  have hcost := criticalTailCost_tendsto hN hp ha0 haN hac
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have heps2 : 0 < epsilon / 2 := half_pos hepsilon
  have hsmall : ∀ᶠ R : ℝ in atTop, criticalTailCost N p a R < epsilon / 2 :=
    hcost.eventually (gt_mem_nhds heps2)
  obtain ⟨R, hR, hRC⟩ :=
    ((eventually_ge_atTop (max (1 : ℝ) (2 * unitRadius N))).and hsmall).exists
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRball : 2 * unitRadius N ≤ R := (le_max_right _ _).trans hR
  have hcap := critical_far_cap_tendsto_of_unit_density_limit hN ha
    (fun n => (hu n).isAdmissible.alpha_lt_N.le) hrho hfar hlimit R
  have hcap_small : ∀ᶠ n in atTop,
      |(∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) -
        (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)| < epsilon / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hcap) (epsilon / 2) heps2
  filter_upwards [hwindow, hcap_small] with n hn hcn
  have htail : |∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N| < epsilon / 2 := by
    have hraw := ground_critical_far_tail_bound (hu n) rfl ha0 haN hac hn hR1
    have hbound : |∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N| ≤
        criticalTailCost N p a R := by
      exact Eq.mp (by rfl) hraw
    exact hbound.trans_lt hRC
  change dist (farCorrelationIntegral (alpha n) (rho n)) (farCorrelationIntegral 0 (ballTrial N)) < epsilon
  rw [Real.dist_eq, farCorrelationIntegral_eq_cap_add_tail (R := R) (hfar n),
    ← ballTrial_far_cap_eq_full hRball]
  calc
    _ = |((∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) -
        (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)) +
          (∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N)| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ < epsilon := by linarith

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroCriticalFatou
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual nonnegative near Fatou bound without logarithmic regularity

F040, original shape-proof (5.2). The near energy at alpha=0 is first
treated as its genuine extended nonnegative integral, possibly infinite.
Actual L2 distance, translation isometry and the paid correlation estimate
give pointwise convergence. Fatou supplies the lower bound without a rate
or uniform near seminorm. The original-state consumer pays all positive
alpha integrability and unit moments; it does not assume a liminf bound.
Finiteness of the ball's zero-alpha near integral and the NEGATIVE-coefficient
energy consequence remain separate consumers.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def extendedNearTranslationIntegral {N : ℕ} (alpha : ℝ) (rho : Profile N) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (criticalNearKernel N alpha z * translationError rho z) ∂lebesgue N

theorem criticalNearIntegrand_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N) (z : Space N) :
    0 ≤ criticalNearKernel N alpha z * translationError rho z := by
  have hK : 0 ≤ criticalNearKernel N alpha z := by
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simpa only [criticalNearKernel, indicator_of_mem hz] using Real.rpow_nonneg (norm_nonneg z) _
    · simp only [criticalNearKernel, indicator_of_notMem hz, le_refl]
  exact mul_nonneg hK (massL2_nonneg _)

theorem nearTranslationIntegral_ofReal_eq {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    ENNReal.ofReal (nearTranslationIntegral alpha rho) = extendedNearTranslationIntegral alpha rho :=
  ofReal_integral_eq_lintegral_ofReal (nearTranslation_integrable hN ha haN hrho)
    (Eventually.of_forall fun z => criticalNearIntegrand_nonneg alpha rho z)

theorem criticalNearKernel_tendsto {alpha : ℕ → ℝ}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ))) {N : ℕ} {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun n => criticalNearKernel N (alpha n) z) atTop (𝓝 (criticalNearKernel N 0 z)) := by
  by_cases hzin : z ∈ Metric.ball (0 : Space N) 1
  · have hn : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
    have hpow := (Real.continuousAt_const_rpow hn).tendsto.comp (ha.sub_const (N : ℝ))
    simpa only [criticalNearKernel, indicator_of_mem hzin, Function.comp_def] using hpow
  · simp only [criticalNearKernel, indicator_of_notMem hzin]
    exact tendsto_const_nhds

/-- This is extended-valued Fatou: even an infinite near liminf is allowed.
Only the alleged actual unit-density L2 limit is a conditional antecedent. -/
theorem critical_near_fatou_of_unit_density_limit {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {rho : ℕ → Profile N} {g : Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hapos : ∀ n, 0 < alpha n) (haN : ∀ n, alpha n < (N : ℝ))
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun n => massL2 (rho n - g)) atTop (𝓝 (0 : ℝ))) :
    extendedNearTranslationIntegral 0 g ≤
      liminf (fun n => extendedNearTranslationIntegral (alpha n) (rho n)) atTop := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let F : ℕ → Space N → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal (criticalNearKernel N (alpha n) z * translationError (rho n) z)
  have hF : ∀ n, AEMeasurable (F n) (lebesgue N) := fun n =>
    (nearTranslation_integrable hN (hapos n) (haN n) (hrho n).1).aemeasurable.ennreal_ofReal
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto (fun n => F n z) atTop
      (𝓝 (ENNReal.ofReal (criticalNearKernel N 0 z * translationError g z))) := by
    filter_upwards [hne] with z hz
    have hK := criticalNearKernel_tendsto ha hz
    have hE := translationError_tendsto_of_unit_density_limit (Eventually.of_forall hrho) hg hMg hlimit z
    exact ENNReal.tendsto_ofReal (hK.mul hE)
  have heq : (∫⁻ z, liminf (fun n => F n z) atTop ∂lebesgue N) =
      extendedNearTranslationIntegral 0 g := by
    apply lintegral_congr_ae
    filter_upwards [hpoint] with z hz
    exact hz.liminf_eq
  calc
    _ = ∫⁻ z, liminf (fun n => F n z) atTop ∂lebesgue N := heq.symm
    _ ≤ _ := lintegral_liminf_le' hF

/-- Every original critical sequence supplies all finite-integral/unit-mass
inputs. No logarithmic regularity or desired near liminf is assumed. -/
theorem original_ground_critical_near_fatou_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    extendedNearTranslationIntegral 0 (ballTrial N) ≤
      liminf (fun n => ENNReal.ofReal (nearTranslationIntegral (alpha n)
        (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))))) atTop := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  have hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1 := by
    intro n
    exact ⟨(ground_normalized_density_data (hu n) (by rfl)).1,
      (ground_critical_density_moments (hu n) rfl).2⟩
  have hpos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have haN : ∀ n, alpha n < (N : ℝ) := fun n => (hu n).isAdmissible.alpha_lt_N
  have hfatou := critical_near_fatou_of_unit_density_limit hN ha hpos haN hrho
    (ballTrial_memLp N 2) (ballTrial_massL2 hN) hlimit
  have heq : (fun n => extendedNearTranslationIntegral (alpha n) (rho n)) =
      (fun n => ENNReal.ofReal (nearTranslationIntegral (alpha n) (rho n))) := by
    funext n
    exact (nearTranslationIntegral_ofReal_eq hN (hpos n) (haN n) (hrho n).1).symm
  rw [heq] at hfatou
  exact hfatou

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroCriticalUpperLimit
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual critical first-order upper limit, with the negative near sign

F040, original shape-proof (5.2)-(5.3). Nonnegative extended near Fatou and
the genuine Gamma coefficient limit imply an eventual upper bound for the
NEGATIVE near contribution, even when the positive near integrals diverge.
The actual original first-order identity and the paid whole far convergence
then give the original energy quotient upper limit. It is stated as the
exact eventual upper-bound property, valid also for a minus-infinite upper
limit; no unjustified finite-real limsup convention or bounded near energy
is introduced. Only the alleged density-ball L2 limit is conditional, as
in the source contradiction. The improving fixed trial remains separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

/-- Extended lower limits retain a possibly infinite positive near term.
Transport through a nonnegative convergent coefficient preserves exactly
the eventual upper bound after negation; no upper bound on v is required. -/
theorem negative_near_eventual_upper {c v : ℕ → ℝ} {c0 A : ℝ}
    (hc : ∀ n, 0 ≤ c n) (hv : ∀ n, 0 ≤ v n) (hc0 : 0 ≤ c0) (hA : 0 ≤ A)
    (hclim : Tendsto c atTop (𝓝 c0))
    (hfatou : ENNReal.ofReal A ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop) :
    ∀ epsilon > 0, ∀ᶠ n in atTop, -(c n * v n) < -(c0 * A) + epsilon := by
  have hce := ENNReal.tendsto_ofReal hclim
  have hprod : ENNReal.ofReal (c0 * A) ≤
      liminf (fun n => ENNReal.ofReal (c n * v n)) atTop := by
    calc
      _ = ENNReal.ofReal c0 * ENNReal.ofReal A := ENNReal.ofReal_mul hc0
      _ ≤ ENNReal.ofReal c0 * liminf (fun n => ENNReal.ofReal (v n)) atTop :=
        mul_le_mul_right hfatou _
      _ = liminf (fun n => ENNReal.ofReal (c n)) atTop *
          liminf (fun n => ENNReal.ofReal (v n)) atTop := by rw [hce.liminf_eq]
      _ ≤ liminf (fun n => ENNReal.ofReal (c n) * ENNReal.ofReal (v n)) atTop := by
        have hmul := ENNReal.le_liminf_mul (u := fun n => ENNReal.ofReal (c n))
          (v := fun n => ENNReal.ofReal (v n)) (f := atTop)
        have hfun : ((fun n : ℕ => ENNReal.ofReal (c n)) *
            (fun n : ℕ => ENNReal.ofReal (v n))) =
            (fun n : ℕ => ENNReal.ofReal (c n) * ENNReal.ofReal (v n)) := by
          funext n
          rfl
        rw [hfun] at hmul
        exact hmul
      _ = _ := by
        apply liminf_congr
        exact Eventually.of_forall fun n => (ENNReal.ofReal_mul (hc n)).symm
  intro epsilon hepsilon
  by_cases hpositive : 0 < c0 * A
  · have hlt : ENNReal.ofReal (c0 * A - epsilon) <
        liminf (fun n => ENNReal.ofReal (c n * v n)) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff hpositive).mpr (sub_lt_self _ hepsilon)).trans_le hprod
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    have hreal : c0 * A - epsilon < c n * v n :=
      (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
    linarith
  · have hzero : c0 * A = 0 := le_antisymm (le_of_not_gt hpositive) (mul_nonneg hc0 hA)
    exact Eventually.of_forall fun n => by
      have hnonneg : 0 ≤ c n * v n := mul_nonneg (hc n) (hv n)
      rw [hzero]
      linarith

/-- The finite actual zero-alpha ball near integral identifies the extended
Fatou target; its finiteness was paid by the ball boundary-layer proof. -/
theorem ballTrial_zero_near_ofReal_eq {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal (nearTranslationIntegral 0 (ballTrial N)) =
      extendedNearTranslationIntegral 0 (ballTrial N) :=
  ofReal_integral_eq_lintegral_ofReal (ballTrial_zero_near_integrable hN)
    (Eventually.of_forall fun z => criticalNearIntegrand_nonneg 0 (ballTrial N) z)

/-- The actual original energy quotient satisfies the source upper-limit
property for EVERY critical sequence under its alleged density-ball limit.
Near divergence is allowed and strengthens the negative contribution. -/
theorem original_ground_critical_first_order_upper_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    ∀ epsilon > 0, ∀ᶠ n in atTop,
      (interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n <
          criticalForm (ballTrial N) + epsilon := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  let v : ℕ → ℝ := fun n => nearTranslationIntegral (alpha n) (rho n)
  let c : ℕ → ℝ := fun n => rieszConstant N (alpha n) / (2 * alpha n)
  let c0 : ℝ := 1 / (2 * sphereCoefficient N)
  let A : ℝ := nearTranslationIntegral 0 (ballTrial N)
  let H : ℕ → ℝ := fun n => (kernelMassFactor N (alpha n) - 1) / alpha n +
    (rieszConstant N (alpha n) / alpha n) * farCorrelationIntegral (alpha n) (rho n)
  let H0 : ℝ := firstCoefficient N + (1 / sphereCoefficient N) * farCorrelationIntegral 0 (ballTrial N)
  have hapos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hapos⟩
  have hmass := (kernelMassFactor_first_order hN).comp hright
  have hratio := (rieszConstant_div_alpha_tendsto hN).comp hright
  have hfar := original_ground_critical_far_tendsto_of_ball_limit hN hp ha hu hlimit
  have hH : Tendsto H atTop (𝓝 H0) := by
    simpa only [H, H0, Function.comp_def] using hmass.add (hratio.mul hfar)
  have hc : ∀ n, 0 ≤ c n := by
    intro n
    exact (div_pos (rieszConstant_pos (hapos n) (hu n).isAdmissible.alpha_lt_N)
      (mul_pos two_pos (hapos n))).le
  have hc0 : 0 ≤ c0 := (div_pos zero_lt_one (mul_pos two_pos (sphereCoefficient_pos hN))).le
  have hclim : Tendsto c atTop (𝓝 c0) := by
    have hhalf := hratio.div_const 2
    simpa only [c, c0, Function.comp_def, div_div, mul_comm] using hhalf
  have hv : ∀ n, 0 ≤ v n := fun n => nearTranslationIntegral_nonneg (alpha n) (rho n)
  have hA : 0 ≤ A := nearTranslationIntegral_nonneg 0 (ballTrial N)
  have hfatou : ENNReal.ofReal A ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop := by
    change ENNReal.ofReal (nearTranslationIntegral 0 (ballTrial N)) ≤ _
    rw [ballTrial_zero_near_ofReal_eq hN]
    exact original_ground_critical_near_fatou_of_ball_limit hN ha hu hlimit
  have hnegative := negative_near_eventual_upper hc hv hc0 hA hclim hfatou
  have hidentity (n : ℕ) :
      (interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n =
          H n - c n * v n := by
    have hraw := (ground_critical_first_order_identity (hu n) rfl).2.2
    have hscalar :
        (interaction (zeroParameters N p (2 * p) (alpha n))
          (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n =
        (kernelMassFactor N (alpha n) - 1) / alpha n -
          c n * v n + (rieszConstant N (alpha n) / alpha n) * farCorrelationIntegral (alpha n) (rho n) := by
      exact Eq.mp (by rfl) hraw
    rw [hscalar]
    dsimp only [H]
    ring
  have hJ : criticalForm (ballTrial N) = H0 - c0 * A := by
    dsimp only [criticalForm, H0, c0, A]
    rw [ballTrial_massL2 hN]
    ring
  intro epsilon hepsilon
  have heps2 : 0 < epsilon / 2 := half_pos hepsilon
  have hHupper : ∀ᶠ n in atTop, H n < H0 + epsilon / 2 :=
    hH.eventually (gt_mem_nhds (lt_add_of_pos_right H0 heps2))
  filter_upwards [hHupper, hnegative (epsilon / 2) heps2] with n hHn hneg
  rw [hidentity n, hJ]
  linarith

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroFixedTrialFirstOrder
section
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
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroInteriorTrial
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Concrete separated interior indicator perturbation

F040, original Section 6, with the explicitly recorded and approved
smooth-bump-to-indicator adaptation. Two unit-mass radial pieces are a ball
of relative radius 1/4 and the annulus from 1/2 to 3/4 of the same original
volume-one radius. Their actual difference has zero integral, finite L1/L2
moments and a proved linear translation error. Every fixed perturbed ball
therefore pays the actual Gamma first-order expansion inputs. Positivity
is paid on the explicit small scalar interval. The finite-part pairing,
scalar moment variation and exact restoration remain separate consumers.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def scaledBall (N : ℕ) (k : ℝ) : Profile N :=
  TfcTf000.ballIndicator N (k * unitRadius N)

theorem scaledBall_bounds (N : ℕ) (k : ℝ) (x : Space N) :
    0 ≤ scaledBall N k x ∧ scaledBall N k x ≤ 1 := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem hx, zero_le_one, le_refl, and_self]
  · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem hx, le_refl, zero_le_one, and_self]

theorem scaledBall_measurable (N : ℕ) (k : ℝ) : Measurable (scaledBall N k) :=
  measurable_const.indicator measurableSet_ball

theorem scaledBall_memLp (N : ℕ) (k : ℝ) (r : ℝ≥0∞) : MemLp (scaledBall N k) r (lebesgue N) :=
  TfcTf000.ballIndicator_memLp N r _

theorem scaledBall_integrable (N : ℕ) (k : ℝ) : Integrable (scaledBall N k) (lebesgue N) :=
  memLp_one_iff_integrable.mp (scaledBall_memLp N k 1)

theorem scaledBall_eq_dilate {N : ℕ} {k : ℝ} (hk : 0 < k) :
    scaledBall N k = dilate k (ballTrial N) := by
  funext x
  have hnorm : ‖k⁻¹ • x‖ < unitRadius N ↔ ‖x‖ < k * unitRadius N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
    have hdiv : k⁻¹ * ‖x‖ = ‖x‖ / k := by ring
    rw [hdiv, div_lt_iff₀ hk]
    simp only [mul_comm]
  have hmem : x ∈ Metric.ball (0 : Space N) (k * unitRadius N) ↔
      k⁻¹ • x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm.symm
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · simp only [scaledBall, dilate, ballTrial, TfcTf000.ballIndicator, indicator_of_mem hx,
      indicator_of_mem (hmem.mp hx)]
  · have hxt : k⁻¹ • x ∉ Metric.ball (0 : Space N) (unitRadius N) :=
      fun h => hx (hmem.mpr h)
    simp only [scaledBall, dilate, ballTrial, TfcTf000.ballIndicator,
      indicator_of_notMem hx, indicator_of_notMem hxt]

theorem scaledBall_massL2 {N : ℕ} (hN : 1 ≤ N) {k : ℝ} (hk : 0 < k) :
    massL2 (scaledBall N k) = k ^ N := by
  rw [scaledBall_eq_dilate hk, massL2_dilate _ hk, ballTrial_massL2 hN, mul_one]

theorem scaledBall_integral {N : ℕ} (hN : 1 ≤ N) {k : ℝ} (hk : 0 < k) :
    (∫ x, scaledBall N k x ∂lebesgue N) = k ^ N := by
  calc
    _ = massL2 (scaledBall N k) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem hx, abs_one, one_pow]
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem hx, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    _ = _ := scaledBall_massL2 hN hk

theorem scaledBall_zero_of_radius_le {N : ℕ} (k : ℝ) {x : Space N}
    (hx : k * unitRadius N ≤ ‖x‖) : scaledBall N k x = 0 := by
  have hn : x ∉ Metric.ball (0 : Space N) (k * unitRadius N) := by
    simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
  simpa only [scaledBall, TfcTf000.ballIndicator] using
    (indicator_of_notMem hn (fun _ : Space N => (1 : ℝ)))

private theorem massL2_add_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    massL2 (f + g) ≤ 2 * massL2 f + 2 * massL2 g := by
  have hIf : Integrable (fun x => |f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hIg : Integrable (fun x => |g x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hg.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hIs : Integrable (fun x => |(f + g) x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using (hf.add hg).integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hmajor : Integrable (fun x => 2 * |f x| ^ 2 + 2 * |g x| ^ 2) (lebesgue N) :=
    ((hIf.const_mul 2).add (hIg.const_mul 2)).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hIs hmajor (Eventually.of_forall fun x => by
    simp only [Pi.add_apply, sq_abs]
    nlinarith [sq_nonneg (f x - g x)])
  rw [integral_add (hIf.const_mul 2) (hIg.const_mul 2), integral_const_mul, integral_const_mul] at hle
  exact hle

theorem translationError_amplitude {N : ℕ} (c : ℝ) (f : Profile N) (z : Space N) :
    translationError (P2Mass.amplitude c f) z = c ^ 2 * translationError f z := by
  have heq : P2Mass.amplitude c f - translate z (P2Mass.amplitude c f) =
      P2Mass.amplitude c (f - translate z f) := by
    funext x
    simp only [P2Mass.amplitude, translate, Pi.sub_apply]
    ring
  change massL2 (P2Mass.amplitude c f - translate z (P2Mass.amplitude c f)) = _
  rw [heq, P2Mass.massL2_amplitude]
  rfl

theorem translationError_dilate {N : ℕ} {t : ℝ} (ht : 0 < t) (f : Profile N) (z : Space N) :
    translationError (dilate t f) z = t ^ N * translationError f (t⁻¹ • z) := by
  have heq : dilate t f - translate z (dilate t f) =
      dilate t (f - translate (t⁻¹ • z) f) := by
    funext x
    simp only [dilate, translate, Pi.sub_apply, smul_sub]
  change massL2 (dilate t f - translate z (dilate t f)) = _
  rw [heq, massL2_dilate _ ht]
  rfl

theorem translationError_add_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    translationError (f + g) z ≤ 2 * translationError f z + 2 * translationError g z := by
  have heq : (f + g) - translate z (f + g) =
      (f - translate z f) + (g - translate z g) := by
    funext x
    simp only [translate, Pi.add_apply, Pi.sub_apply]
    ring
  change massL2 ((f + g) - translate z (f + g)) ≤ _
  rw [heq]
  exact massL2_add_le (hf.sub (memLp_translate hf z)) (hg.sub (memLp_translate hg z))

theorem translationError_sub_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    translationError (f - g) z ≤ 2 * translationError f z + 2 * translationError g z := by
  have heq : f - g = f + P2Mass.amplitude (-1) g := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, P2Mass.amplitude]
    ring
  rw [heq]
  have h := translationError_add_le hf (hg.const_mul (-1 : ℝ)) z
  change translationError (f + P2Mass.amplitude (-1) g) z ≤
    2 * translationError f z + 2 * translationError (P2Mass.amplitude (-1) g) z at h
  rw [translationError_amplitude] at h
  norm_num at h
  exact h

def scaledBallLinearConstant (N : ℕ) (k : ℝ) : ℝ :=
  k ^ N * ballLayerConstant N * k⁻¹

theorem scaledBall_translationError_linear {N : ℕ} (hN : 1 ≤ N) {k : ℝ}
    (hk : 0 < k) (z : Space N) :
    translationError (scaledBall N k) z ≤ scaledBallLinearConstant N k * ‖z‖ := by
  rw [scaledBall_eq_dilate hk, translationError_dilate hk]
  have h := mul_le_mul_of_nonneg_left (ballTrial_translationError_linear hN (k⁻¹ • z))
    (pow_pos hk N).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)] at h
  simpa only [scaledBallLinearConstant, mul_assoc] using h

def innerTrialMass (N : ℕ) : ℝ := (1 / 4 : ℝ) ^ N
def outerTrialMass (N : ℕ) : ℝ := (3 / 4 : ℝ) ^ N - (1 / 2 : ℝ) ^ N

theorem innerTrialMass_pos (N : ℕ) : 0 < innerTrialMass N := pow_pos (by norm_num) N

theorem outerTrialMass_pos {N : ℕ} (hN : 1 ≤ N) : 0 < outerTrialMass N :=
  sub_pos.mpr (pow_lt_pow_left₀ (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : N ≠ 0))

def interiorPerturbation (N : ℕ) : Profile N :=
  P2Mass.amplitude (1 / innerTrialMass N) (scaledBall N (1 / 4)) -
    P2Mass.amplitude (1 / outerTrialMass N) (scaledBall N (3 / 4) - scaledBall N (1 / 2))

def interiorPerturbationBound (N : ℕ) : ℝ := 1 / innerTrialMass N + 2 / outerTrialMass N

def interiorPerturbationLinearConstant (N : ℕ) : ℝ :=
  2 * (1 / innerTrialMass N) ^ 2 * scaledBallLinearConstant N (1 / 4) +
    2 * (1 / outerTrialMass N) ^ 2 *
      (2 * scaledBallLinearConstant N (3 / 4) + 2 * scaledBallLinearConstant N (1 / 2))

theorem interiorPerturbation_measurable (N : ℕ) : Measurable (interiorPerturbation N) :=
  (measurable_const.mul (scaledBall_measurable N (1 / 4))).sub
    (measurable_const.mul ((scaledBall_measurable N (3 / 4)).sub (scaledBall_measurable N (1 / 2))))

theorem interiorPerturbation_memLp (N : ℕ) (r : ℝ≥0∞) :
    MemLp (interiorPerturbation N) r (lebesgue N) :=
  ((scaledBall_memLp N (1 / 4) r).const_mul (1 / innerTrialMass N)).sub
    (((scaledBall_memLp N (3 / 4) r).sub (scaledBall_memLp N (1 / 2) r)).const_mul
      (1 / outerTrialMass N))

theorem interiorPerturbation_integrable (N : ℕ) : Integrable (interiorPerturbation N) (lebesgue N) :=
  memLp_one_iff_integrable.mp (interiorPerturbation_memLp N 1)

/-- Actual unit-mass interior pieces, not supplied moment constraints. -/
theorem interiorPerturbation_integral_zero {N : ℕ} (hN : 1 ≤ N) :
    (∫ x, interiorPerturbation N x ∂lebesgue N) = 0 := by
  unfold interiorPerturbation P2Mass.amplitude
  simp only [Pi.sub_apply]
  have hi : Integrable (fun x : Space N => 1 / innerTrialMass N * scaledBall N (1 / 4) x)
      (lebesgue N) := (scaledBall_integrable N (1 / 4)).const_mul _
  have ho : Integrable (fun x : Space N => 1 / outerTrialMass N *
      (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)) (lebesgue N) :=
    ((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul _
  rw [integral_sub hi ho,
    integral_const_mul, integral_const_mul,
    integral_sub (scaledBall_integrable N (3 / 4)) (scaledBall_integrable N (1 / 2)),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)]
  change 1 / innerTrialMass N * innerTrialMass N - 1 / outerTrialMass N * outerTrialMass N = 0
  field_simp [(innerTrialMass_pos N).ne', (outerTrialMass_pos hN).ne']
  <;> ring

theorem interiorPerturbation_support {N : ℕ} {x : Space N}
    (hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖) : interiorPerturbation N x = 0 := by
  have hR := unitRadius_pos N
  have h1 : (1 / 4 : ℝ) * unitRadius N ≤ ‖x‖ := by linarith
  have h2 : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖ := by linarith
  simp only [interiorPerturbation, Pi.sub_apply, P2Mass.amplitude,
    scaledBall_zero_of_radius_le (1 / 4) h1, scaledBall_zero_of_radius_le (1 / 2) h2,
    scaledBall_zero_of_radius_le (3 / 4) hx, sub_zero, mul_zero]

theorem interiorPerturbationBound_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < interiorPerturbationBound N := by
  exact add_pos (div_pos zero_lt_one (innerTrialMass_pos N)) (div_pos (by norm_num) (outerTrialMass_pos hN))

theorem interiorPerturbation_abs_le {N : ℕ} (hN : 1 ≤ N) (x : Space N) :
    |interiorPerturbation N x| ≤ interiorPerturbationBound N := by
  have h1 := scaledBall_bounds N (1 / 4) x
  have h2 := scaledBall_bounds N (1 / 2) x
  have h3 := scaledBall_bounds N (3 / 4) x
  have ha : 0 < 1 / innerTrialMass N := div_pos zero_lt_one (innerTrialMass_pos N)
  have hb : 0 < 1 / outerTrialMass N := div_pos zero_lt_one (outerTrialMass_pos hN)
  have hd : |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| ≤ 2 := by
    have h : |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| ≤
        |scaledBall N (3 / 4) x| + |scaledBall N (1 / 2) x| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le (scaledBall N (3 / 4) x) (scaledBall N (1 / 2) x)
    rw [abs_of_nonneg h3.1, abs_of_nonneg h2.1] at h
    linarith
  have hs : |(1 / innerTrialMass N) * scaledBall N (1 / 4) x -
      (1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| ≤
      |(1 / innerTrialMass N) * scaledBall N (1 / 4) x| +
      |(1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| := by
    simpa only [Real.norm_eq_abs] using
      norm_sub_le ((1 / innerTrialMass N) * scaledBall N (1 / 4) x)
        ((1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x))
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_of_nonneg h1.1] at hs
  have hi := mul_le_mul_of_nonneg_left h1.2 ha.le
  have ho := mul_le_mul_of_nonneg_left hd hb.le
  change |(1 / innerTrialMass N) * scaledBall N (1 / 4) x -
    (1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| ≤ _
  dsimp only [interiorPerturbationBound]
  calc
    _ ≤ (1 / innerTrialMass N) * scaledBall N (1 / 4) x +
        (1 / outerTrialMass N) * |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| := hs
    _ ≤ (1 / innerTrialMass N) * 1 + (1 / outerTrialMass N) * 2 := add_le_add hi ho
    _ = _ := by ring

theorem interiorPerturbation_translationError_linear {N : ℕ} (hN : 1 ≤ N) (z : Space N) :
    translationError (interiorPerturbation N) z ≤ interiorPerturbationLinearConstant N * ‖z‖ := by
  let a := 1 / innerTrialMass N
  let b := 1 / outerTrialMass N
  have hsub := translationError_sub_le (scaledBall_memLp N (3 / 4) 2)
    (scaledBall_memLp N (1 / 2) 2) z
  have h3 := scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 3 / 4) z
  have h2 := scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 1 / 2) z
  have houter : translationError (scaledBall N (3 / 4) - scaledBall N (1 / 2)) z ≤
      (2 * scaledBallLinearConstant N (3 / 4) + 2 * scaledBallLinearConstant N (1 / 2)) * ‖z‖ := by
    linarith
  have hi := mul_le_mul_of_nonneg_left
    (scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 1 / 4) z) (sq_nonneg a)
  have ho := mul_le_mul_of_nonneg_left houter (sq_nonneg b)
  have h := translationError_sub_le ((scaledBall_memLp N (1 / 4) 2).const_mul a)
    (((scaledBall_memLp N (3 / 4) 2).sub (scaledBall_memLp N (1 / 2) 2)).const_mul b) z
  change translationError
      (P2Mass.amplitude a (scaledBall N (1 / 4)) -
        P2Mass.amplitude b (scaledBall N (3 / 4) - scaledBall N (1 / 2))) z ≤
      2 * translationError (P2Mass.amplitude a (scaledBall N (1 / 4))) z +
        2 * translationError (P2Mass.amplitude b
          (scaledBall N (3 / 4) - scaledBall N (1 / 2))) z at h
  rw [translationError_amplitude, translationError_amplitude] at h
  change translationError (interiorPerturbation N) z ≤ _ at h
  dsimp only [interiorPerturbationLinearConstant]
  dsimp only [a, b] at hi ho h
  nlinarith

def perturbedBall (N : ℕ) (t : ℝ) : Profile N :=
  ballTrial N + P2Mass.amplitude t (interiorPerturbation N)

def perturbedBallLinearConstant (N : ℕ) (t : ℝ) : ℝ :=
  2 * ballLayerConstant N + 2 * t ^ 2 * interiorPerturbationLinearConstant N

theorem perturbedBall_measurable (N : ℕ) (t : ℝ) : Measurable (perturbedBall N t) :=
  (ballTrial_measurable N).add (measurable_const.mul (interiorPerturbation_measurable N))

theorem perturbedBall_memLp (N : ℕ) (t : ℝ) (r : ℝ≥0∞) :
    MemLp (perturbedBall N t) r (lebesgue N) :=
  (ballTrial_memLp N r).add ((interiorPerturbation_memLp N r).const_mul t)

theorem perturbedBall_integrable (N : ℕ) (t : ℝ) : Integrable (perturbedBall N t) (lebesgue N) :=
  memLp_one_iff_integrable.mp (perturbedBall_memLp N t 1)

theorem perturbedBall_zero_outside {N : ℕ} (t : ℝ) {x : Space N}
    (hx : unitRadius N ≤ ‖x‖) : perturbedBall N t x = 0 := by
  have hR := unitRadius_pos N
  have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
  have hb : ballTrial N x = 0 := by
    have hn : x ∉ Metric.ball (0 : Space N) (unitRadius N) := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_notMem hn (fun _ : Space N => (1 : ℝ)))
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb, hh, mul_zero, add_zero]

theorem perturbedBall_translationError_linear {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (z : Space N) :
    translationError (perturbedBall N t) z ≤ perturbedBallLinearConstant N t * ‖z‖ := by
  have h := translationError_add_le (ballTrial_memLp N 2)
    ((interiorPerturbation_memLp N 2).const_mul t) z
  change translationError (ballTrial N + P2Mass.amplitude t (interiorPerturbation N)) z ≤
    2 * translationError (ballTrial N) z +
      2 * translationError (P2Mass.amplitude t (interiorPerturbation N)) z at h
  rw [translationError_amplitude] at h
  have hi := mul_le_mul_of_nonneg_left (interiorPerturbation_translationError_linear hN z) (sq_nonneg t)
  have hb := ballTrial_translationError_linear hN z
  change translationError (perturbedBall N t) z ≤ _ at h
  dsimp only [perturbedBallLinearConstant]
  nlinarith

theorem perturbedBall_bounds {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) (x : Space N) :
    0 ≤ perturbedBall N t x ∧ perturbedBall N t x ≤ 3 / 2 := by
  have hR := unitRadius_pos N
  by_cases hx : x ∈ volumeOneBall N
  · have hproduct : |t * interiorPerturbation N x| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (interiorPerturbation_abs_le hN x) (abs_nonneg t)).trans ht
    have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb]
    constructor <;> linarith [(abs_le.mp hproduct).1, (abs_le.mp hproduct).2]
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
    have hb : ballTrial N x = 0 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb, hh, mul_zero, add_zero, le_refl]
    norm_num

/-- Every concrete fixed perturbation, even signed, pays the actual full-real
Gamma expansion. The original legal trial later chooses one positive small t. -/
theorem perturbedBall_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Tendsto (fun alpha : ℝ =>
      (pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) -
        massL2 (perturbedBall N t)) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (perturbedBall N t))) :=
  fixedTrial_pairEnergy_first_order_tendsto hN (perturbedBall_measurable N t)
    (perturbedBall_memLp N t 2) (perturbedBall_integrable N t)
    (perturbedBall_translationError_linear hN t)

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroTrialRoot
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The concrete interior trial is legal in the original L2 intersection Lq domain

F040, original Section 6. The density perturbation has its actual positive
range on a proved scalar neighborhood. Its literal 1/p root is measurable,
bounded on the same finite ball and zero outside. Direct domination pays
all Lr memberships, without using a Banach Lm argument when 2/p<1. The
original p-th density, L2 moment, critical L2p moment and Gamma interaction
are identified with their actual density quantities. Neither admissibility
nor the density/root relation is supplied as a target premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def trialRoot (N : ℕ) (p t : ℝ) : Profile N :=
  absPow p⁻¹ (perturbedBall N t)

/-- The actual positive range is proved only on the ball; the density is
identically zero on its exterior. This distinction is needed for m<1. -/
theorem perturbedBall_positive_range {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2)
    {x : Space N} (hx : x ∈ volumeOneBall N) :
    1 / 2 ≤ perturbedBall N t x ∧ perturbedBall N t x ≤ 3 / 2 := by
  have hproduct : |t * interiorPerturbation N x| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (interiorPerturbation_abs_le hN x) (abs_nonneg t)).trans ht
  have hb : ballTrial N x = 1 := by
    simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb]
  constructor <;> linarith [(abs_le.mp hproduct).1, (abs_le.mp hproduct).2]

theorem perturbedBall_integral_one {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (∫ x, perturbedBall N t x ∂lebesgue N) = 1 := by
  change (∫ x, ballTrial N x + t * interiorPerturbation N x ∂lebesgue N) = 1
  rw [integral_add (ballTrial_integrable N) ((interiorPerturbation_integrable N).const_mul t),
    integral_const_mul, interiorPerturbation_integral_zero hN, mul_zero, add_zero]
  have h := scaledBall_integral hN (by norm_num : (0 : ℝ) < 1)
  simpa only [scaledBall, one_mul, ballTrial, one_pow] using h

theorem trialRoot_measurable (N : ℕ) (p t : ℝ) : Measurable (trialRoot N p t) :=
  ((measurable_abs.comp (perturbedBall_measurable N t)).pow_const p⁻¹)

/-- The explicit original root is controlled by a constant times the actual
finite-volume ball indicator. This pays Lr membership also for r<1. -/
theorem trialRoot_memLp {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) (r : ℝ≥0∞) :
    MemLp (trialRoot N p t) r (lebesgue N) := by
  let D : ℝ := (2 : ℝ) ^ p⁻¹
  have hD : 0 ≤ D := Real.rpow_nonneg (by norm_num) _
  apply ((ballTrial_memLp N r).const_mul D).mono'
    (trialRoot_measurable N p t).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ volumeOneBall N
  · have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    have hr := perturbedBall_bounds hN ht x
    have habs : |perturbedBall N t x| ≤ 2 := by rw [abs_of_nonneg hr.1]; linarith
    have hpow := Real.rpow_le_rpow (abs_nonneg (perturbedBall N t x)) habs (inv_pos.mpr hp).le
    simpa only [P2Mass.amplitude, trialRoot, absPow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _), hb, mul_one, D] using hpow
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hz := perturbedBall_zero_outside t hn
    have hb : ballTrial N x = 0 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [trialRoot, absPow, hz, abs_zero, Real.zero_rpow (inv_pos.mpr hp).ne',
      norm_zero, P2Mass.amplitude, hb, mul_zero, le_refl]

theorem trialRoot_admissible {params : Parameters} (hN : 1 ≤ params.N)
    (hp : 0 < params.p) {t : ℝ}
    (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    AdmissibleFunction params (trialRoot params.N params.p t) :=
  ⟨trialRoot_memLp hN hp ht 2, trialRoot_memLp hN hp ht (ENNReal.ofReal params.q)⟩

theorem trialRoot_nonnegative (N : ℕ) (p t : ℝ) (x : Space N) :
    0 ≤ trialRoot N p t x := Real.rpow_nonneg (abs_nonneg _) _

/-- The original p-th density is exactly the concrete positive perturbation. -/
theorem trialRoot_density {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    absPow (N := N) p (trialRoot N p t) = perturbedBall N t := by
  funext x
  have hnn := (perturbedBall_bounds hN ht x).1
  dsimp only [trialRoot, absPow]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
    ← Real.rpow_mul (abs_nonneg (perturbedBall N t x)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one, abs_of_nonneg hnn]

theorem trialRoot_nonzero {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    NonzeroAE (trialRoot N p t) := by
  intro hz
  have hrho : perturbedBall N t =ᵐ[lebesgue N] (0 : Profile N) := by
    filter_upwards [hz] with x hx
    have hd := congrFun (trialRoot_density hN hp ht) x
    change |trialRoot N p t x| ^ p = perturbedBall N t x at hd
    have hx0 : trialRoot N p t x = 0 := hx
    rw [hx0, abs_zero, Real.zero_rpow hp.ne'] at hd
    exact hd.symm
  have hzero : (∫ x, perturbedBall N t x ∂lebesgue N) = 0 := integral_eq_zero_of_ae hrho
  rw [perturbedBall_integral_one hN t] at hzero
  norm_num at hzero

theorem trialRoot_massL2 {N : ℕ} (p t : ℝ) :
    massL2 (trialRoot N p t) = localLq (2 / p) (perturbedBall N t) := by
  unfold massL2 localLq trialRoot absPow
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change abs (abs (perturbedBall N t x) ^ p⁻¹) ^ 2 = abs (perturbedBall N t x) ^ (2 / p)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
      ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (perturbedBall N t x))]
    congr 1
    ring

theorem trialRoot_critical_localLq {N : ℕ} {p t : ℝ} (hp : 0 < p) :
    localLq (2 * p) (trialRoot N p t) = massL2 (perturbedBall N t) := by
  unfold localLq massL2 trialRoot absPow
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change abs (abs (perturbedBall N t x) ^ p⁻¹) ^ (2 * p) = abs (perturbedBall N t x) ^ 2
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
      ← Real.rpow_mul (abs_nonneg (perturbedBall N t x))]
    have hexp : p⁻¹ * (2 * p) = (2 : ℝ) := by field_simp [hp.ne']
    rw [hexp, Real.rpow_two]

/-- The literal original Gamma interaction, after paid root admissibility,
is the actual signed-density pair quantity used by the fixed trial expansion. -/
theorem trialRoot_interaction {params : Parameters} (hparams : params.IsAdmissible)
    {t : ℝ} (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    interaction params (trialRoot params.N params.p t) =
      pairEnergy (rieszKernel params.N params.alpha)
        (perturbedBall params.N t) (perturbedBall params.N t) := by
  have hv := trialRoot_admissible hparams.1 hparams.p_pos ht
  have h := interaction_eq_pairEnergy hparams hv
  rw [trialRoot_density hparams.1 hparams.p_pos ht] at h
  exact h

/-- The concrete trial is transported by the already proved ORIGINAL
two-moment normalization and all-real own-P comparison. No constraint,
restoration or admissibility of this profile is supplied as a premise. -/
theorem trialRoot_normalized_comparison {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) {t : ℝ}
    (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    let v := normalizedProfile params (trialRoot params.N params.p t)
    AdmissibleFunction params v ∧ NonzeroAE v ∧ massL2 v = 1 ∧
      localLq params.q v = 1 ∧
      interaction params v ≤ interaction params (normalizedProfile params u) := by
  have hp := hu.isAdmissible
  have hv := trialRoot_admissible hp.1 hp.p_pos ht
  have hn := trialRoot_nonzero hp.1 hp.p_pos ht
  have hA := normalizedProfile_massL2 hp hv hn
  have hB := normalizedProfile_localLq hp hv hn
  have hnorm := normalizedProfile_admissible hp hv hn
  exact ⟨hnorm, normalizedProfile_nonzero hp hv hn, hA, hB,
    ground_normalized_interaction_ge hu hnorm hA hB⟩

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.NewtonRadial
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The first Newton integral-to-ODE consumer in G1

Claim TFC-F027, a supporting consumer of the existing all-dimensional Newton
proof, not the full TF-002 uniqueness theorem. The Gamma coefficient is exact.
The concrete one-dimensional representation in G1.2 has the stated flux
derivative and interior radial ODE. No initial-value uniqueness or shooting
conclusion is asserted. Equality of this representation with the original
N-dimensional convolution requires the separately proved spherical shell theorem.

Only pointwise density continuity at the interior point is used for the ODE.
No global density continuity, boundary reaction Lipschitz condition, or absence
of a compact-support jump is assumed. The flux function is continuous even
when the density jumps. The original-ground proofs of the stated radial
integrability hypotheses remain source obligations.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.NewtonRadial

/-- The explicit Gamma expression for the angular factor used in G1. A
surface-measure identification is not asserted merely by this definition. -/
def angularFactor (N : ℕ) : ℝ :=
  2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

theorem angularFactor_pos {N : ℕ} (hN : 3 ≤ N) : 0 < angularFactor N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (half_pos hNr))

/-- The literal source coefficient at alpha=2, with no arbitrary multiplier. -/
theorem rieszConstant_eq_newton {N : ℕ} (hN : 3 ≤ N) :
    rieszConstant N 2 = 1 / (((N : ℝ) - 2) * angularFactor N) := by
  have hNr : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hx : 0 < ((N : ℝ) - 2) / 2 := by linarith
  have hg : 0 < Real.Gamma (((N : ℝ) - 2) / 2) := Real.Gamma_pos_of_pos hx
  have hp : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have he : ((N : ℝ) - 2) / 2 + 1 = (N : ℝ) / 2 := by ring
  have hgamma : Real.Gamma ((N : ℝ) / 2) =
      (((N : ℝ) - 2) / 2) * Real.Gamma (((N : ℝ) - 2) / 2) := by
    simpa only [he] using Real.Gamma_add_one hx.ne'
  simp only [rieszConstant, angularFactor, Real.rpow_two]
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, pow_two, mul_one]
  rw [hgamma]
  field_simp [hp.ne', hg.ne', hx.ne', (sub_pos.mpr hNr).ne'] <;> ring

theorem rieszKernel_eq_newton {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    rieszKernel N 2 x = ‖x‖ ^ (2 - (N : ℝ)) /
      (((N : ℝ) - 2) * angularFactor N) := by
  rw [rieszKernel_eq_of_ne_zero N 2 hx, rieszConstant_eq_newton hN]
  ring

def radialMass (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s ^ ((N : ℝ) - 1) * rho s

def radialTail (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioi r, s * rho s

/-- The exact one-dimensional Newton representation G1.2. It is not defined
to be the original convolution; the angular/polar bridge remains separate. -/
def radialPotential (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r ^ (2 - (N : ℝ)) * radialMass N rho r + radialTail rho r) / ((N : ℝ) - 2)

def radialSlope (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  -radialMass N rho r * r ^ (1 - (N : ℝ))

private theorem intervalIntegrable_of_positive_tail {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable f volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
    (hf.mono_set Ioc_subset_Ioi_self)

/-- The flux is continuous across a density jump; this does not claim a
second derivative of the potential through that jump. -/
theorem radialMass_continuousAt {N : ℕ} {rho : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (radialMass N rho) r := by
  let g : ℝ → ℝ := (Ioi 0).indicator (fun s => s ^ ((N : ℝ) - 1) * rho s)
  have hg : Integrable g := hi.integrable_indicator measurableSet_Ioi
  apply (hg.continuous_primitive 0).continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  change (∫ s in (0 : ℝ)..t, s ^ ((N : ℝ) - 1) * rho s) = ∫ s in (0 : ℝ)..t, g s
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall (fun s hs => by
    have hs' : s ∈ Ioc (0 : ℝ) t := by simpa only [uIoc_of_le ht0.le] using hs
    have hs0 : s ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hs'.1
    simp only [g, indicator_of_mem hs0])

theorem radialSlope_continuousAt {N : ℕ} {rho : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (radialSlope N rho) r :=
  (radialMass_continuousAt hi hr).neg.mul
    (continuousAt_id.rpow_const (Or.inl hr.ne'))

theorem radialSlope_eq_quotient {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialSlope N rho r = -radialMass N rho r / r ^ ((N : ℝ) - 1) := by
  have he : 1 - (N : ℝ) = -((N : ℝ) - 1) := by ring
  rw [radialSlope, he, Real.rpow_neg hr.le, div_eq_mul_inv]

theorem radialMass_hasDerivAt {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialMass N rho) (r ^ ((N : ℝ) - 1) * rho r) r := by
  have hwmeas : Measurable (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) :=
    (measurable_id.pow measurable_const).mul hmeas
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_positive_tail hi hr)
    hwmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousAt_id.rpow_const (Or.inl hr.ne')).mul hcont)

theorem radialTail_hasDerivAt {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hi : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialTail rho) (-(r * rho r)) r := by
  have hm : Measurable (fun s : ℝ => s * rho s) := measurable_id.mul hmeas
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_positive_tail hi hr)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter (continuousAt_id.mul hcont)
  have hdt : HasDerivAt
      (fun t => (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s)
      (-(r * rho r)) r := by
    have hsub :=
      (hasDerivAt_const r (∫ s in Ioi (0 : ℝ), s * rho s)).sub hd
    change HasDerivAt
      (fun t => (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s)
      (0 - r * rho r) r at hsub
    simpa only [zero_sub] using hsub
  apply hdt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hid := intervalIntegral.integral_Ioi_sub_Ioi hi ht0.le
  change (∫ s in Ioi t, s * rho s) =
    (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s
  linarith only [hid]

/-- Actual differentiation of G1.2, including cancellation of the local
density terms. The derivative is the integrated source mass, not a premise. -/
theorem radialPotential_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialPotential N rho) (radialSlope N rho r) r := by
  have hNr : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have he : (2 - (N : ℝ)) - 1 = 1 - (N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (2 - (N : ℝ)))
      ((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 2 - (N : ℝ)) (Or.inl hr.ne')
  have hcancel : r ^ (2 - (N : ℝ)) * r ^ ((N : ℝ) - 1) = r := by
    rw [← Real.rpow_add hr]
    have he' : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    rw [he', Real.rpow_one]
  have hd := ((hp.mul (radialMass_hasDerivAt hmeas hmass hr hcont)).add
    (radialTail_hasDerivAt hmeas htail hr hcont)).div_const ((N : ℝ) - 2)
  apply hd.congr_deriv
  change (((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) * radialMass N rho r +
      r ^ (2 - (N : ℝ)) * (r ^ ((N : ℝ) - 1) * rho r) - r * rho r) / ((N : ℝ) - 2) =
    -radialMass N rho r * r ^ (1 - (N : ℝ))
  rw [← mul_assoc (r ^ (2 - (N : ℝ))), hcancel]
  field_simp [(sub_pos.mpr hNr).ne'] <;> ring

/-- The source's radial ODE G1.3 at an interior density-continuity point.
The density value at a compact-support jump is not used as an interior limit. -/
theorem radialSlope_hasDerivAt {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialSlope N rho)
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  have he : (1 - (N : ℝ)) - 1 = -(N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (1 - (N : ℝ)))
      ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 1 - (N : ℝ)) (Or.inl hr.ne')
  have hcancel : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr]
    have he' : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
    rw [he', Real.rpow_zero]
  have hcd : r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) = rho r := by
    calc
      _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * rho r := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hdiv : r ^ (1 - (N : ℝ)) / r = r ^ (-(N : ℝ)) := by
    calc
      _ = r ^ ((1 - (N : ℝ)) - 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub hr (1 - (N : ℝ)) 1).symm
      _ = _ := by rw [he]
  apply ((radialMass_hasDerivAt hmeas hmass hr hcont).neg.mul hp).congr_deriv
  change -(r ^ ((N : ℝ) - 1) * rho r) * r ^ (1 - (N : ℝ)) +
      (-radialMass N rho r) * ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) =
    -((N : ℝ) - 1) / r * (-radialMass N rho r * r ^ (1 - (N : ℝ))) - rho r
  calc
    _ = -(r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) +
        radialMass N rho r * ((1 - (N : ℝ)) * r ^ (-(N : ℝ)))) := by ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * r ^ (-(N : ℝ)) := by rw [hcd]; ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * (r ^ (1 - (N : ℝ)) / r) := by rw [hdiv]
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem radial_ode {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    deriv (radialSlope N rho) r + ((N : ℝ) - 1) / r * radialSlope N rho r + rho r = 0 := by
  rw [(radialSlope_hasDerivAt hmeas hmass hr hcont).deriv]
  ring

theorem radialPotential_deriv {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    deriv (radialPotential N rho) r = -radialMass N rho r / r ^ ((N : ℝ) - 1) := by
  rw [(radialPotential_hasDerivAt hN hmeas hmass htail hr hcont).deriv,
    radialSlope_eq_quotient hr]

end TfcTf000.NewtonRadial
end
end

end TF153Prior
