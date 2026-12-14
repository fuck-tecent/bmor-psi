import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Bounded
import Conjectures.Tfc.Tf008.Pack04
import Conjectures.Tfc.Tf008.Pack12
import Conjectures.Tfc.Tf008.Pack15

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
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
end S01

section S02
/-!
# The original Newton mass coefficient at infinity

F027 / G1.4. The remaining weighted mass controls the scaled Newton tail.
The exact original density mass and the already proved angular measure fix
the coefficient. All original strict admissible p regimes and N>=3, alpha=2
are retained. No asymptotic profile, prescribed mass, or compact support is
an input to the original consumers. Full uniqueness remains separate.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation

/-- The source coefficient ell=M/((N-2)*omega), with the actual density mass. -/
def tailCoefficient (params : Parameters) (u : Profile params.N) : ℝ :=
  (∫ y, absPow params.p u y ∂lebesgue params.N) /
    (((params.N : ℝ) - 2) * angularFactor params.N)

/-- Weighted L1 mass supplies the genuine increasing-radius mass limit. -/
theorem radialMass_tendsto_total {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (radialMass N rho) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  exact intervalIntegral_tendsto_integral_Ioi 0 hmass tendsto_id

private theorem scaled_tail_bounds {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) {r : ℝ} (hr : 0 < r) :
    0 ≤ r ^ ((N : ℝ) - 2) * radialTail rho r ∧
      r ^ ((N : ℝ) - 2) * radialTail rho r ≤
        ∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hnn : 0 ≤ radialTail rho r := setIntegral_nonneg measurableSet_Ioi
    (fun s hs => mul_nonneg (lt_trans hr hs).le (hpos s (lt_trans hr hs)))
  refine ⟨mul_nonneg (Real.rpow_nonneg hr.le _) hnn, ?_⟩
  rw [radialTail, ← integral_const_mul]
  apply setIntegral_mono_on ((htail.mono_set hsub).const_mul _) (hmass.mono_set hsub)
    measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := lt_trans hr hs
  have hp : r ^ ((N : ℝ) - 2) ≤ s ^ ((N : ℝ) - 2) :=
    Real.rpow_le_rpow hr.le hs.le (sub_nonneg.mpr hNr)
  have he : ((N : ℝ) - 2) + 1 = (N : ℝ) - 1 := by ring
  have hpow : s ^ ((N : ℝ) - 2) * s = s ^ ((N : ℝ) - 1) := by
    calc
      _ = s ^ ((N : ℝ) - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs0, he]
  calc
    _ ≤ s ^ ((N : ℝ) - 2) * (s * rho s) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg hs0.le (hpos s hs0))
    _ = _ := by rw [← mul_assoc, hpow]

/-- The tail remainder is bounded by a genuinely integrable remaining mass. -/
theorem radialTail_scaled_tendsto_zero {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialTail rho r) atTop (𝓝 0) := by
  have hb : ∀ᶠ r : ℝ in atTop,
      0 ≤ r ^ ((N : ℝ) - 2) * radialTail rho r ∧
        r ^ ((N : ℝ) - 2) * radialTail rho r ≤
          ∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact scaled_tail_bounds hN hmass htail hpos hr
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
    (tendsto_integral_Ioi_zero (f := fun s => s ^ ((N : ℝ) - 1) * rho s) tendsto_id)

private theorem scaled_radialPotential_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    r ^ ((N : ℝ) - 2) * radialPotential N rho r =
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by
  have he : ((N : ℝ) - 2) + (2 - (N : ℝ)) = 0 := by ring
  have hp : r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, he, Real.rpow_zero]
  rw [radialPotential]
  calc
    _ = ((r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ))) * radialMass N rho r +
        r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by ring
    _ = _ := by rw [hp, one_mul]

/-- G1.4 for the actual Newton integral, with its exact total-mass coefficient. -/
theorem radialPotential_scaled_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialPotential N rho r) atTop
      (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
  have hlim : Tendsto (fun r =>
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2))
      atTop (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
    simpa only [add_zero] using
      ((radialMass_tendsto_total hmass).add
        (radialTail_scaled_tendsto_zero hN hmass htail hpos)).div_const ((N : ℝ) - 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaled_radialPotential_eq hr).symm

private theorem scaled_radialSlope_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    -r ^ ((N : ℝ) - 1) * radialSlope N rho r = radialMass N rho r := by
  have he : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
  have hp : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, he, Real.rpow_zero]
  rw [radialSlope]
  calc
    _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * radialMass N rho r := by ring
    _ = _ := by rw [hp, one_mul]

/-- The actual potential derivative, rather than an assumed radial slope, has the mass limit. -/
theorem radialPotential_flux_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => -r ^ ((N : ℝ) - 1) * deriv (radialPotential N rho) r) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  apply (radialMass_tendsto_total hmass).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(radialPotential_hasDerivAt_of_mass hN hmass hr).deriv, scaled_radialSlope_eq hr]

/-- The actual original density inputs also pay the first moment at the origin. -/
theorem solution_radialTail_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    IntegrableOn (fun s => s * (|w.radial s| ^ params.p)) (Ioi (0 : ℝ)) := by
  have hrep : absPow params.p u =ᵐ[lebesgue params.N]
      (fun y => |w.radial ‖y‖| ^ params.p) := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, hy]
  have hrho : Integrable (fun y : Space params.N => |w.radial ‖y‖| ^ params.p)
      (lebesgue params.N) := (hu.density_integrable hp).congr hrep
  obtain ⟨R, hR, K, hK, hb⟩ := hu.density_locally_bounded hp 0
  have hlocal : ∃ R > 0, ∃ K ≥ 0, ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball (0 : Space params.N) R → ‖|w.radial ‖y‖| ^ params.p‖ ≤ K := by
    refine ⟨R, hR, K, hK, ?_⟩
    filter_upwards [hb, hrep] with y hy hyeq hball
    rw [← hyeq]
    exact hy hball
  exact firstMoment_integrable (rho := fun s => |w.radial s| ^ params.p) hN hrho hlocal

/-- The radial total mass is the actual spatial mass divided by the proved angular measure. -/
theorem solution_radial_totalMass_eq {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p)) =
      (∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N := by
  let rho : ℝ → ℝ := fun s => |w.radial s| ^ params.p
  have hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖ := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, rho, hy]
  have hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N) :=
    (hu.density_integrable hp).congr hrep
  have hcast : ((params.N - 1 : ℕ) : ℝ) = (params.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  have hmass : (∫ y, absPow params.p u y ∂lebesgue params.N) =
      angularFactor params.N *
        (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * rho s) := by
    rw [integral_congr_ae hrep, integral_eq_polar (by omega : 1 ≤ params.N) hrho,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hn : ∀ η : UnitSphere params.N, ‖s • η.1‖ = s :=
      fun η => norm_positive_smul_sphere η (mem_Ioi.mp hs)
    simp only [hn, integral_const, smul_eq_mul, angularMeasure_mass hN]
    rw [← Real.rpow_natCast, hcast]
    ring
  rw [hmass]
  dsimp only [rho]
  field_simp [(angularFactor_pos hN).ne']

/-- The exact source coefficient is positive for every original solution. -/
theorem solution_tailCoefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N) :
    0 < tailCoefficient params u := by
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  exact div_pos (hu.density_integral_pos hp)
    (mul_pos (sub_pos.mpr hNr) (angularFactor_pos hN))

/-- G1.4 for the literal original Gamma potential, with no assumed tail or mass value. -/
theorem solution_potential_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    Tendsto (fun r => r ^ ((params.N : ℝ) - 2) * potential params u (r • θ.1))
      atTop (𝓝 (tailCoefficient params u)) := by
  have hlim := radialPotential_scaled_tendsto hN
    (solution_radialMass_integrable hu hp hN w) (solution_radialTail_integrable hu hp hN w)
    (fun s _ => Real.rpow_nonneg (abs_nonneg (w.radial s)) params.p)
  have hvalue :
      (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p)) /
        ((params.N : ℝ) - 2) = tailCoefficient params u := by
    rw [solution_radial_totalMass_eq hu hp hN w]
    simp only [tailCoefficient, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hx : r • θ.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere θ hr]
    exact hr)
  rw [solution_potential_eq_newton hu hp hN ha w hx, norm_positive_smul_sphere θ hr]

/-- The actual original derivative has the same normalized total-mass flux limit. -/
theorem solution_potential_flux_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    Tendsto (fun r => -r ^ ((params.N : ℝ) - 1) *
      deriv (fun t => potential params u (t • θ.1)) r) atTop
      (𝓝 ((∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N)) := by
  have hlim := radialMass_tendsto_total (solution_radialMass_integrable hu hp hN w)
  rw [solution_radial_totalMass_eq hu hp hN w] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(solution_potential_hasDerivAt hu hp hN ha w θ hr).deriv, scaled_radialSlope_eq hr]

/-- The original own-P ground states consume the exact positive tail coefficient. -/
theorem ground_potential_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    0 < tailCoefficient params u ∧
      Tendsto (fun r => r ^ ((params.N : ℝ) - 2) * potential params u (r • θ.1))
        atTop (𝓝 (tailCoefficient params u)) :=
  ⟨solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN,
    solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w θ⟩

end TfcTf000.NewtonTail
end S02

section S03
/-!
# Original unnormalized compact plasma density

F044 / TF006 consumer Steps 1--3. This density is the square of the actual
continuous canonical original representative. It is NOT the mass-normalized
P2Mass density. Every norm, compactness, finite row and positive mass property
is derived from the original ground and its permitted weak radial witness.
-/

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

/-- Positivity and the true radial comparison produce a GLOBAL potential bound. -/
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
end S03
