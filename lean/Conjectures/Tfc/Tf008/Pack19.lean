import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Integral
import Conjectures.Tfc.Tf008.Pack09
import Conjectures.Tfc.Tf008.Pack10
import Conjectures.Tfc.Tf008.Pack18

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# The actual cutoff pair and the original critical quadratic form

F040, original (6.1)-(6.2). The literal bare cutoff kernel is bounded when
delta>0; its mixed L1 product integrability is proved. Actual polar ball
integration gives its near mass omega*log(1/delta). Correlation Fubini and
the already proved translation-error identity give the exact renormalized
cutoff energy. Genuine DCT, paid by the trial's actual linear modulus,
then identifies its full-real right limit with the original criticalForm.
This supplies the cutoff/finite-part consumer needed for the concrete
positive pairing. No critical-form representation is a premise.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def criticalCutoffKernel (N : ℕ) (delta : ℝ) : Profile N :=
  {z : Space N | delta < ‖z‖}.indicator (fun z => ‖z‖ ^ (-(N : ℝ)))

def cutoffNearKernel (N : ℕ) (delta : ℝ) : Profile N :=
  {z : Space N | delta < ‖z‖}.indicator (criticalNearKernel N 0)

def cutoffNearTranslationIntegral {N : ℕ} (delta : ℝ) (rho : Profile N) : ℝ :=
  ∫ z, {z : Space N | delta < ‖z‖}.indicator
    (fun z => criticalNearKernel N 0 z * translationError rho z) z ∂lebesgue N

def renormalizedCutoffEnergy {N : ℕ} (delta : ℝ) (rho : Profile N) : ℝ :=
  firstCoefficient N * massL2 rho +
    (pairEnergy (criticalCutoffKernel N delta) rho rho -
      sphereCoefficient N * Real.log (1 / delta) * massL2 rho) / sphereCoefficient N

theorem criticalCutoffKernel_measurable (N : ℕ) (delta : ℝ) :
    Measurable (criticalCutoffKernel N delta) :=
  (measurable_norm.pow_const _).indicator (measurableSet_lt measurable_const measurable_norm)

theorem criticalCutoffKernel_even (N : ℕ) (delta : ℝ) (z : Space N) :
    criticalCutoffKernel N delta (-z) = criticalCutoffKernel N delta z := by
  by_cases hz : delta < ‖z‖ <;> simp [criticalCutoffKernel, norm_neg, hz]

theorem criticalCutoffKernel_abs_le {N : ℕ} {delta : ℝ} (hd : 0 < delta) (z : Space N) :
    ‖criticalCutoffKernel N delta z‖ ≤ delta ^ (-(N : ℝ)) := by
  by_cases hz : z ∈ {z : Space N | delta < ‖z‖}
  · have hn : delta < ‖z‖ := hz
    have hp := Real.rpow_le_rpow_of_nonpos hd hn.le (neg_nonpos.mpr (Nat.cast_nonneg N))
    simpa only [criticalCutoffKernel, indicator_of_mem hz, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)] using hp
  · simp only [criticalCutoffKernel, indicator_of_notMem hz, norm_zero]
    exact Real.rpow_nonneg hd.le _

/-- Actual bounded-kernel mixed L1 integrability, with no target finiteness
oracle. The product majorant is the literal product of two integrable norms. -/
theorem mixed_pairIntegrable_L1_bounded {N : ℕ} {K f g : Profile N} {C : ℝ}
    (hK : Measurable K) (hf : Measurable f) (hg : Measurable g)
    (hf1 : Integrable f (lebesgue N)) (hg1 : Integrable g (lebesgue N))
    (hbound : ∀ z, ‖K z‖ ≤ C) :
    Integrable (pairIntegrand K f g) ((lebesgue N).prod (lebesgue N)) := by
  have hmajor := (hf1.norm.mul_prod hg1.norm).const_mul C
  have hmeas : Measurable (pairIntegrand K f g) :=
    ((hf.comp measurable_fst).mul (hK.comp (measurable_fst.sub measurable_snd))).mul
      (hg.comp measurable_snd)
  apply hmajor.mono' hmeas.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖f z.1 * K (z.1 - z.2) * g z.2‖ ≤ C * (‖f z.1‖ * ‖g z.2‖)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖f z.1‖ * C * ‖g z.2‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound (z.1 - z.2)) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem cutoff_pair_integrable {N : ℕ} {delta : ℝ} (hd : 0 < delta)
    {f g : Profile N} (hf : Measurable f) (hg : Measurable g)
    (hf1 : Integrable f (lebesgue N)) (hg1 : Integrable g (lebesgue N)) :
    Integrable (pairIntegrand (criticalCutoffKernel N delta) f g)
      ((lebesgue N).prod (lebesgue N)) :=
  mixed_pairIntegrable_L1_bounded (criticalCutoffKernel_measurable N delta) hf hg hf1 hg1
    (criticalCutoffKernel_abs_le hd)

theorem cutoffNearKernel_eq_ballCutoff (N : ℕ) (delta : ℝ) :
    cutoffNearKernel N delta = cutoffBallIntegrand N 1 delta (0 : Space N) := by
  funext z
  by_cases hd : delta < ‖z‖ <;> by_cases hB : ‖z‖ < 1 <;>
    simp [cutoffNearKernel, criticalNearKernel, cutoffBallIntegrand,
      Metric.mem_ball, dist_zero_right, zero_sub, norm_neg, hd, hB]

theorem cutoffNearKernel_integrable {N : ℕ} {delta : ℝ} (hd : 0 < delta) :
    Integrable (cutoffNearKernel N delta) (lebesgue N) := by
  rw [cutoffNearKernel_eq_ballCutoff]
  exact cutoffBallIntegrand_integrable hd 0

theorem cutoffNearKernel_integral {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hd1 : delta < 1) :
    (∫ z, cutoffNearKernel N delta z ∂lebesgue N) = sphereCoefficient N * Real.log (1 / delta) := by
  rw [cutoffNearKernel_eq_ballCutoff]
  change cutoffBallIntegral N 1 delta 0 = _
  have hx : ‖(0 : Space N)‖ < (1 : ℝ) := by simp only [norm_zero]; norm_num
  have hclear : delta < 1 - ‖(0 : Space N)‖ := by simpa only [norm_zero, sub_zero] using hd1
  rw [cutoffBallIntegral_exact hN (by norm_num : (0 : ℝ) < 1) hd hx hclear]
  simp only [one_pow, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
    Real.log_one, zero_div, zero_sub, one_div, Real.log_inv]

theorem criticalCutoffKernel_split {N : ℕ} {delta : ℝ} (hd1 : delta < 1) :
    criticalCutoffKernel N delta = cutoffNearKernel N delta + criticalFarKernel N 0 := by
  funext z
  by_cases hB : ‖z‖ < 1
  · by_cases hd : delta < ‖z‖ <;>
      simp [criticalCutoffKernel, cutoffNearKernel, criticalNearKernel, criticalFarKernel,
        Metric.mem_ball, dist_zero_right, hB, hd]
  · have hd : delta < ‖z‖ := hd1.trans_le (le_of_not_gt hB)
    simp [criticalCutoffKernel, cutoffNearKernel, criticalNearKernel, criticalFarKernel,
      Metric.mem_ball, dist_zero_right, hB, hd]

theorem cutoffNear_product_eq_indicator {N : ℕ} (delta : ℝ) (rho : Profile N) :
    (fun z => cutoffNearKernel N delta z * translationError rho z) =
      {z : Space N | delta < ‖z‖}.indicator
        (fun z => criticalNearKernel N 0 z * translationError rho z) := by
  funext z
  by_cases hz : z ∈ {z : Space N | delta < ‖z‖}
  · simp only [cutoffNearKernel, indicator_of_mem hz]
  · simp only [cutoffNearKernel, indicator_of_notMem hz, zero_mul]

theorem cutoffNear_translation_integrable {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    {C : ℝ} (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) (delta : ℝ) :
    Integrable (fun z => {z : Space N | delta < ‖z‖}.indicator
      (fun z => criticalNearKernel N 0 z * translationError rho z) z) (lebesgue N) :=
  (fixedTrial_zero_near_integrable hN hrho h2 hlinear).indicator
    (measurableSet_lt measurable_const measurable_norm)

/-- Genuine full-real positive-cutoff DCT; the actual modulus pays the
singular bound, rather than assuming the finite near energy or its limit. -/
theorem cutoffNearTranslationIntegral_tendsto {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    {C : ℝ} (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun delta : ℝ => cutoffNearTranslationIntegral delta rho) (𝓝[>] (0 : ℝ))
      (𝓝 (nearTranslationIntegral 0 rho)) := by
  let f : Profile N := fun z => criticalNearKernel N 0 z * translationError rho z
  have hI : Integrable f (lebesgue N) := fixedTrial_zero_near_integrable hN hrho h2 hlinear
  have hm : Measurable f :=
    ((measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball).mul
      (translationError_measurable_of_measurable hrho h2)
  have hmeas : ∀ᶠ delta in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      ({z : Space N | delta < ‖z‖}.indicator f) (lebesgue N) :=
    Eventually.of_forall fun delta =>
      (hm.indicator (measurableSet_lt measurable_const measurable_norm)).aestronglyMeasurable
  have hbound : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖{z : Space N | delta < ‖z‖}.indicator f z‖ ≤ f z := by
    apply Eventually.of_forall
    intro delta
    exact Eventually.of_forall fun z => by
      have hf : 0 ≤ f z := criticalNearIntegrand_nonneg 0 rho z
      by_cases hz : z ∈ {z : Space N | delta < ‖z‖}
      · simp only [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg hf, le_refl]
      · simpa only [indicator_of_notMem hz, norm_zero] using hf
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun delta : ℝ => {z : Space N | delta < ‖z‖}.indicator f z)
      (𝓝[>] (0 : ℝ)) (𝓝 (f z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z = 0
    · subst z
      have he := translationError_eq h2 (0 : Space N)
      rw [correlation_zero] at he
      have hzero : translationError rho (0 : Space N) = 0 := by linarith
      have hf0 : f 0 = 0 := by simp only [f, hzero, mul_zero]
      simp only [hf0]
      have hfun : (fun delta : ℝ => {z : Space N | delta < ‖z‖}.indicator f (0 : Space N)) =
          fun _delta : ℝ => (0 : ℝ) := by
        funext delta
        by_cases h : (0 : Space N) ∈ {z : Space N | delta < ‖z‖}
        · simp only [indicator_of_mem h, hf0]
        · simp only [indicator_of_notMem h]
      rw [hfun]
      exact tendsto_const_nhds
    · have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < ‖z‖ :=
        (gt_mem_nhds (norm_pos_iff.mpr hz)).filter_mono nhdsWithin_le_nhds
      apply (tendsto_const_nhds : Tendsto (fun _delta : ℝ => f z)
        (𝓝[>] (0 : ℝ)) (𝓝 (f z))).congr'
      filter_upwards [hsmall] with delta hd
      have h : z ∈ {z : Space N | delta < ‖z‖} := hd
      simp only [indicator_of_mem h]
  exact tendsto_integral_filter_of_dominated_convergence f hmeas hbound hI hpoint

theorem renormalizedCutoffEnergy_identity {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hd1 : delta < 1) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    (h1 : Integrable rho (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    renormalizedCutoffEnergy delta rho =
      firstCoefficient N * massL2 rho - cutoffNearTranslationIntegral delta rho / (2 * sphereCoefficient N) +
        farCorrelationIntegral 0 rho / sphereCoefficient N := by
  have hK := cutoffNearKernel_integrable (N := N) hd
  have hnear := weighted_correlation_integrable (pairIntegrable_L2_L1 h2 hK)
  have hfar := weighted_correlation_integrable
    (pairIntegrable_L1_bounded h1 (criticalFarKernel_measurable N 0) zero_le_one
      (criticalFarKernel_abs_le_one (Nat.cast_nonneg N)))
  have hE := cutoffNear_translation_integrable hN hrho h2 hlinear delta
  have hraw : (∫ z, cutoffNearKernel N delta z * correlation rho z ∂lebesgue N) =
      sphereCoefficient N * Real.log (1 / delta) * massL2 rho - cutoffNearTranslationIntegral delta rho / 2 := by
    calc
      _ = ∫ z, massL2 rho * cutoffNearKernel N delta z -
          ({z : Space N | delta < ‖z‖}.indicator
            (fun z => criticalNearKernel N 0 z * translationError rho z) z) / 2 ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change cutoffNearKernel N delta z * correlation rho z =
            massL2 rho * cutoffNearKernel N delta z -
              ({z : Space N | delta < ‖z‖}.indicator
                (fun z => criticalNearKernel N 0 z * translationError rho z) z) / 2
          have he := congrFun (cutoffNear_product_eq_indicator delta rho) z
          change cutoffNearKernel N delta z * translationError rho z =
            {z : Space N | delta < ‖z‖}.indicator
              (fun z => criticalNearKernel N 0 z * translationError rho z) z at he
          rw [← he, correlation_eq_error h2 z]
          ring
      _ = _ := by
        rw [integral_sub (hK.const_mul (massL2 rho)) (hE.div_const 2),
          integral_const_mul, integral_div, cutoffNearKernel_integral hN hd hd1]
        dsimp only [cutoffNearTranslationIntegral]
        ring
  have hpair : pairEnergy (criticalCutoffKernel N delta) rho rho =
      (∫ z, cutoffNearKernel N delta z * correlation rho z ∂lebesgue N) + farCorrelationIntegral 0 rho := by
    rw [pairEnergy_eq_correlation (cutoff_pair_integrable hd hrho hrho h1 h1)]
    change _ = (∫ z, cutoffNearKernel N delta z * correlation rho z ∂lebesgue N) +
      (∫ z, criticalFarKernel N 0 z * correlation rho z ∂lebesgue N)
    rw [← integral_add hnear hfar]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change criticalCutoffKernel N delta z * correlation rho z =
        cutoffNearKernel N delta z * correlation rho z + criticalFarKernel N 0 z * correlation rho z
      rw [congrFun (criticalCutoffKernel_split hd1) z]
      simp only [Pi.add_apply]
      ring
  dsimp only [renormalizedCutoffEnergy]
  rw [hpair, hraw]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

/-- The actual renormalized cutoff double integrals have the original
criticalForm as their genuine full-real right limit. -/
theorem renormalizedCutoffEnergy_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    (h1 : Integrable rho (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun delta : ℝ => renormalizedCutoffEnergy delta rho) (𝓝[>] (0 : ℝ))
      (𝓝 (criticalForm rho)) := by
  have hn := cutoffNearTranslationIntegral_tendsto hN hrho h2 hlinear
  have hlim := ((tendsto_const_nhds : Tendsto (fun _delta : ℝ => firstCoefficient N * massL2 rho)
    (𝓝[>] (0 : ℝ)) (𝓝 (firstCoefficient N * massL2 rho))).sub
      (hn.div_const (2 * sphereCoefficient N))).add_const (farCorrelationIntegral 0 rho / sphereCoefficient N)
  change Tendsto (fun delta : ℝ => firstCoefficient N * massL2 rho -
    cutoffNearTranslationIntegral delta rho / (2 * sphereCoefficient N) +
      farCorrelationIntegral 0 rho / sphereCoefficient N) (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm rho)) at hlim
  apply hlim.congr'
  have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < 1 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hd1
  exact (renormalizedCutoffEnergy_identity hN hd hd1 hrho h2 h1 hlinear).symm

end TfcTf000.AlphaZero
end S01

section S02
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
    0 < interiorPerturbationBound N :=
  (add_pos (div_pos zero_lt_one (innerTrialMass_pos N)) (div_pos (by norm_num) (outerTrialMass_pos hN)))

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
end S02

section S03
/-!
# Every original radial Newton ground potential strictly decreases

F027 / G1. The actual positive center density limit gives positive integrated
mass at a small radius. Nonnegative density makes the mass monotone, hence
positive at every positive radius. The already proved actual derivative is
therefore negative. Continuity and the scalar mean value theorem give strict
decrease on all nonnegative radii, including through the compact density jump.
No positive mass, strict derivative sign or monotonic potential is assumed.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonMonotonicity

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonCenterSecond

/-- Nonnegative actual source density makes the integrated mass monotone. -/
theorem radialMass_mono_of_nonneg {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    radialMass N rho a ≤ radialMass N rho b := by
  have hb : 0 < b := ha.trans_le hab
  have hnn : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) b),
      0 ≤ s ^ ((N : ℝ) - 1) * rho s := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun s hs =>
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (hpos s hs.1))
  have hsub : Ioc (0 : ℝ) a ⊆ Ioc (0 : ℝ) b := fun s hs => ⟨hs.1, hs.2.trans hab⟩
  simp only [radialMass, intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_of_le hb.le]
  exact setIntegral_mono_set (hmass.mono_set Ioc_subset_Ioi_self) hnn
    (Eventually.of_forall fun s hs => hsub hs)

/-- The original ground data pay positive mass at EVERY positive radius;
the positivity premise is not smuggled into the Newton derivative consumer. -/
theorem ground_radialMass_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) {r : ℝ} (hr : 0 < r) :
    0 < radialMass params.N (fun s => |w.radial s| ^ params.p) r := by
  have hm := solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w
  obtain ⟨L, hL, hlim⟩ := TfcTf000.OriginalPositiveInverse.ground_radial_density_origin w hu
  have hNr : (0 : ℝ) < params.N := by exact_mod_cast (by omega : 0 < params.N)
  have hmean := radialMass_scaled_tendsto_origin (by omega : 1 ≤ params.N) hm hlim
  have hpmean : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t / t ^ params.N :=
    hmean.eventually (Ioi_mem_nhds (div_pos hL hNr))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < r ∧
      0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t / t ^ params.N := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds, hpmean] with t ht htr hp
    exact ⟨mem_Ioi.mp ht, htr, hp⟩
  obtain ⟨t, ht, htr, hp⟩ := hsmall.exists
  have hmt : 0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t := by
    have hh := (lt_div_iff₀ (pow_pos ht params.N)).mp hp
    simpa only [zero_mul] using hh
  exact hmt.trans_le (radialMass_mono_of_nonneg hm
    (fun s _ => Real.rpow_nonneg (abs_nonneg (w.radial s)) params.p) ht htr.le)

/-- The literal original potential derivative is strictly negative at every
positive radius, including a support interface. -/
theorem ground_potential_deriv_neg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ => potential params u (t • theta.1)) r < 0 := by
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (ground_radialMass_pos hu hN w hr))
    (Real.rpow_pos_of_pos hr _)

/-- The source strict decrease is a consequence on ALL nonnegative radii,
not an extra radial-potential condition in an ODE class. -/
theorem ground_potential_strictAntiOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    StrictAntiOn (fun t : ℝ => potential params u (t • theta.1)) (Ici (0 : ℝ)) := by
  have hray : Continuous (fun t : ℝ => t • theta.1) := by fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ))
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousOn
  intro r hr
  have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
  exact ground_potential_deriv_neg hu hN ha w theta hr0

/-- The center height exceeds every positive-radius value of the ACTUAL
original Newton potential, in particular its eventual compact boundary level. -/
theorem ground_potential_center_gt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) : potential params u (r • theta.1) < potential params u 0 := by
  simpa only [zero_smul] using (ground_potential_strictAntiOn hu hN ha w theta)
    (by change (0 : ℝ) ≤ 0; exact le_rfl) hr.le hr

end TfcTf000.NewtonMonotonicity
end S03

section S04
/-!
# Actual original convolution gradients at the energy boundary

F044 / TF006. The signed L1 row, genuine Frechet derivative and actual
unit-mass Poisson row precede the norm inequality. The original consumer
discharges every density and auxiliary-order hypothesis and gives an
actual finite height majorant for the weighted gradient-square sum.
No joint space-height integrability or finite energy is asserted yet.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem rieszExtension_spatial_gradient_energy_bound {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu : nu ≤ alpha) (hnu1 : nu < 1)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N))
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y) x‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * (∫ z, ‖rho z‖ ∂lebesgue N) +
        energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hs : 0 < (1 - nu) / 2 := by linarith
  have hrow := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hPk : Integrable (fun z : Space N => poissonKernel N ((1 - nu) / 2) (x - z) y)
      (lebesgue N) := (poissonKernel_integrable N hs hy).comp_sub_left x
  have hA := hrho.norm.const_mul (rieszConstant N alpha * ((N : ℝ) - alpha))
  have hB := hPk.const_mul (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1))
  rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
  calc
    _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
        (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
          poissonKernel N ((1 - nu) / 2) (x - z) y ∂lebesgue N := by
      apply integral_mono_ae hrow.norm (hA.add hB)
      apply Eventually.of_forall
      intro z
      change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤
        rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
          (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
            poissonKernel N ((1 - nu) / 2) (x - z) y
      rw [norm_smul]
      have hcoef : 0 ≤ energyKernelPoissonCoefficient N alpha nu :=
        (energyKernelPoissonCoefficient_pos ha haN hnu1).le
      have hprod : 0 ≤ energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
          poissonKernel N ((1 - nu) / 2) (x - z) y :=
        mul_nonneg (mul_nonneg hcoef (Real.rpow_nonneg hy.le _))
          (poissonKernel_pos N hs (x - z) hy).le
      calc
        _ ≤ ‖rho z‖ * (rieszConstant N alpha * ((N : ℝ) - alpha) +
            energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) :=
          mul_le_mul_of_nonneg_left
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans
              (rieszGradientEnvelope_poisson_bound ha haN hnu hnu1 (x - z) hy))
            (norm_nonneg _)
        _ = rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
            (energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) * ‖rho z‖ := by ring
        _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
            (energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) * C :=
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC z) hprod))
        _ = _ := by ring
    _ = (∫ z, rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ ∂lebesgue N) +
        (∫ z, (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
          poissonKernel N ((1 - nu) / 2) (x - z) y ∂lebesgue N) := by
      simpa only [Pi.add_apply] using integral_add hA hB
    _ = _ := by
      rw [integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self (fun z : Space N => poissonKernel N ((1 - nu) / 2) z y)
          (lebesgue N) x,
        poissonKernel_integral N hs hy, mul_one]

/-- The auxiliary order and both density hypotheses are derived for every original ground. -/
theorem ground_rieszExtension_spatial_gradient_energy_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      ‖fderiv ℝ (fun z : Space params.N =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ≤
        C * (1 + y ^ (energyNearExponent params.alpha - 1)) := by
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have ha2 : params.alpha < 2 := hp.2.2.1
  have hnu := energyNearExponent_bounds ha ha2
  obtain ⟨K, hK, hKbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  let A : ℝ := rieszConstant params.N params.alpha * ((params.N : ℝ) - params.alpha) *
    (∫ z, ‖plasmaDensity (params := params) w z‖ ∂lebesgue params.N)
  let B : ℝ := energyKernelPoissonCoefficient params.N params.alpha
    (energyNearExponent params.alpha) * K
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (integral_nonneg fun _ => norm_nonneg _)
  have hB : 0 ≤ B :=
    mul_nonneg (energyKernelPoissonCoefficient_pos ha haN hnu.2.2.2).le hK
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro x y hy
  have h := rieszExtension_spatial_gradient_energy_bound ha haN hnu.2.2.1.le hnu.2.2.2
    (plasmaDensity_integrable w hu hp.p_eq_two) hKbound x hy
  change ‖fderiv ℝ (fun z : Space params.N =>
    rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ≤
      (A + B) * (1 + y ^ (energyNearExponent params.alpha - 1))
  calc
    _ ≤ A + B * y ^ (energyNearExponent params.alpha - 1) := h
    _ ≤ _ := by nlinarith [mul_nonneg hA (Real.rpow_nonneg hy.le (energyNearExponent params.alpha - 1))]

/-- An actual finite height majorant for the two original weighted gradient squares.
Joint spatial-height measurability and the spatial far tail are separate later obligations. -/
theorem ground_weighted_gradient_near_majorant {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioc 0 1) ∧
      (∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ b y) ∧
      ∀ x : Space params.N, ∀ y ∈ Ioc (0 : ℝ) 1,
        y ^ (1 - params.alpha) *
          (‖fderiv ℝ (fun z : Space params.N =>
              rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ^ 2 +
            ‖deriv (fun t : ℝ =>
              rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ^ 2) ≤ b y := by
  obtain ⟨C, hC, hCbound⟩ := ground_rieszExtension_spatial_gradient_energy_bound hp w hu
  obtain ⟨D, hD, hDbound⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  have ha := hp.isAdmissible.alpha_pos
  have ha2 : params.alpha < 2 := hp.2.2.1
  have hI := energyNear_square_weights_integrable ha ha2
  let b : ℝ → ℝ := fun y =>
    C ^ 2 * (y ^ (1 - params.alpha) * (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
    D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
  refine ⟨b, ?_, ?_, ?_⟩
  · convert (hI.1.const_mul (C ^ 2)).add (hI.2.const_mul (D ^ 2)) using 1 <;> rfl
  · intro y hy
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    change 0 ≤ C ^ 2 * (y ^ (1 - params.alpha) *
      (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
        D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
    exact add_nonneg
      (mul_nonneg (sq_nonneg C) (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)))
      (mul_nonneg (sq_nonneg D) (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)))
  · intro x y hy
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    have hg := hCbound x y hypos
    have hh := hDbound x y hypos
    have hgsq : ‖fderiv ℝ (fun z : Space params.N =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ^ 2 ≤
        (C * (1 + y ^ (energyNearExponent params.alpha - 1))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hhsq : ‖deriv (fun t : ℝ =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ^ 2 ≤
        (D * y ^ (params.alpha - 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    have h := mul_le_mul_of_nonneg_left (add_le_add hgsq hhsq)
      (Real.rpow_nonneg hypos.le (1 - params.alpha))
    change _ ≤ C ^ 2 * (y ^ (1 - params.alpha) *
      (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
        D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
    exact h.trans_eq (by ring)

end TfcTf000.P2Fractional
end S04
