import Conjectures.Tfc.Tf039.AlphaZeroBallFinitePart
import Conjectures.Tfc.Tf039.AlphaZeroFixedTrialFirstOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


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

noncomputable section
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
