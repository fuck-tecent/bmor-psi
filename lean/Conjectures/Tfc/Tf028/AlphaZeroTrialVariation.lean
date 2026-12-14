import Conjectures.Tfc.Tf028.AlphaZeroBallFinitePart
import Conjectures.Tfc.Tf028.AlphaZeroFixedTrialFirstOrder
import Conjectures.Tfc.Tf028.AlphaZeroTrialRoot
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Strictly positive actual finite-part pairing of the concrete trial

F040, original (6.3)-(6.5), with the approved separated-indicator adaptation.
The actual logarithmic ball row is bounded on the trial's compact interior
support, and all three product integrals are proved finite. The normalized
inner-ball average is greater than the normalized outer-annulus average.
This gives a strictly positive actual signed pairing, in every N>=1.
The equality of this pairing with the critical quadratic form's cross term
remains the following cutoff/Fubini consumer; it is not assumed here.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.AlphaZero

def ballLogValue (N : ℕ) (x : Space N) : ℝ :=
  firstCoefficient N + Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2

def ballLogInteriorBound (N : ℕ) : ℝ :=
  |firstCoefficient N| + |Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)| +
    |Real.log (unitRadius N ^ 2)| + 1

def interiorSignedPairing (N : ℕ) : ℝ :=
  ∫ x, interiorPerturbation N x * ballLogValue N x ∂lebesgue N

theorem ballLogValue_measurable (N : ℕ) : Measurable (ballLogValue N) :=
  measurable_const.add
    ((measurable_const.sub (measurable_norm.pow_const (2 : ℕ))).log.div_const 2)

theorem ballLogInteriorBound_nonneg (N : ℕ) : 0 ≤ ballLogInteriorBound N := by
  dsimp only [ballLogInteriorBound]
  positivity

/-- The actual row is uniformly bounded only on the fixed interior support.
No global bound on the logarithm at the sphere is asserted. -/
theorem ballLogValue_abs_le_on_interior {N : ℕ} {x : Space N}
    (hx : ‖x‖ ≤ (3 / 4 : ℝ) * unitRadius N) :
    |ballLogValue N x| ≤ ballLogInteriorBound N := by
  have hR := unitRadius_pos N
  have hlow : (0 : ℝ) < (7 / 16 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (7 / 16 : ℝ) * unitRadius N ^ 2 ≤ unitRadius N ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  have hupper : unitRadius N ^ 2 - ‖x‖ ^ 2 ≤ unitRadius N ^ 2 := by nlinarith
  have hloglow := Real.log_le_log hlow hgap
  have hlogup := Real.log_le_log (hlow.trans_le hgap) hupper
  have hlogabs : |Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2)| ≤
      |Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)| + |Real.log (unitRadius N ^ 2)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)),
        abs_nonneg (Real.log (unitRadius N ^ 2))]
    · linarith [le_abs_self (Real.log (unitRadius N ^ 2)),
        abs_nonneg (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2))]
  have hsum := abs_add_le (firstCoefficient N) (Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
  change |firstCoefficient N + Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2| ≤ _
  dsimp only [ballLogInteriorBound]
  linarith [abs_nonneg (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)),
    abs_nonneg (Real.log (unitRadius N ^ 2))]

theorem scaledBall_log_integrable {N : ℕ} {k : ℝ} (hk : k ≤ 3 / 4) :
    Integrable (fun x => scaledBall N k x * ballLogValue N x) (lebesgue N) := by
  have hmajor := (scaledBall_integrable N k).norm.const_mul (ballLogInteriorBound N)
  apply hmajor.mono'
    ((scaledBall_measurable N k).mul (ballLogValue_measurable N)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖scaledBall N k x * ballLogValue N x‖ ≤
    ballLogInteriorBound N * ‖scaledBall N k x‖
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · have hn : ‖x‖ < k * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hinside : ‖x‖ ≤ (3 / 4 : ℝ) * unitRadius N :=
      hn.le.trans (mul_le_mul_of_nonneg_right hk (unitRadius_pos N).le)
    have hb : scaledBall N k x = 1 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    simpa only [hb, one_mul, norm_one, mul_one, Real.norm_eq_abs] using
      ballLogValue_abs_le_on_interior hinside
  · have hb : scaledBall N k x = 0 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [hb, zero_mul, norm_zero, mul_zero, le_refl]

theorem interiorPerturbation_log_integrable (N : ℕ) :
    Integrable (fun x => interiorPerturbation N x * ballLogValue N x) (lebesgue N) := by
  have hmajor := (interiorPerturbation_integrable N).norm.const_mul (ballLogInteriorBound N)
  apply hmajor.mono'
    ((interiorPerturbation_measurable N).mul (ballLogValue_measurable N)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖interiorPerturbation N x * ballLogValue N x‖ ≤
    ballLogInteriorBound N * ‖interiorPerturbation N x‖
  by_cases hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖
  · simp only [interiorPerturbation_support hx, zero_mul, norm_zero, mul_zero, le_refl]
  · have hlog := ballLogValue_abs_le_on_interior (le_of_lt (lt_of_not_ge hx))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlog (abs_nonneg (interiorPerturbation N x))

theorem innerBall_log_lower {N : ℕ} {x : Space N}
    (hx : ‖x‖ < (1 / 4 : ℝ) * unitRadius N) :
    firstCoefficient N + Real.log ((15 / 16 : ℝ) * unitRadius N ^ 2) / 2 ≤ ballLogValue N x := by
  have hR := unitRadius_pos N
  have hp : (0 : ℝ) < (15 / 16 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (15 / 16 : ℝ) * unitRadius N ^ 2 ≤ unitRadius N ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  have hl := Real.log_le_log hp hgap
  dsimp only [ballLogValue]
  linarith

theorem outerAnnulus_log_upper {N : ℕ} {x : Space N}
    (hlo : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖)
    (hhi : ‖x‖ < (3 / 4 : ℝ) * unitRadius N) :
    ballLogValue N x ≤ firstCoefficient N + Real.log ((3 / 4 : ℝ) * unitRadius N ^ 2) / 2 := by
  have hR := unitRadius_pos N
  have hgap : 0 < unitRadius N ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hup : unitRadius N ^ 2 - ‖x‖ ^ 2 ≤ (3 / 4 : ℝ) * unitRadius N ^ 2 := by
    nlinarith [norm_nonneg x]
  have hl := Real.log_le_log hgap hup
  dsimp only [ballLogValue]
  linarith

theorem outerAnnulus_nonnegative (N : ℕ) (x : Space N) :
    0 ≤ scaledBall N (3 / 4) x - scaledBall N (1 / 2) x := by
  have hR := unitRadius_pos N
  by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
  · have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using h2
    have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem h2, indicator_of_mem h3,
      sub_self, le_refl]
  · have hz : scaledBall N (1 / 2) x = 0 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_notMem h2 (fun _ : Space N => (1 : ℝ)))
    rw [hz, sub_zero]
    exact (scaledBall_bounds N (3 / 4) x).1

theorem interiorSignedPairing_eq_averages (N : ℕ) :
    interiorSignedPairing N =
      (∫ x, scaledBall N (1 / 4) x * ballLogValue N x ∂lebesgue N) / innerTrialMass N -
      (∫ x, (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x
        ∂lebesgue N) / outerTrialMass N := by
  have hi := scaledBall_log_integrable (N := N) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  have ho : Integrable (fun x => (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) *
      ballLogValue N x) (lebesgue N) := by
    apply ((scaledBall_log_integrable (N := N) (le_refl (3 / 4 : ℝ))).sub
      (scaledBall_log_integrable (N := N) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))).congr
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
  have heq : (fun x => interiorPerturbation N x * ballLogValue N x) =
      fun x => 1 / innerTrialMass N * (scaledBall N (1 / 4) x * ballLogValue N x) -
        1 / outerTrialMass N * ((scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x) := by
    funext x
    simp only [interiorPerturbation, Pi.sub_apply, P2Mass.amplitude]
    ring
  unfold interiorSignedPairing
  rw [heq, integral_sub (hi.const_mul _) (ho.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- The signed pairing of the ACTUAL mean-zero trial with the ACTUAL ball
logarithmic row is strictly positive; no positive cross-term is a premise. -/
theorem interiorSignedPairing_pos {N : ℕ} (hN : 1 ≤ N) : 0 < interiorSignedPairing N := by
  let Li := firstCoefficient N + Real.log ((15 / 16 : ℝ) * unitRadius N ^ 2) / 2
  let Lo := firstCoefficient N + Real.log ((3 / 4 : ℝ) * unitRadius N ^ 2) / 2
  have hi := scaledBall_log_integrable (N := N) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  have ho : Integrable (fun x => (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) *
      ballLogValue N x) (lebesgue N) := by
    apply ((scaledBall_log_integrable (N := N) (le_refl (3 / 4 : ℝ))).sub
      (scaledBall_log_integrable (N := N) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))).congr
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
  have hinner := integral_mono_ae ((scaledBall_integrable N (1 / 4)).const_mul Li) hi
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.ball (0 : Space N) ((1 / 4 : ℝ) * unitRadius N)
      · have hn : ‖x‖ < (1 / 4 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using hx
        have hb : scaledBall N (1 / 4) x = 1 := by
          simpa only [scaledBall, TfcTf000.ballIndicator] using
            (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
        simpa only [hb, one_mul, mul_one, Li] using innerBall_log_lower hn
      · have hb : scaledBall N (1 / 4) x = 0 := by
          simpa only [scaledBall, TfcTf000.ballIndicator] using
            (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
        simp only [hb, zero_mul, mul_zero, le_refl])
  have houter := integral_mono_ae ho
    (((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul Lo)
    (Eventually.of_forall fun x => by
      have hR := unitRadius_pos N
      by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
      · have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using h2
        have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
          simp only [Metric.mem_ball, dist_zero_right]; linarith
        simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem h2, indicator_of_mem h3,
          Pi.sub_apply, sub_self, zero_mul, mul_zero, le_refl]
      · by_cases h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N)
        · have hn3 : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := by
            simpa only [Metric.mem_ball, dist_zero_right] using h3
          have hn2 : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖ := by
            simpa only [Metric.mem_ball, dist_zero_right, not_lt] using h2
          simpa only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem h2, indicator_of_mem h3,
            Pi.sub_apply, sub_zero, one_mul, mul_one, Lo] using outerAnnulus_log_upper hn2 hn3
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem h2, indicator_of_notMem h3,
            Pi.sub_apply, sub_self, zero_mul, mul_zero, le_refl])
  rw [integral_const_mul, scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4)] at hinner
  change Li * innerTrialMass N ≤ _ at hinner
  simp only [Pi.sub_apply] at houter
  rw [integral_const_mul, integral_sub (scaledBall_integrable N (3 / 4))
    (scaledBall_integrable N (1 / 2)), scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)] at houter
  change _ ≤ Lo * outerTrialMass N at houter
  have hI : Li ≤ (∫ x, scaledBall N (1 / 4) x * ballLogValue N x ∂lebesgue N) / innerTrialMass N :=
    (le_div_iff₀ (innerTrialMass_pos N)).mpr hinner
  have hO : (∫ x, (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x
      ∂lebesgue N) / outerTrialMass N ≤ Lo :=
    (div_le_iff₀ (outerTrialMass_pos hN)).mpr houter
  have hR := unitRadius_pos N
  have hp : (0 : ℝ) < (3 / 4 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (3 / 4 : ℝ) * unitRadius N ^ 2 < (15 / 16 : ℝ) * unitRadius N ^ 2 := by nlinarith
  have hlog := Real.log_lt_log hp hgap
  have hstrict : Lo < Li := by dsimp only [Lo, Li]; linarith
  rw [interiorSignedPairing_eq_averages]
  linarith

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine critical-form variation of the actual interior trial

F040, original (6.2)-(6.5). Actual bounded cutoff product integrability
pays bilinearity and Fubini. Its mixed ball row is the actual finite-part
row, with zero mean canceling the cutoff constant. Taking the paid actual
cutoff limits proves the exact critical-form quadratic law and its true
derivative 2 times the strictly positive actual pairing. No cross-form,
variation or improvement is supplied as a target assumption.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

theorem pairEnergy_even_swap {N : ℕ} {K : Profile N}
    (hK : ∀ z, K (-z) = K z) (f g : Profile N) : pairEnergy K g f = pairEnergy K f g := by
  unfold pairEnergy
  calc
    _ = ∫ z, pairIntegrand K f g z.swap ∂(lebesgue N).prod (lebesgue N) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change g z.1 * K (z.1 - z.2) * f z.2 = f z.2 * K (z.2 - z.1) * g z.1
        have he : z.2 - z.1 = -(z.1 - z.2) := by abel
        rw [he, hK]
        ring
    _ = _ := integral_prod_swap _

theorem cutoff_pairEnergy_quadratic {N : ℕ} {delta : ℝ} (hd : 0 < delta)
    {f g : Profile N} (hf : Measurable f) (hg : Measurable g)
    (hf1 : Integrable f (lebesgue N)) (hg1 : Integrable g (lebesgue N)) (t : ℝ) :
    pairEnergy (criticalCutoffKernel N delta) (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) =
      pairEnergy (criticalCutoffKernel N delta) f f +
        2 * t * pairEnergy (criticalCutoffKernel N delta) f g +
        t ^ 2 * pairEnergy (criticalCutoffKernel N delta) g g := by
  let K := criticalCutoffKernel N delta
  have hff := cutoff_pair_integrable hd hf hf hf1 hf1
  have hfg := cutoff_pair_integrable hd hf hg hf1 hg1
  have hgf := cutoff_pair_integrable hd hg hf hg1 hf1
  have hgg := cutoff_pair_integrable hd hg hg hg1 hg1
  have hexp : pairIntegrand K (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) =
      fun z => pairIntegrand K f f z + t * pairIntegrand K f g z +
        t * pairIntegrand K g f z + t ^ 2 * pairIntegrand K g g z := by
    funext z
    simp only [pairIntegrand, Pi.add_apply, P2Mass.amplitude]
    ring
  change (∫ z, pairIntegrand K (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) z
    ∂(lebesgue N).prod (lebesgue N)) = _
  have hsum1 : Integrable (fun z : Space N × Space N =>
      pairIntegrand K f f z + t * pairIntegrand K f g z)
      ((lebesgue N).prod (lebesgue N)) :=
    (hff.add (hfg.const_mul t)).congr (Eventually.of_forall fun _ => rfl)
  have hsum2 : Integrable (fun z : Space N × Space N =>
      pairIntegrand K f f z + t * pairIntegrand K f g z + t * pairIntegrand K g f z)
      ((lebesgue N).prod (lebesgue N)) :=
    (hsum1.add (hgf.const_mul t)).congr (Eventually.of_forall fun _ => rfl)
  rw [hexp]
  change (∫ z, (pairIntegrand K f f z + t * pairIntegrand K f g z +
    t * pairIntegrand K g f z) + t ^ 2 * pairIntegrand K g g z
    ∂(lebesgue N).prod (lebesgue N)) = _
  rw [integral_add hsum2 (hgg.const_mul (t ^ 2)),
    integral_add hsum1 (hgf.const_mul t), integral_add hff (hfg.const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul]
  change pairEnergy K f f + t * pairEnergy K f g + t * pairEnergy K g f + t ^ 2 * pairEnergy K g g = _
  dsimp only [K]
  rw [pairEnergy_even_swap (criticalCutoffKernel_even N delta) f g]
  ring

theorem massL2_add_amplitude_quadratic {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (t : ℝ) :
    massL2 (f + P2Mass.amplitude t g) = massL2 f +
      2 * t * (∫ x, f x * g x ∂lebesgue N) + t ^ 2 * massL2 g := by
  have hff := hf.integrable_sq
  have hgg := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) (lebesgue N) :=
    (hf.integrable_mul hg).congr (Eventually.of_forall fun _ => rfl)
  calc
    _ = ∫ x, f x ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2 ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change |f x + t * g x| ^ 2 = f x ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2
        rw [sq_abs]
        ring
    _ = _ := by
      have hsum : Integrable (fun x : Space N => f x ^ 2 + (2 * t) * (f x * g x))
          (lebesgue N) :=
        (hff.add (hfg.const_mul (2 * t))).congr (Eventually.of_forall fun _ => rfl)
      rw [integral_add hsum (hgg.const_mul (t ^ 2)),
        integral_add hff (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul]
      simp only [massL2, sq_abs]

theorem ballTrial_mul_interiorPerturbation (N : ℕ) (x : Space N) :
    ballTrial N x * interiorPerturbation N x = interiorPerturbation N x := by
  by_cases hx : x ∈ volumeOneBall N
  · have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    rw [hb, one_mul]
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hR := unitRadius_pos N
    have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
    rw [hh, mul_zero]

theorem perturbedBall_massL2_quadratic {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    massL2 (perturbedBall N t) = 1 + t ^ 2 * massL2 (interiorPerturbation N) := by
  have hcross : (∫ x, ballTrial N x * interiorPerturbation N x ∂lebesgue N) = 0 := by
    calc
      _ = ∫ x, interiorPerturbation N x ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall (ballTrial_mul_interiorPerturbation N))
      _ = 0 := interiorPerturbation_integral_zero hN
  have h := massL2_add_amplitude_quadratic (ballTrial_memLp N 2) (interiorPerturbation_memLp N 2) t
  simpa only [perturbedBall, hcross, ballTrial_massL2 hN, mul_zero, add_zero] using h

/-- Actual cutoff Fubini row after an actual reflection/translation change
of variables. The product finiteness is paid before changing integral order. -/
theorem cutoff_mixed_ball_row {N : ℕ} {delta : ℝ} (hd : 0 < delta) :
    pairEnergy (criticalCutoffKernel N delta) (interiorPerturbation N) (ballTrial N) =
      ∫ x, interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x ∂lebesgue N := by
  have hint := cutoff_pair_integrable hd (interiorPerturbation_measurable N) (ballTrial_measurable N)
    (interiorPerturbation_integrable N) (ballTrial_integrable N)
  have hrow (x : Space N) :
      (∫ y, criticalCutoffKernel N delta (x - y) * ballTrial N y ∂lebesgue N) =
        cutoffBallIntegral N (unitRadius N) delta x := by
    let F : Profile N := fun z => criticalCutoffKernel N delta z * ballTrial N (x - z)
    calc
      _ = ∫ y, F (x - y) ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change criticalCutoffKernel N delta (x - y) * ballTrial N y =
            criticalCutoffKernel N delta (x - y) * ballTrial N (x - (x - y))
          have he : x - (x - y) = y := by abel
          rw [he]
      _ = ∫ z, F z ∂lebesgue N := integral_sub_left_eq_self F (lebesgue N) x
      _ = _ := by
        unfold cutoffBallIntegral
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          by_cases hc : delta < ‖z‖ <;> by_cases hB : ‖x - z‖ < unitRadius N <;>
            simp [F, criticalCutoffKernel, cutoffBallIntegrand, ballTrial, TfcTf000.ballIndicator,
              Metric.mem_ball, dist_zero_right, hc, hB]
  unfold pairEnergy
  rw [integral_prod _ hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (∫ y, interiorPerturbation N x * criticalCutoffKernel N delta (x - y) * ballTrial N y
      ∂lebesgue N) = interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x
    have heq : (fun y => interiorPerturbation N x * criticalCutoffKernel N delta (x - y) * ballTrial N y) =
        fun y => interiorPerturbation N x * (criticalCutoffKernel N delta (x - y) * ballTrial N y) := by
      funext y; ring
    rw [heq, integral_const_mul, hrow]

/-- The actual mean-zero trial cancels the cutoff logarithmic constant.
The mixed pair coefficient is exactly omega times the strictly positive
actual signed finite-part pairing for every sufficiently small cutoff. -/
theorem cutoff_mixed_ball_pairing {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hdR : delta < unitRadius N / 4) :
    pairEnergy (criticalCutoffKernel N delta) (ballTrial N) (interiorPerturbation N) =
      sphereCoefficient N * interiorSignedPairing N := by
  rw [← pairEnergy_even_swap (criticalCutoffKernel_even N delta), cutoff_mixed_ball_row hd]
  have heq : (fun x => interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x) =
      fun x => sphereCoefficient N * (interiorPerturbation N x * ballLogValue N x) -
        (sphereCoefficient N * (firstCoefficient N + Real.log delta)) * interiorPerturbation N x := by
    funext x
    by_cases hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖
    · simp only [interiorPerturbation_support hx, zero_mul, mul_zero, sub_zero]
    · have hR := unitRadius_pos N
      have hn : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := lt_of_not_ge hx
      have hin : ‖x‖ < unitRadius N := by linarith
      have hclear : delta < unitRadius N - ‖x‖ := by linarith
      rw [cutoffBallIntegral_exact hN hR hd hin hclear]
      dsimp only [ballLogValue]
      ring
  rw [heq, integral_sub ((interiorPerturbation_log_integrable N).const_mul _)
    ((interiorPerturbation_integrable N).const_mul _), integral_const_mul, integral_const_mul,
    interiorPerturbation_integral_zero hN, mul_zero, sub_zero]
  rfl

theorem perturbedBall_renormalizedCutoffEnergy_quadratic {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hdR : delta < unitRadius N / 4) (t : ℝ) :
    renormalizedCutoffEnergy delta (perturbedBall N t) =
      renormalizedCutoffEnergy delta (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * renormalizedCutoffEnergy delta (interiorPerturbation N) := by
  have hpair := cutoff_pairEnergy_quadratic hd (ballTrial_measurable N) (interiorPerturbation_measurable N)
    (ballTrial_integrable N) (interiorPerturbation_integrable N) t
  change pairEnergy (criticalCutoffKernel N delta) (perturbedBall N t) (perturbedBall N t) = _ at hpair
  rw [cutoff_mixed_ball_pairing hN hd hdR] at hpair
  dsimp only [renormalizedCutoffEnergy]
  rw [hpair, perturbedBall_massL2_quadratic hN t, ballTrial_massL2 hN]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

/-- Exact original quadratic critical-form variation of the concrete trial,
derived from ACTUAL cutoff integral limits and paid mixed Fubini. -/
theorem perturbedBall_criticalForm_quadratic {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    criticalForm (perturbedBall N t) = criticalForm (ballTrial N) +
      2 * t * interiorSignedPairing N + t ^ 2 * criticalForm (interiorPerturbation N) := by
  have hb := renormalizedCutoffEnergy_tendsto hN (ballTrial_measurable N)
    (ballTrial_memLp N 2) (ballTrial_integrable N) (ballTrial_translationError_linear hN)
  have hh := renormalizedCutoffEnergy_tendsto hN (interiorPerturbation_measurable N)
    (interiorPerturbation_memLp N 2) (interiorPerturbation_integrable N)
    (interiorPerturbation_translationError_linear hN)
  have ht := renormalizedCutoffEnergy_tendsto hN (perturbedBall_measurable N t)
    (perturbedBall_memLp N t 2) (perturbedBall_integrable N t) (perturbedBall_translationError_linear hN t)
  have hright := (hb.add_const (2 * t * interiorSignedPairing N)).add (hh.const_mul (t ^ 2))
  have hsame : Tendsto (fun delta : ℝ => renormalizedCutoffEnergy delta (perturbedBall N t))
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * criticalForm (interiorPerturbation N))) := by
    apply hright.congr'
    have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < unitRadius N / 4 :=
      (gt_mem_nhds (div_pos (unitRadius_pos N) (by norm_num : (0 : ℝ) < 4))).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hdR
    exact (perturbedBall_renormalizedCutoffEnergy_quadratic hN hd hdR t).symm
  exact tendsto_nhds_unique ht hsame

/-- A genuine derivative of the ACTUAL original critical quadratic form.
Its positivity is supplied by the paid actual signed pairing, not assumed. -/
theorem perturbedBall_criticalForm_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun t : ℝ => criticalForm (perturbedBall N t)) (2 * interiorSignedPairing N) 0 := by
  have heq : (fun t : ℝ => criticalForm (perturbedBall N t)) =
      fun t => criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * criticalForm (interiorPerturbation N) :=
    funext (perturbedBall_criticalForm_quadratic hN)
  rw [heq]
  have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (interiorSignedPairing N)
  have hquad := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (criticalForm (interiorPerturbation N))
  have h := (hlin.const_add (criticalForm (ballTrial N))).add hquad
  change HasDerivAt (fun t : ℝ => criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
    t ^ 2 * criticalForm (interiorPerturbation N)) _ 0 at h
  convert h using 1 <;> norm_num

end TfcTf000.AlphaZero
end
end
