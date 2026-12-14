import Conjectures.Tfc.Tf074.Tf000Group3
import Conjectures.Tfc.Tf074.Tf039Group1
import Conjectures.Tfc.Tf074.Tf039Group3
import Conjectures.Tfc.Tf074.Tf039Group4
import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Metrizable.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf039 by epiclolia (ef69c7130), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf039.AlphaZeroCutoffForm
section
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
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroTrialPairing
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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

-- Conjectures.Tfc.Tf039.AlphaZeroTrialVariation
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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

-- Conjectures.Tfc.Tf039.AlphaZeroTrialRestoring
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-power moments of the separated indicator trial

F040, original Section 6, using the approved concrete indicator adaptation.
The integral moment is computed from the actual nested ball pieces for
every positive exponent, including m=2/p<1. This is a scalar identity on
finite supports, not differentiation in a quasi-Banach space. Its genuine
derivative at t=0 is zero because both pieces have unit signed mass.
The source root and critical L2p moments consume this exact integral formula.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def trialMomentCurve (N : ℕ) (m t : ℝ) : ℝ :=
  1 + innerTrialMass N * (|1 + t / innerTrialMass N| ^ m - 1) +
    outerTrialMass N * (|1 - t / outerTrialMass N| ^ m - 1)

/-- A literal pointwise partition of the actual trial density. The exterior
is zero, and every positive exponent of zero is treated explicitly. -/
theorem perturbedBall_power_identity {N : ℕ} {m : ℝ} (hm : 0 < m) (t : ℝ) :
    absPow (N := N) m (perturbedBall N t) =
      ballTrial N +
        P2Mass.amplitude (|1 + t / innerTrialMass N| ^ m - 1) (scaledBall N (1 / 4)) +
        P2Mass.amplitude (|1 - t / outerTrialMass N| ^ m - 1)
          (scaledBall N (3 / 4) - scaledBall N (1 / 2)) := by
  funext x
  have hR := unitRadius_pos N
  have scaled_mem (k : ℝ) (hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)) :
      scaledBall N k x = 1 := by
    simpa only [scaledBall, TfcTf000.ballIndicator] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  have scaled_not_mem (k : ℝ) (hx : x ∉ Metric.ball (0 : Space N) (k * unitRadius N)) :
      scaledBall N k x = 0 := by
    simpa only [scaledBall, TfcTf000.ballIndicator] using
      (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
  have ball_mem (hx : x ∈ Metric.ball (0 : Space N) (unitRadius N)) :
      ballTrial N x = 1 := by
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  have ball_not_mem (hx : x ∉ Metric.ball (0 : Space N) (unitRadius N)) :
      ballTrial N x = 0 := by
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
  by_cases h1 : x ∈ Metric.ball (0 : Space N) ((1 / 4 : ℝ) * unitRadius N)
  · have hx1 : ‖x‖ < (1 / 4 : ℝ) * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using h1
    have h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have hB : x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
      P2Mass.amplitude]
    rw [scaled_mem (1 / 4) h1, scaled_mem (1 / 2) h2, scaled_mem (3 / 4) h3, ball_mem hB]
    simp only [sub_self, mul_zero, sub_zero, mul_one, one_mul, add_zero, one_div, div_eq_mul_inv]
    ring
  · by_cases h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N)
    · have hx3 : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := by
        simpa only [Metric.mem_ball, dist_zero_right] using h3
      have hB : x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
        simp only [Metric.mem_ball, dist_zero_right]; linarith
      by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_mem _ h2, scaled_mem _ h3, ball_mem hB,
          sub_self, mul_zero, zero_sub, neg_zero, add_zero, abs_one, Real.one_rpow]
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude]
        rw [scaled_not_mem (1 / 4) h1, scaled_not_mem (1 / 2) h2, scaled_mem (3 / 4) h3, ball_mem hB]
        simp only [mul_zero, zero_sub, sub_zero, mul_one, one_mul, add_zero, one_div, div_eq_mul_inv]
        have heq : 1 + t * -(outerTrialMass N)⁻¹ = 1 - t * (outerTrialMass N)⁻¹ := by ring
        rw [heq]
        ring
    · have h2 : x ∉ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N) := by
        intro hx2
        have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using hx2
        apply h3
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      by_cases hB : x ∈ Metric.ball (0 : Space N) (unitRadius N)
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_not_mem _ h2, scaled_not_mem _ h3,
          ball_mem hB, sub_self, mul_zero, sub_zero, add_zero, abs_one, Real.one_rpow]
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_not_mem _ h2, scaled_not_mem _ h3,
          ball_not_mem hB, sub_self, mul_zero, sub_zero, add_zero, abs_zero,
          Real.zero_rpow hm.ne']

theorem perturbedBall_power_integrable {N : ℕ} {m : ℝ} (hm : 0 < m) (t : ℝ) :
    Integrable (absPow (N := N) m (perturbedBall N t)) (lebesgue N) := by
  rw [perturbedBall_power_identity hm t]
  exact ((ballTrial_integrable N).add
    ((scaledBall_integrable N (1 / 4)).const_mul _)).add
      (((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul _)

/-- The source moment is an actual finite integral, computed rather than
provided as a Taylor or convergence assumption. -/
theorem perturbedBall_localLq_eq_curve {N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) (t : ℝ) :
    localLq m (perturbedBall N t) = trialMomentCurve N m t := by
  change (∫ x, absPow m (perturbedBall N t) x ∂lebesgue N) = _
  rw [perturbedBall_power_identity hm t]
  let ai := |1 + t / innerTrialMass N| ^ m - 1
  let ao := |1 - t / outerTrialMass N| ^ m - 1
  have hi : Integrable (P2Mass.amplitude ai (scaledBall N (1 / 4))) (lebesgue N) :=
    (scaledBall_integrable N (1 / 4)).const_mul ai
  have ho : Integrable (P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)))
      (lebesgue N) :=
    ((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul ao
  change (∫ x, (ballTrial N + P2Mass.amplitude ai (scaledBall N (1 / 4)) +
    P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2))) x ∂lebesgue N) = _
  change (∫ x, (ballTrial N + P2Mass.amplitude ai (scaledBall N (1 / 4))) x +
    P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)) x ∂lebesgue N) = _
  rw [integral_add ((ballTrial_integrable N).add hi) ho]
  change (∫ x, ballTrial N x + P2Mass.amplitude ai (scaledBall N (1 / 4)) x ∂lebesgue N) +
    (∫ x, P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)) x ∂lebesgue N) = _
  rw [integral_add (ballTrial_integrable N) hi]
  change (∫ x, ballTrial N x ∂lebesgue N) +
    (∫ x, ai * scaledBall N (1 / 4) x ∂lebesgue N) +
    (∫ x, ao * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) ∂lebesgue N) = _
  rw [integral_const_mul, integral_const_mul,
    integral_sub (scaledBall_integrable N (3 / 4)) (scaledBall_integrable N (1 / 2)),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb := perturbedBall_integral_one hN (0 : ℝ)
  have hfun : perturbedBall N 0 = ballTrial N := by
    funext x; simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, zero_mul, add_zero]
  rw [hfun] at hb
  rw [hb]
  dsimp only [ai, ao, trialMomentCurve, innerTrialMass, outerTrialMass]
  ring

theorem trialMomentCurve_zero (N : ℕ) (m : ℝ) : trialMomentCurve N m 0 = 1 := by
  simp only [trialMomentCurve, zero_div, add_zero, sub_zero, abs_one, Real.one_rpow,
    sub_self, mul_zero]

private theorem affine_abs_power_deriv (a m : ℝ) :
    HasDerivAt (fun t : ℝ => |1 + a * t| ^ m) (a * m) 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1 + a * t) a 0 := by
    have hraw : HasDerivAt (fun t : ℝ => 1 + a * t) (a * (1 : ℝ)) 0 :=
      Eq.mp (by rfl) (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1)
    simpa only [mul_one] using hraw
  have habs : HasDerivAt (fun t : ℝ => |1 + a * t|) a 0 := by
    simpa only [Function.comp_def, one_mul] using
      (hasDerivAt_abs_pos (by norm_num : (0 : ℝ) < 1 + a * (0 : ℝ))).comp (0 : ℝ) ha
  have hpow := habs.rpow_const (p := m) (Or.inl (by norm_num : |1 + a * (0 : ℝ)| ≠ 0))
  simpa only [mul_zero, add_zero, abs_one, Real.one_rpow, mul_one] using hpow

/-- A genuine scalar derivative, valid for every positive m including
m<1, since the two scalar bases are 1 at zero. -/
theorem trialMomentCurve_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) (m : ℝ) :
    HasDerivAt (trialMomentCurve N m) 0 0 := by
  have hi := ((affine_abs_power_deriv (innerTrialMass N)⁻¹ m).sub_const 1).const_mul
    (innerTrialMass N)
  have ho := ((affine_abs_power_deriv (-(outerTrialMass N)⁻¹) m).sub_const 1).const_mul
    (outerTrialMass N)
  have hsum := (hi.const_add 1).add ho
  change HasDerivAt (fun t : ℝ =>
    1 + innerTrialMass N * (|1 + (innerTrialMass N)⁻¹ * t| ^ m - 1) +
    outerTrialMass N * (|1 + -(outerTrialMass N)⁻¹ * t| ^ m - 1))
    (innerTrialMass N * ((innerTrialMass N)⁻¹ * m) +
      outerTrialMass N * (-(outerTrialMass N)⁻¹ * m)) 0 at hsum
  have heq : (fun t : ℝ => 1 + innerTrialMass N * (|1 + (innerTrialMass N)⁻¹ * t| ^ m - 1) +
      outerTrialMass N * (|1 + -(outerTrialMass N)⁻¹ * t| ^ m - 1)) = trialMomentCurve N m := by
    funext t
    have h1 : 1 + (innerTrialMass N)⁻¹ * t = 1 + t / innerTrialMass N := by ring
    have h2 : 1 + -(outerTrialMass N)⁻¹ * t = 1 - t / outerTrialMass N := by ring
    simp only [h1, h2, trialMomentCurve]
  rw [heq] at hsum
  have hderiv : innerTrialMass N * ((innerTrialMass N)⁻¹ * m) +
      outerTrialMass N * (-(outerTrialMass N)⁻¹ * m) = 0 := by
    field_simp [(innerTrialMass_pos N).ne', (outerTrialMass_pos hN).ne']
    <;> ring
  simpa only [hderiv] using hsum

theorem perturbedBall_localLq_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) : HasDerivAt (fun t : ℝ => localLq m (perturbedBall N t)) 0 0 := by
  have heq : (fun t : ℝ => localLq m (perturbedBall N t)) = trialMomentCurve N m :=
    funext (perturbedBall_localLq_eq_curve hN hm)
  rw [heq]
  exact trialMomentCurve_hasDerivAt_zero hN m

theorem perturbedBall_massL2_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun t : ℝ => massL2 (perturbedBall N t)) 0 0 := by
  have heq : (fun t : ℝ => massL2 (perturbedBall N t)) =
      fun t : ℝ => localLq (2 : ℝ) (perturbedBall N t) := by
    funext t
    simp only [massL2, localLq, absPow, Real.rpow_two]
  rw [heq]
  exact perturbedBall_localLq_hasDerivAt_zero hN (by norm_num : (0 : ℝ) < 2)

theorem trialRoot_moments_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun t : ℝ => massL2 (trialRoot N p t)) 0 0 ∧
      HasDerivAt (fun t : ℝ => localLq (2 * p) (trialRoot N p t)) 0 0 := by
  constructor
  · have heq := funext (trialRoot_massL2 (N := N) p)
    rw [heq]
    exact perturbedBall_localLq_hasDerivAt_zero hN (div_pos (by norm_num) hp)
  · have heq : (fun t : ℝ => localLq (2 * p) (trialRoot N p t)) =
        (fun t : ℝ => massL2 (perturbedBall N t)) :=
      funext (fun t => trialRoot_critical_localLq (N := N) (t := t) hp)
    rw [heq]
    exact perturbedBall_massL2_hasDerivAt_zero hN

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Exact original two-moment restoring cost and a strictly improving trial

F040, original (6.6)-(6.7). The actual arbitrary-p original quotient is
specialized at q=2p, preserving the Gamma prefactor and N>=1,p>1 scope.
Actual fixed-trial expansion and the genuine scalar denominator derivative
give the restored interaction's full-real alpha first-order limit. The
proved true moment derivatives and true critical-form derivative then
give a strictly positive restored first variation. One actual legal small
trial is selected; neither its legality nor improvement is a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def criticalTrialDenominator (N : ℕ) (p A B alpha : ℝ) : ℝ :=
  A ^ (p * alpha / ((N : ℝ) * (p - 1))) * B ^ (1 - alpha / ((N : ℝ) * (p - 1)))

def criticalTrialQuotient (N : ℕ) (p t alpha : ℝ) : ℝ :=
  pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) /
    criticalTrialDenominator N p (massL2 (trialRoot N p t)) (massL2 (perturbedBall N t)) alpha

def trialRestoredCriticalForm (N : ℕ) (p t : ℝ) : ℝ :=
  criticalForm (perturbedBall N t) / massL2 (perturbedBall N t) +
    (Real.log (massL2 (perturbedBall N t)) - p * Real.log (massL2 (trialRoot N p t))) /
      ((N : ℝ) * (p - 1))

theorem critical_massExponent {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (alpha : ℝ) :
    massExponent (zeroParameters N p (2 * p) alpha) = p * alpha / ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq : 2 * p - 2 ≠ 0 := by linarith
  dsimp only [massExponent, zeroParameters]
  field_simp [hn.ne', hp0, hq]
  <;> ring

theorem critical_localExponent {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (alpha : ℝ) :
    localExponent (zeroParameters N p (2 * p) alpha) = 1 - alpha / ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq : 2 * p - 2 ≠ 0 := by linarith
  dsimp only [localExponent, zeroParameters]
  field_simp [hn.ne', hp0, hq]
  <;> ring

theorem criticalTrialDenominator_zero (N : ℕ) (p A B : ℝ) :
    criticalTrialDenominator N p A B 0 = B := by
  simp only [criticalTrialDenominator, mul_zero, zero_div, sub_zero,
    Real.rpow_zero, Real.rpow_one, one_mul]

theorem criticalTrialDenominator_pos (N : ℕ) (p : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (alpha : ℝ) : 0 < criticalTrialDenominator N p A B alpha :=
  mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)

theorem criticalTrialDenominator_hasDerivAt_zero (N : ℕ) (p : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (criticalTrialDenominator N p A B)
      (B * (p * Real.log A - Real.log B) / ((N : ℝ) * (p - 1))) 0 := by
  let d : ℝ := (N : ℝ) * (p - 1)
  have hEA : HasDerivAt (fun alpha : ℝ => p * alpha / d) (p / d) 0 := by
    have hmul : HasDerivAt (fun alpha : ℝ => p * alpha) p 0 := hasDerivAt_const_mul p
    exact hmul.div_const d
  have hEB : HasDerivAt (fun alpha : ℝ => 1 - alpha / d) (-(1 / d)) 0 := by
    have hraw : HasDerivAt (fun alpha : ℝ => 1 - alpha / d) ((0 : ℝ) - 1 / d) 0 :=
      Eq.mp (by rfl) ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).div_const d))
    simpa only [zero_sub] using hraw
  have h := (hEA.const_rpow hA).mul (hEB.const_rpow hB)
  change HasDerivAt (criticalTrialDenominator N p A B) _ 0 at h
  convert h using 1 <;>
    simp only [mul_zero, zero_div, sub_zero, Real.rpow_zero, Real.rpow_one, one_mul, mul_one, d] <;> ring

/-- The scalar step uses a genuine difference-quotient limit, since the
totalized Gamma energy at alpha=0 is not its alpha-downarrow-zero value. -/
theorem critical_quotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {A B J : ℝ} (hA : 0 < A) (hB : 0 < B)
    {D : ℝ → ℝ} (hD : Tendsto (fun alpha : ℝ => (D alpha - B) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 J)) :
    Tendsto (fun alpha : ℝ => (D alpha / criticalTrialDenominator N p A B alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (J / B + (Real.log B - p * Real.log A) / ((N : ℝ) * (p - 1)))) := by
  let X := criticalTrialDenominator N p A B
  let d : ℝ := (N : ℝ) * (p - 1)
  let L : ℝ := B * (p * Real.log A - Real.log B) / d
  have hx : HasDerivAt X L 0 := criticalTrialDenominator_hasDerivAt_zero N p hA hB
  have hx0 : X 0 = B := criticalTrialDenominator_zero N p A B
  have hs : Tendsto (fun alpha : ℝ => (X alpha - B) / alpha) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [zero_add, hx0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hx.tendsto_slope_zero_right
  have hX : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    simpa only [hx0] using hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hD.sub hs).div hX hB.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hd : 0 < d := mul_pos hNr (sub_pos.mpr hp)
  have hvalue : (J - L) / B = J / B + (Real.log B - p * Real.log A) / d := by
    dsimp only [L]
    field_simp [hB.ne', hd.ne']
    <;> ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with alpha ha
  have hxpos : 0 < X alpha := criticalTrialDenominator_pos N p hA hB alpha
  change ((D alpha - B) / alpha - (X alpha - B) / alpha) / X alpha =
    (D alpha / X alpha - 1) / alpha
  field_simp [(show 0 < alpha from ha).ne', hxpos.ne']
  <;> ring

/-- Exact binding to the ACTUAL original normalized trial interaction;
both constraints and the full-real own-P legality were paid by TrialRoot. -/
theorem criticalTrial_normalized_interaction_eq {N : ℕ} (hN : 1 ≤ N) {p alpha t : ℝ}
    (hp : 1 < p) (hparams : (zeroParameters N p (2 * p) alpha).IsAdmissible)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    interaction (zeroParameters N p (2 * p) alpha)
      (normalizedProfile (zeroParameters N p (2 * p) alpha) (trialRoot N p t)) =
      criticalTrialQuotient N p t alpha := by
  let params := zeroParameters N p (2 * p) alpha
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction params (trialRoot N p t) := trialRoot_admissible hN hp0 ht
  have hn : NonzeroAE (trialRoot N p t) := trialRoot_nonzero hN hp0 ht
  rw [normalizedProfile_interaction_eq_quotient hparams hv hn]
  change interaction params (trialRoot N p t) /
    (massL2 (trialRoot N p t) ^ massExponent params *
      localLq (2 * p) (trialRoot N p t) ^ localExponent params) = criticalTrialQuotient N p t alpha
  have hD : interaction params (trialRoot N p t) =
      pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) :=
    trialRoot_interaction hparams ht
  rw [hD, trialRoot_critical_localLq hp0, critical_massExponent hN hp alpha,
    critical_localExponent hN hp alpha]
  rfl

theorem criticalTrialQuotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) {p t : ℝ}
    (hp : 1 < p) (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    Tendsto (fun alpha : ℝ => (criticalTrialQuotient N p t alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (trialRestoredCriticalForm N p t)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction (zeroParameters N p (2 * p) 0) (trialRoot N p t) :=
    trialRoot_admissible hN hp0 ht
  have hn : NonzeroAE (trialRoot N p t) := trialRoot_nonzero hN hp0 ht
  have hA : 0 < massL2 (trialRoot N p t) := hv.massL2_pos hn
  have hB : 0 < massL2 (perturbedBall N t) := by
    rw [perturbedBall_massL2_quadratic hN t]
    have h := mul_nonneg (sq_nonneg t) (massL2_nonneg (interiorPerturbation N))
    linarith
  exact critical_quotient_first_order_tendsto hN hp hA hB
    (perturbedBall_pairEnergy_first_order_tendsto hN t)

theorem perturbedBall_zero (N : ℕ) : perturbedBall N 0 = ballTrial N := by
  funext x
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, zero_mul, add_zero]

theorem trialRoot_massL2_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    massL2 (trialRoot N p 0) = 1 := by
  rw [trialRoot_massL2, perturbedBall_zero]
  exact ballTrial_localLq hN (div_pos (by norm_num) hp)

theorem trialRestoredCriticalForm_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    trialRestoredCriticalForm N p 0 = criticalForm (ballTrial N) := by
  unfold trialRestoredCriticalForm
  rw [trialRoot_massL2_zero hN hp, perturbedBall_zero, ballTrial_massL2 hN]
  simp only [div_one, Real.log_one, mul_zero, sub_self, zero_div, add_zero]

/-- True first variation of the ACTUAL original restoring coefficient,
including every p>2 sector. Both moment derivatives are actually zero. -/
theorem trialRestoredCriticalForm_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (trialRestoredCriticalForm N p) (2 * interiorSignedPairing N) 0 := by
  have hA := (trialRoot_moments_hasDerivAt_zero hN hp).1
  have hB := perturbedBall_massL2_hasDerivAt_zero hN
  have hAz := trialRoot_massL2_zero hN hp
  have hBz : massL2 (perturbedBall N 0) = 1 := by rw [perturbedBall_zero, ballTrial_massL2 hN]
  have hAn : massL2 (trialRoot N p 0) ≠ 0 := by rw [hAz]; norm_num
  have hBn : massL2 (perturbedBall N 0) ≠ 0 := by rw [hBz]; norm_num
  have hJ := (perturbedBall_criticalForm_hasDerivAt_zero hN).div hB hBn
  have hlog := ((hB.log hBn).sub ((hA.log hAn).const_mul p)).div_const ((N : ℝ) * (p - 1))
  have h := hJ.add hlog
  change HasDerivAt (trialRestoredCriticalForm N p) _ 0 at h
  simpa only [hAz, hBz, mul_one, div_one, mul_zero, zero_mul, sub_zero, zero_sub,
    one_pow, zero_div, add_zero] using h

/-- One actual source-legal fixed small trial STRICTLY improves the restored
critical coefficient of the ball. This is derived, not a target premise. -/
theorem exists_strictly_improving_critical_trial {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    ∃ t : ℝ, 0 < t ∧ |t| * interiorPerturbationBound N ≤ 1 / 2 ∧
      criticalForm (ballTrial N) < trialRestoredCriticalForm N p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd := trialRestoredCriticalForm_hasDerivAt_zero hN hp0
  have hP := interiorSignedPairing_pos hN
  have hs : Tendsto (fun t : ℝ => (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * interiorSignedPairing N)) := by
    simpa only [zero_add, trialRestoredCriticalForm_zero hN hp0, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 <
      (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / t :=
    hs.eventually (lt_mem_nhds (mul_pos (show (0 : ℝ) < 2 from two_pos) hP))
  have hC := interiorPerturbationBound_pos hN
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 / 2 : ℝ) / interiorPerturbationBound N :=
    (gt_mem_nhds (div_pos (by norm_num) hC)).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htsmall, htpos⟩ := (hpositive.and (hsmall.and hpos)).exists
  have ht0 : 0 < t := ht
  have hbound : |t| * interiorPerturbationBound N ≤ 1 / 2 := by
    rw [abs_of_pos ht0]
    exact ((lt_div_iff₀ hC).mp htsmall).le
  refine ⟨t, ht0, hbound, ?_⟩
  have hdifference : 0 < trialRestoredCriticalForm N p t - criticalForm (ballTrial N) :=
    (div_pos_iff_of_pos_right ht0).mp htpos
  exact sub_pos.mp hdifference

end TfcTf000.AlphaZero
end
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroCriticalSeparation
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Uniform strong-density separation for every original critical ground

F040 / TF027, original shape-proof Section 7. The actual legal fixed trial
with its paid original restoring coefficient is compared against EVERY
original full-real own-P ground. Its true first-order limit contradicts
the already-derived upper bound under an alleged strong-density ball limit.
Failure of uniform separation would select just such an actual sequence.
The final theorem has no state-convergence, radiality, compactness, energy
improvement, logarithmic-domain or ground-existence premise. The literal
L2 seminorm is obtained from the actual original density's paid L2 domain.
Fixed N>=1,p>1,q=2p; all p>2 / m=2/p<1 sectors are retained.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

/-- No actual critical original-ground sequence can approach the normalized
ball in density L2 as alpha tends to zero. This consumes the ACTUAL original
maximization, not just two moment conditions on artificial densities. -/
theorem original_critical_sequence_no_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ¬ Tendsto (fun n => massL2 (N := N)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ)) := by
  intro hlimit
  obtain ⟨t, _, ht, himprove⟩ := exists_strictly_improving_critical_trial hN hp
  have hpos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hpos⟩
  have htrial : Tendsto (fun n => (criticalTrialQuotient N p t (alpha n) - 1) / alpha n)
      atTop (𝓝 (trialRestoredCriticalForm N p t)) := by
    simpa only [Function.comp_def] using
      (criticalTrialQuotient_first_order_tendsto hN hp ht).comp hright
  have hcompare (n : ℕ) : criticalTrialQuotient N p t (alpha n) ≤
      interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) := by
    have hraw := (trialRoot_normalized_comparison (hu n) ht).2.2.2.2
    change interaction (zeroParameters N p (2 * p) (alpha n))
      (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (trialRoot N p t)) ≤
        interaction (zeroParameters N p (2 * p) (alpha n))
          (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) at hraw
    rw [criticalTrial_normalized_interaction_eq hN hp (hu n).isAdmissible ht] at hraw
    exact hraw
  let epsilon : ℝ := (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / 3
  have hepsilon : 0 < epsilon := div_pos (sub_pos.mpr himprove) (by norm_num)
  have hgap : criticalForm (ballTrial N) + 2 * epsilon < trialRestoredCriticalForm N p t := by
    dsimp only [epsilon]
    linarith
  have hlower : ∀ᶠ n in atTop,
      criticalForm (ballTrial N) + 2 * epsilon < (criticalTrialQuotient N p t (alpha n) - 1) / alpha n :=
    htrial.eventually (lt_mem_nhds hgap)
  have hupper := original_ground_critical_first_order_upper_of_ball_limit hN hp ha hu hlimit
    epsilon hepsilon
  obtain ⟨n, hnlow, hnup⟩ := (hlower.and hupper).exists
  have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right (hcompare n) 1) (hpos n).le
  linarith

/-- The uniform original-state quantifiers are derived from the forbidden
sequence. No selected branch or existence of a ground is assumed. -/
theorem original_critical_uniform_massL2_separation {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ epsilon > 0, ∃ alpha0 > 0, ∀ (alpha : ℝ) (u : Profile N),
      0 < alpha → alpha < alpha0 → IsGroundState (zeroParameters N p (2 * p) alpha) u →
        epsilon ≤ massL2 (N := N)
          (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N) := by
  classical
  by_contra hsep
  push_neg at hsep
  have hbad : ∀ n : ℕ, ∃ a : ℝ, ∃ v : Profile N,
      0 < a ∧ a < 1 / ((n : ℝ) + 1) ∧ IsGroundState (zeroParameters N p (2 * p) a) v ∧
        massL2 (N := N)
          (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) a) v) - ballTrial N) <
            1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hsep (1 / ((n : ℝ) + 1)) hn (1 / ((n : ℝ) + 1)) hn
  choose alpha u hpos hsmall hu hdist using hbad
  have hreciprocal : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto alpha atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
      hreciprocal (fun n => (hpos n).le) (fun n => (hsmall n).le)
  have hlimit : Tendsto (fun n => massL2 (N := N)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
      hreciprocal (fun n => massL2_nonneg _) (fun n => (hdist n).le)
  exact original_critical_sequence_no_ball_limit hN hp ha hu hlimit

/-- The exact library L2 seminorm, using the original critical density's
actual paid L2 membership. Projected dimensions are transported explicitly. -/
theorem original_critical_density_difference_eLpNorm_eq {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (zeroParameters N p (2 * p) alpha) u) :
    eLpNorm (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N)
      2 (lebesgue N) =
      ENNReal.ofReal (Real.sqrt (massL2 (N := N)
        (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N))) := by
  let rho : Profile N := absPow (N := N) p
    (normalizedProfile (zeroParameters N p (2 * p) alpha) u)
  have hraw := (ground_normalized_density_data hu (by rfl)).1
  have hrho : MemLp rho 2 (lebesgue N) := by exact Eq.mp (by rfl) hraw
  have hdiff := hrho.sub (ballTrial_memLp N 2)
  have hdiffR : MemLp (rho - ballTrial N) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hdiff
  have hnorm := MemLp.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : (0 : ℝ) < 2)) ENNReal.ofReal_ne_top hdiffR
  have hout : eLpNorm (rho - ballTrial N) 2 (lebesgue N) =
      ENNReal.ofReal ((massL2 (rho - ballTrial N)) ^ (2 : ℝ)⁻¹) := by
    simpa only [ENNReal.ofReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_eq_abs, Real.rpow_two, massL2] using hnorm
  change eLpNorm (rho - ballTrial N) 2 (lebesgue N) =
    ENNReal.ofReal (Real.sqrt (massL2 (rho - ballTrial N)))
  rw [hout, Real.sqrt_eq_rpow]
  simp only [one_div]

/-- The original TF027 critical conclusion: some positive epsilon and
alpha threshold work for EVERY original ground at fixed N>=1,p>1,q=2p.
This is literal strong-density L2 separation, including all m<1 sectors. -/
theorem every_original_critical_ground_uniform_density_separation {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ epsilon > 0, ∃ alpha0 > 0, ∀ (alpha : ℝ) (u : Profile N),
      0 < alpha → alpha < alpha0 → IsGroundState (zeroParameters N p (2 * p) alpha) u →
        ENNReal.ofReal epsilon ≤
          eLpNorm (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N)
            2 (lebesgue N) := by
  obtain ⟨epsilon, hepsilon, alpha0, halpha0, hsep⟩ :=
    original_critical_uniform_massL2_separation hN hp
  refine ⟨Real.sqrt epsilon, Real.sqrt_pos.mpr hepsilon, alpha0, halpha0, ?_⟩
  intro alpha u hpos hsmall hu
  rw [original_critical_density_difference_eLpNorm_eq hu]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hsep alpha u hpos hsmall hu))

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.CriticalProfileDefinitions
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The original full critical profile class and extended energy

F042 / TF029. Definitions retain the entire nonradial two-integral class,
including infinite near form and every 0 < m < 1 sector. Functions are
represented in the AE quotient, as in the original Lp domain; MemLp at m
means finite power-integral membership and asserts no Banach structure.
The old real criticalForm is used ONLY in the finite-near branch. Actual
far finiteness and agreement with the original extended functional on this
full class are distinct analytic obligations, not supplied hypotheses.
These definitions assert neither original existence nor compactness,
attainment, maximizing-limit status or any other target conclusion.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- ALL nonnegative measurable AE classes with both prescribed finite
moments; no radiality, support or finite-near condition is imposed. -/
structure DensityClass (N : ℕ) (m : ℝ) (rho : Profile N) : Prop where
  nonnegative : NonnegativeAE rho
  memLp_m : MemLp rho (ENNReal.ofReal m) (lebesgue N)
  memLp_two : MemLp rho 2 (lebesgue N)
  moment_m : localLq m rho = 1
  moment_two : massL2 rho = 1

/-- The literal nonnegative near increment integrand at alpha=0. -/
def nearIntegrand {N : ℕ} (rho : Profile N) : Profile N :=
  fun z => AlphaZero.criticalNearKernel N 0 z * AlphaZero.translationError rho z

/-- Finite near form, without adding this restriction to DensityClass. -/
def FiniteNearForm {N : ℕ} (rho : Profile N) : Prop :=
  Integrable (nearIntegrand rho) (lebesgue N)

/-- Literal minus infinity for infinite near form. On DensityClass the far
integral must still be proved finite before identifying the finite branch. -/
def extendedEnergy {N : ℕ} (rho : Profile N) : WithBot ℝ := by
  classical
  exact if FiniteNearForm rho then (AlphaZero.criticalForm rho : WithBot ℝ) else ⊥

/-- The entire nonradial variational supremum, including bottom energies. -/
def variationalSupremum (N : ℕ) (m : ℝ) : WithBot ℝ :=
  sSup {j : WithBot ℝ | ∃ rho : Profile N, DensityClass N m rho ∧ extendedEnergy rho = j}

/-- A centered radial decreasing AE representative, with no origin bound,
continuity, support or Euler equation condition. -/
def CenteredRadial {N : ℕ} (rho : Profile N) : Prop :=
  ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧
    (∀ r : ℝ, 0 < r → 0 ≤ U r) ∧
    rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U

/-- Global maximization compares with EVERY nonradial DensityClass member.
Existence of such a member is a theorem target, never a premise of the final
compactness/attainment statement. -/
def IsGlobalMaximizer (N : ℕ) (m : ℝ) (rho : Profile N) : Prop :=
  DensityClass N m rho ∧ FiniteNearForm rho ∧
    ∀ f : Profile N, DensityClass N m f → extendedEnergy f ≤ extendedEnergy rho

/-- The actual nonnegative root, insensitive to null representative changes. -/
def densityRoot {N : ℕ} (p : ℝ) (rho : Profile N) : Profile N :=
  absPow (N := N) (1 / p) rho

/-- Center the actual original by its paid canonical Schwarz AE class,
then apply the source's literal two-moment endpoint gauge. -/
def centeredNormalizedRoot (N : ℕ) (p alpha : ℝ) (u : Profile N) : Profile N :=
  AlphaZero.normalizedProfile (AlphaZero.zeroParameters N p (2 * p) alpha)
    (OriginalRearrangement.schwarzRearrangement (N := N) u)

def centeredNormalizedDensity (N : ℕ) (p alpha : ℝ) (u : Profile N) : Profile N :=
  absPow (N := N) p (centeredNormalizedRoot N p alpha u)

/-- Only the definitional finite branch; this does not prove near finiteness. -/
theorem extendedEnergy_eq_coe {N : ℕ} {rho : Profile N} (h : FiniteNearForm rho) :
    extendedEnergy rho = (AlphaZero.criticalForm rho : WithBot ℝ) := by
  classical
  simp only [extendedEnergy, if_pos h]

theorem extendedEnergy_eq_bot {N : ℕ} {rho : Profile N} (h : ¬ FiniteNearForm rho) :
    extendedEnergy rho = ⊥ := by
  classical
  simp only [extendedEnergy, if_neg h]

end TfcTf000.CriticalProfile
end
end

-- Conjectures.Tfc.Tf039.CriticalProfileGroundNormalization
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Every original ground supplies the literal centered two-moment density

F042 / TF029, Sections 1 and 3. The source gauge is unchanged. The existing
all-original-state rearrangement theorem is consumed at its actual scope,
then scalar positivity and the literal dilation formula produce a centered
radial nonincreasing density. No near-origin bound, support radius, branch
choice, continuity or equation condition is added to that radial witness.
This module does not assert original existence or subsequential compactness.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact critical density class follows from actual normalized root
moments for every nonzero real original-domain root. -/
theorem normalized_critical_density_class {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u)
    (hq : params.q = 2 * params.p) :
    DensityClass params.N (2 / params.p) (absPow params.p (AlphaZero.normalizedProfile params u)) := by
  have hw := AlphaZero.normalizedProfile_admissible hparams hu hnz
  have he : params.p * (2 / params.p) = 2 := by field_simp [hparams.p_pos.ne']
  have hr : 0 < 2 / params.p := div_pos two_pos hparams.p_pos
  refine ⟨Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) _),
    hw.density_memLp hparams hr (by rw [he]) (by rw [he]; exact hparams.q_gt_two.le),
    AlphaZero.density_memLp_two hparams hw hq.ge, ?_, ?_⟩
  · rw [AlphaZero.density_m_moment hparams.p_pos, AlphaZero.normalizedProfile_massL2 hparams hu hnz]
  · rw [AlphaZero.density_massL2, ← hq, AlphaZero.normalizedProfile_localLq hparams hu hnz]

/-- Original canonical rearrangement plus the actual positive gauge yields
an AE centered radial witness; the null origin gets the harmless value zero. -/
theorem normalized_rearranged_density_centered {params : Parameters}
    (hparams : params.IsAdmissible) {u v : Profile params.N}
    (hv : AdmissibleFunction params v) (hvz : NonzeroAE v)
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement u v) :
    CenteredRadial (absPow params.p (AlphaZero.normalizedProfile params v)) := by
  classical
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hparams.1⟩⟩
  obtain ⟨f, hf, hfnn, hvf⟩ := hrepr.target_radial
  let c := AlphaZero.normalizingAmplitude params v
  let ell := AlphaZero.normalizingRadius params v
  have hc : 0 < c := AlphaZero.normalizingAmplitude_pos hparams hv hvz
  have hell : 0 < ell := AlphaZero.normalizingRadius_pos hparams hv hvz
  let U : ℝ → ℝ := fun r => c ^ params.p * f (ell * r) ^ params.p
  have hUnn (r : ℝ) (hr : 0 < r) : 0 ≤ U r :=
    mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hfnn _ (mul_pos hell hr)) _)
  have hU : AntitoneOn U (Ioi 0) := by
    intro a ha b hb hab
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc.le params.p)
    exact Real.rpow_le_rpow (hfnn _ (mul_pos hell hb))
      (hf (mul_pos hell ha) (mul_pos hell hb) (mul_le_mul_of_nonneg_left hab hell.le)) hparams.p_pos.le
  have hpoint (x : Space params.N) (hx : x ≠ 0) :
      absPow params.p (AlphaZero.normalizedProfile params v) x = U ‖x‖ := by
    rw [absPow, AlphaZero.normalizedProfile_apply]
    change |c * v (ell • x)| ^ params.p = U ‖x‖
    rw [hvf (ell • x) (smul_ne_zero hell.ne' hx), norm_smul, Real.norm_eq_abs, abs_of_pos hell]
    have hfx : 0 ≤ f (ell * ‖x‖) := hfnn _ (mul_pos hell (norm_pos_iff.mpr hx))
    rw [abs_of_nonneg (mul_nonneg hc.le hfx), Real.mul_rpow hc.le hfx]
  have hne : ∀ᵐ x ∂lebesgue params.N, x ≠ (0 : Space params.N) := by
    simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  refine ⟨U, hU, hUnn, ?_⟩
  filter_upwards [hne] with x hx
  simpa only [OriginalRearrangement.radialRepresentative, if_neg hx] using hpoint x hx

/-- BOTH original unit-density integrals are paid for EVERY ground choice. -/
theorem every_original_centered_density_class {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    DensityClass N (2 / p) (centeredNormalizedDensity N p alpha u) := by
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hclass := normalized_critical_density_class hv.isAdmissible
    hv.isPohozaevCompetitor.1 hv.isPohozaevCompetitor.2.1 rfl
  exact Eq.mp (by rfl) hclass

/-- Every actual original ground is centered by the paid canonical AE class,
not by a barycenter or a chosen radial ground branch. -/
theorem every_original_centered_density_radial {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    CenteredRadial (centeredNormalizedDensity N p alpha u) := by
  have hrepr := OriginalRearrangement.original_ground_rearrangement hu
  have hrad := normalized_rearranged_density_centered hrepr.1.isAdmissible
    hrepr.1.isPohozaevCompetitor.1 hrepr.1.isPohozaevCompetitor.2.1 hrepr.2.1
  exact Eq.mp (by rfl) hrad

end TfcTf000.CriticalProfile
end
end

-- Conjectures.Tfc.Tf039.CriticalProfileRadialEnvelope
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual two-moment radial envelopes and null exceptional radii

F042 / TF029, original (1.3) and Section 3. The pointwise positive-radius
bounds are obtained from the literal ball volume and the actual power
integrals. No pointwise bound at the origin is imposed. A countable set
of radii pulls back to a null set of Euclidean spheres for EVERY N >= 1.
These are the missing inputs to the already staged real-radius Helly
selection; extraction and strong convergence are separate consumers.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The actual Euclidean ball volume, with the original unit-ball constant. -/
theorem ball_real_eq {N : ℕ} {R : ℝ} (hR : 0 < R) :
    (lebesgue N).real (Metric.ball (0 : Space N) R) =
      R ^ N * AlphaZero.unitVolume N := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hR
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), AlphaZero.unitVolume]
    using congrArg ENNReal.toReal h

/-- Formula (1.3), written using the literal positive finite ball volume. -/
def radialEnvelope (N : ℕ) (r R : ℝ) : ℝ :=
  (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (1 / r)

theorem ball_real_pos {N : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  rw [ball_real_eq hR]
  exact mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)

/-- Monotonicity pays a lower bound on the ACTUAL power integral on B_R.
Null representatives and the exceptional origin are handled explicitly. -/
theorem radial_power_integral_bound {N : ℕ} {r R : ℝ} {rho : Profile N}
    {U : ℝ → ℝ} (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) ≤ localLq r rho := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hp : Integrable (absPow r rho) (lebesgue N) := by
    change Integrable (fun x : Space N => |rho x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hmem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hc : IntegrableOn (fun _ : Space N => U R ^ r)
      (Metric.ball (0 : Space N) R) (lebesgue N) :=
    integrableOn_const measure_ball_lt_top.ne
  have hi := hc.integrable_indicator measurableSet_ball
  have hpoint : (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) ≤ᵐ[lebesgue N]
      absPow r rho := by
    filter_upwards [hne, hrepr] with x hxne hxrep
    by_cases hx : x ∈ Metric.ball (0 : Space N) R
    · rw [indicator_of_mem hx]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [absPow, hxrep, OriginalRearrangement.radialRepresentative, if_neg hxne,
        abs_of_nonneg (hnonneg _ hxpos)]
      exact Real.rpow_le_rpow (hnonneg _ hR) (hanti hxpos hR hxR.le) hr.le
    · rw [indicator_of_notMem hx]
      exact Real.rpow_nonneg (abs_nonneg _) _
  calc
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) =
        ∫ x, (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) x ∂lebesgue N := by
      rw [integral_indicator_const (U R ^ r) measurableSet_ball, smul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∫ x, absPow r rho x ∂lebesgue N := integral_mono_ae hi hp hpoint
    _ = localLq r rho := rfl

/-- Finite power integral at most one gives the literal original envelope. -/
theorem radial_le_envelope {N : ℕ} {r R : ℝ} {rho : Profile N} {U : ℝ → ℝ}
    (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N)) (hmoment : localLq r rho ≤ 1)
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ≤ radialEnvelope N r R := by
  have hvol := ball_real_pos (N := N) hR
  have hpower : U R ^ r ≤ 1 / (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    (le_div_iff₀ hvol).2 ((radial_power_integral_bound hN hr hR hmem hanti hnonneg hrepr).trans hmoment)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hnonneg R hR) r) hpower
    (inv_nonneg.mpr hr.le)
  simpa only [one_div, Real.rpow_rpow_inv (hnonneg R hR) hr.ne',
    ball_real_eq hR, radialEnvelope] using hroot

/-- BOTH bounds in (1.3), retaining the whole 0 < m < 2 range. -/
theorem DensityClass.radial_envelopes {N : ℕ} {m : ℝ} {rho : Profile N} {U : ℝ → ℝ}
    (hrho : DensityClass N m rho) (hN : 1 ≤ N) (hm : 0 < m)
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N m R ∧ U R ≤ radialEnvelope N 2 R := by
  intro R hR
  constructor
  · exact radial_le_envelope hN hm hR hrho.memLp_m hrho.moment_m.le hanti hnonneg hrepr
  · apply radial_le_envelope hN (by norm_num) hR
      (show MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) by simpa using hrho.memLp_two)
      _ hanti hnonneg hrepr
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hrho.moment_two.le

/-- Every original state supplies the same source envelope, without selecting
one favorable state or assuming finite-alpha existence. -/
theorem every_original_ground_radial_envelopes {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hp : 1 < p) (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ R : ℝ, 0 < R → 0 ≤ U R) ∧
      centeredNormalizedDensity N p alpha u =ᵐ[lebesgue N]
        OriginalRearrangement.radialRepresentative (N := N) U ∧
      ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N (2 / p) R ∧ U R ≤ radialEnvelope N 2 R := by
  obtain ⟨U, hanti, hnonneg, hrepr⟩ := every_original_centered_density_radial hu
  have hclass := every_original_centered_density_class hu
  refine ⟨U, hanti, hnonneg, hrepr, ?_⟩
  exact hclass.radial_envelopes hu.isAdmissible.1 (div_pos two_pos (lt_trans zero_lt_one hp))
    hanti hnonneg hrepr

/-- A countable exceptional set of radial discontinuities is genuinely null
in the original spatial Lebesgue measure, including N = 1. -/
theorem countable_radii_null {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    lebesgue N ((fun x : Space N => ‖x‖) ⁻¹' E) = 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hset : ((fun x : Space N => ‖x‖) ⁻¹' E) =
      ⋃ r ∈ E, Metric.sphere (0 : Space N) r := by
    ext x
    simp only [mem_preimage, mem_iUnion, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hx
      exact ⟨‖x‖, hx, rfl⟩
    · rintro ⟨r, hr, hx⟩
      rw [hx]
      exact hr
  rw [hset]
  exact (measure_biUnion_null_iff hE).2 (fun r _ => Measure.addHaar_sphere (lebesgue N) 0 r)

theorem ae_norm_not_mem_countable {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    ∀ᵐ x ∂lebesgue N, ‖x‖ ∉ E :=
  measure_eq_zero_iff_ae_notMem.mp (countable_radii_null hN hE)

end TfcTf000.CriticalProfile
end
end

-- Conjectures.Tfc.Tf039.CriticalProfileHelly
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-radius Helly extraction

F042 / TF029, original Sections 1 and 3. The classical monotone-function
selection is paid using compact countable products at positive rational
radii, a real right-supremum extension and the countable discontinuities
of antitone functions. Convergence is a CONCLUSION. Bounds and antitonicity
are the source's radial-envelope inputs, which the actual original-state
consumer must separately pay. No original ground existence, maximizing
limit, spatial compactness or analytic Helly oracle is assumed here.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace TfcTf000.CriticalProfile

abbrev PositiveRat := {q : ℚ // 0 < q}

private def rightValues (g : PositiveRat → ℝ) (r : ℝ) : Set ℝ :=
  {v | ∃ q : PositiveRat, r < (q.1 : ℝ) ∧ g q = v}

private theorem rightValues_nonempty (g : PositiveRat → ℝ) {r : ℝ} (hr : 0 < r) :
    (rightValues g r).Nonempty := by
  obtain ⟨q, hrq, hqr⟩ := exists_rat_btwn (lt_add_one r)
  have hq : 0 < q := by exact_mod_cast hr.trans hrq
  exact ⟨g ⟨q, hq⟩, ⟨⟨q, hq⟩, hrq, rfl⟩⟩

private theorem rightValues_bddAbove {g : PositiveRat → ℝ} (hg : Antitone g)
    {r : ℝ} (hr : 0 < r) : BddAbove (rightValues g r) := by
  obtain ⟨q, hhalfq, hqr⟩ := exists_rat_btwn (half_lt_self hr)
  have hq : 0 < q := by exact_mod_cast (half_pos hr).trans hhalfq
  refine ⟨g ⟨q, hq⟩, ?_⟩
  rintro v ⟨s, hrs, rfl⟩
  apply hg
  change q ≤ s.1
  exact_mod_cast (hqr.trans hrs).le

/-- The common subsequence is first selected at EVERY positive rational radius. -/
theorem rational_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ g : PositiveRat → ℝ,
      Antitone g ∧ (∀ q, 0 ≤ g q) ∧
      ∀ q : PositiveRat, Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
  classical
  choose C hC using (fun q : PositiveRat => hbound (q.1 : ℝ) (by exact_mod_cast q.2))
  let seq : ℕ → PositiveRat → ℝ := fun n q => f n (q.1 : ℝ)
  let K : Set (PositiveRat → ℝ) := {v | ∀ q, v q ∈ Icc 0 (C q)}
  have hcompact : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmember (n : ℕ) : seq n ∈ K := fun q =>
    ⟨hnonneg n (q.1 : ℝ) (by exact_mod_cast q.2), hC q n⟩
  obtain ⟨g, hg, sigma, hsigma, hlim⟩ := hcompact.tendsto_subseq (x := seq) hmember
  have hq (q : PositiveRat) :
      Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
    simpa only [Function.comp_def, seq] using ((continuous_apply q).tendsto g).comp hlim
  have hganti : Antitone g := by
    intro a b hab
    apply le_of_tendsto_of_tendsto' (hq b) (hq a)
    intro n
    exact hanti (sigma n) (by
      change (0 : ℝ) < (a.1 : ℝ)
      exact_mod_cast a.2) (by
      change (0 : ℝ) < (b.1 : ℝ)
      exact_mod_cast b.2)
      (by
        have hrat : a.1 ≤ b.1 := hab
        exact_mod_cast hrat)
  exact ⟨sigma, hsigma, g, hganti, fun q => (hg q).1, hq⟩

/-- Genuine real-radius Helly theorem: the exceptional set is proved
countable and the SAME rationally selected subsequence converges everywhere
else. Only explicit source monotonicity/local bounds are inputs. -/
theorem positive_radius_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ F : ℝ → ℝ,
      AntitoneOn F (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ F r) ∧
      Set.Countable {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt F (Ioi 0) r} ∧
      ∀ r : ℝ, 0 < r → ContinuousWithinAt F (Ioi 0) r →
        Tendsto (fun n => f (sigma n) r) atTop (𝓝 (F r)) := by
  obtain ⟨sigma, hsigma, g, hganti, hgnonneg, hq⟩ :=
    rational_helly_subsequence hanti hnonneg hbound
  let F : ℝ → ℝ := fun r => sSup (rightValues g r)
  have hFanti : AntitoneOn F (Ioi 0) := by
    intro a ha b hb hab
    apply csSup_le_csSup (rightValues_bddAbove hganti ha) (rightValues_nonempty g hb)
    rintro v ⟨q, hbq, heq⟩
    exact ⟨q, hab.trans_lt hbq, heq⟩
  have hFnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ F r := by
    obtain ⟨v, q, hrq, rfl⟩ := rightValues_nonempty g hr
    exact (hgnonneg q).trans (le_csSup (rightValues_bddAbove hganti hr) ⟨q, hrq, rfl⟩)
  refine ⟨sigma, hsigma, F, hFanti, hFnonneg, ?_, ?_⟩
  · simpa only [mem_Ioi] using hFanti.countable_not_continuousWithinAt
  · intro r hr hcontinuity
    have hcont : ContinuousAt F r := hcontinuity.continuousAt (isOpen_Ioi.mem_nhds hr)
    apply tendsto_order.mpr
    constructor
    · intro a har
      obtain ⟨v, ⟨q, hrq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup (rightValues_nonempty g hr) har
      have hqpos : 0 < (q.1 : ℝ) := by exact_mod_cast q.2
      filter_upwards [(hq q).eventually (lt_mem_nhds haq)] with n hn
      exact hn.trans_le (hanti (sigma n) hr hqpos hrq.le)
    · intro b hrb
      have hnear : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s ∧ s < r ∧ F s < b := by
        have hp : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s :=
          (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
        have hf : ∀ᶠ s : ℝ in 𝓝[<] r, F s < b :=
          (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hrb)
        filter_upwards [hp, self_mem_nhdsWithin, hf] with s hs hsr hfs
        exact ⟨hs, hsr, hfs⟩
      obtain ⟨s, hs, hsr, hfs⟩ := hnear.exists
      obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
      have hqpos : 0 < q := by exact_mod_cast hs.trans hsq
      let qp : PositiveRat := ⟨q, hqpos⟩
      have hgb : g qp < b :=
        (le_csSup (rightValues_bddAbove hganti hs) (show g qp ∈ rightValues g s from
          ⟨qp, hsq, rfl⟩)).trans_lt hfs
      filter_upwards [(hq qp).eventually (gt_mem_nhds hgb)] with n hn
      exact (hanti (sigma n) (by
        change (0 : ℝ) < (q : ℝ)
        exact_mod_cast hqpos) hr hqr.le).trans_lt hn

end TfcTf000.CriticalProfile
end
end

end TF075Prior
