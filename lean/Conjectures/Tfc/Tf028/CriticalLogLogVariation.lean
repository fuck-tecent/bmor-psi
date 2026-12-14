import Conjectures.Tfc.Tf028.AlphaZeroTrialVariation
import Conjectures.Tfc.Tf028.CriticalLogFarPotential
import Conjectures.Tfc.Tf028.CriticalLogFreeEnergy
import Conjectures.Tfc.Tf028.CriticalProfilePositivePowerJet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The actual logarithmic mixed form and finite-set variation

F045 / TF028, original Section 4. Actual signed L1/log-moment product
majorants pay the far part; the frozen L1/Lbeta Young criterion pays the
near part. The true mixed log pair, Fubini coefficient and quadratic law
then give the genuine derivative at zero. Boundedness of the internal
indicator test is not a restriction on the full competitor class.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def logMixedPairEnergy {N : ℕ} (f g : Profile N) : ℝ :=
  AlphaZero.pairEnergy (fun z : Space N => -Real.log ‖z‖) f g

/-- Signed far-pair finiteness uses both actual logarithmic moments. -/
theorem far_pair_integrable_of_log_moments {N : ℕ} {f g : Profile N}
    (hf1 : Integrable f (lebesgue N)) (hg1 : Integrable g (lebesgue N))
    (hflog : FiniteLogMoment f) (hglog : FiniteLogMoment g) :
    Integrable (AlphaZero.pairIntegrand (farLogKernel N) f g)
      ((lebesgue N).prod (lebesgue N)) := by
  have hmajor : Integrable (fun z : Space N × Space N =>
      ‖Real.log (2 + ‖z.1‖) * f z.1‖ * ‖g z.2‖ +
        ‖f z.1‖ * ‖Real.log (2 + ‖z.2‖) * g z.2‖)
      ((lebesgue N).prod (lebesgue N)) :=
    ((hflog.norm.mul_prod hg1.norm).add (hf1.norm.mul_prod hglog.norm)).congr
      (Eventually.of_forall fun _ => rfl)
  have hmeas : AEStronglyMeasurable (AlphaZero.pairIntegrand (farLogKernel N) f g)
      ((lebesgue N).prod (lebesgue N)) :=
    (hf1.aestronglyMeasurable.comp_fst.mul
      (((farLogKernel_continuous N).measurable.comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable)).mul
      hg1.aestronglyMeasurable.comp_snd
  apply hmajor.mono' hmeas
  apply Eventually.of_forall
  intro z
  have hxw : 0 ≤ Real.log (2 + ‖z.1‖) :=
    Real.log_nonneg (by linarith only [norm_nonneg z.1])
  have hyw : 0 ≤ Real.log (2 + ‖z.2‖) :=
    Real.log_nonneg (by linarith only [norm_nonneg z.2])
  have hKn : ‖farLogKernel N (z.1 - z.2)‖ = farLogKernel N (z.1 - z.2) :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (farLogKernel_nonneg N _))
  have hxwn : ‖Real.log (2 + ‖z.1‖) * f z.1‖ =
      Real.log (2 + ‖z.1‖) * ‖f z.1‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hxw]
  have hywn : ‖Real.log (2 + ‖z.2‖) * g z.2‖ =
      Real.log (2 + ‖z.2‖) * ‖g z.2‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hyw]
  change ‖f z.1 * farLogKernel N (z.1 - z.2) * g z.2‖ ≤ _
  rw [norm_mul, norm_mul, hKn, hxwn, hywn]
  calc
    _ ≤ ‖f z.1‖ * (Real.log (2 + ‖z.1‖) + Real.log (2 + ‖z.2‖)) * ‖g z.2‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (farLogKernel_sub_le_log_weights z.1 z.2)
          (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- Actual full signed log-pair integrability, with the true beta>1
near criterion and genuine log moments; no mass or sign restriction. -/
theorem log_pair_integrable_of_log_moments {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {f g : Profile N}
    (hf1 : MemLp f 1 (lebesgue N))
    (hfb : MemLp f (ENNReal.ofReal beta) (lebesgue N))
    (hg1 : MemLp g 1 (lebesgue N))
    (hgb : MemLp g (ENNReal.ofReal beta) (lebesgue N))
    (hflog : FiniteLogMoment f) (hglog : FiniteLogMoment g) :
    Integrable (AlphaZero.pairIntegrand (fun z : Space N => -Real.log ‖z‖) f g)
      ((lebesgue N).prod (lebesgue N)) := by
  have hn := TfcTf000.CriticalLog.near_pair_integrable hN hb hf1 hfb hg1 hgb
  have hf := far_pair_integrable_of_log_moments
    (memLp_one_iff_integrable.mp hf1) (memLp_one_iff_integrable.mp hg1) hflog hglog
  apply (hn.sub hf).congr
  apply Eventually.of_forall
  intro z
  change f z.1 * nearLogKernel N (z.1 - z.2) * g z.2 -
      f z.1 * farLogKernel N (z.1 - z.2) * g z.2 =
    f z.1 * (-Real.log ‖z.1 - z.2‖) * g z.2
  rw [← nearLogKernel_sub_farLogKernel N (z.1 - z.2)]
  ring

/-- A finite bounded indicator pays its logarithmic moment directly. -/
theorem densityIndicator_finite_log_moment {N : ℕ} {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R) :
    FiniteLogMoment (CriticalProfile.densityIndicator S) := by
  classical
  have hb1 : Integrable (CriticalProfile.densityIndicator S) (lebesgue N) :=
    memLp_one_iff_integrable.mp (CriticalProfile.densityIndicator_memLp hS hSf 1)
  have hw : Measurable (fun x : Space N => Real.log (2 + ‖x‖)) :=
    (measurable_const.add measurable_norm).log
  have hmeas : AEStronglyMeasurable
      (fun x : Space N => Real.log (2 + ‖x‖) * CriticalProfile.densityIndicator S x)
      (lebesgue N) := hw.aestronglyMeasurable.mul hb1.aestronglyMeasurable
  apply (hb1.norm.const_mul (Real.log (2 + |R|))).mono' hmeas
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ S
  · have hwx : 0 ≤ Real.log (2 + ‖x‖) :=
      Real.log_nonneg (by linarith only [norm_nonneg x])
    have hlog : Real.log (2 + ‖x‖) ≤ Real.log (2 + |R|) :=
      Real.log_le_log (by positivity)
        (by linarith only [hbounded x hx, le_abs_self R])
    simpa only [CriticalProfile.densityIndicator, indicator_of_mem hx,
      mul_one, norm_one, Real.norm_eq_abs, abs_of_nonneg hwx] using hlog
  · simp only [CriticalProfile.densityIndicator, indicator_of_notMem hx,
      mul_zero, norm_zero]
    exact le_rfl

/-- The exact totalized scalar law claims no product finiteness by itself. -/
theorem logPairEnergy_amplitude {N : ℕ} (c : ℝ) (f : Profile N) :
    logPairEnergy (P2Mass.amplitude c f) = c ^ 2 * logPairEnergy f := by
  change (∫ z, (c * f z.1) * (-Real.log ‖z.1 - z.2‖) * (c * f z.2)
    ∂(lebesgue N).prod (lebesgue N)) = _
  calc
    _ = ∫ z, c ^ 2 * (f z.1 * (-Real.log ‖z.1 - z.2‖) * f z.2)
        ∂(lebesgue N).prod (lebesgue N) :=
      integral_congr_ae (Eventually.of_forall fun z => by ring)
    _ = _ := integral_const_mul _ _

private theorem logKernel_even {N : ℕ} (z : Space N) :
    -Real.log ‖-z‖ = -Real.log ‖z‖ := by rw [norm_neg]

/-- The actual logarithmic quadratic law, after all four signed pairs
have been proved integrable on the original Lebesgue product. -/
theorem logPairEnergy_indicator_quadratic {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hlog : FiniteLogMoment rho) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R) (t : ℝ) :
    logPairEnergy (CriticalProfile.indicatorPerturbation rho S t) =
      logPairEnergy rho + 2 * t * logMixedPairEnergy rho (CriticalProfile.densityIndicator S) +
        t ^ 2 * logPairEnergy (CriticalProfile.densityIndicator S) := by
  let K : Profile N := fun z => -Real.log ‖z‖
  let b : Profile N := CriticalProfile.densityIndicator S
  have hb1 : MemLp b 1 (lebesgue N) := CriticalProfile.densityIndicator_memLp hS hSf 1
  have hbb : MemLp b (ENNReal.ofReal beta) (lebesgue N) :=
    CriticalProfile.densityIndicator_memLp hS hSf _
  have hblog : FiniteLogMoment b := densityIndicator_finite_log_moment hS hSf hbounded
  have hff := log_pair_integrable_of_log_moments hN hb h1 hbeta h1 hbeta hlog hlog
  have hfb := log_pair_integrable_of_log_moments hN hb h1 hbeta hb1 hbb hlog hblog
  have hbf := log_pair_integrable_of_log_moments hN hb hb1 hbb h1 hbeta hblog hlog
  have hbb' := log_pair_integrable_of_log_moments hN hb hb1 hbb hb1 hbb hblog hblog
  have hexp : AlphaZero.pairIntegrand K (CriticalProfile.indicatorPerturbation rho S t)
      (CriticalProfile.indicatorPerturbation rho S t) =
      fun z => AlphaZero.pairIntegrand K rho rho z + t * AlphaZero.pairIntegrand K rho b z +
        t * AlphaZero.pairIntegrand K b rho z + t ^ 2 * AlphaZero.pairIntegrand K b b z := by
    funext z
    change (rho z.1 + t * b z.1) * K (z.1 - z.2) * (rho z.2 + t * b z.2) = _
    dsimp only [AlphaZero.pairIntegrand]
    ring
  have hsum1 : Integrable (fun z : Space N × Space N =>
      AlphaZero.pairIntegrand K rho rho z + t * AlphaZero.pairIntegrand K rho b z)
      ((lebesgue N).prod (lebesgue N)) :=
    (hff.add (hfb.const_mul t)).congr (Eventually.of_forall fun _ => rfl)
  have hsum2 : Integrable (fun z : Space N × Space N =>
      AlphaZero.pairIntegrand K rho rho z + t * AlphaZero.pairIntegrand K rho b z +
        t * AlphaZero.pairIntegrand K b rho z) ((lebesgue N).prod (lebesgue N)) :=
    (hsum1.add (hbf.const_mul t)).congr (Eventually.of_forall fun _ => rfl)
  change (∫ z, AlphaZero.pairIntegrand K (CriticalProfile.indicatorPerturbation rho S t)
    (CriticalProfile.indicatorPerturbation rho S t) z ∂(lebesgue N).prod (lebesgue N)) = _
  rw [hexp]
  rw [integral_add hsum2 (hbb'.const_mul (t ^ 2)),
    integral_add hsum1 (hbf.const_mul t), integral_add hff (hfb.const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul]
  change AlphaZero.pairEnergy K rho rho + t * AlphaZero.pairEnergy K rho b +
      t * AlphaZero.pairEnergy K b rho + t ^ 2 * AlphaZero.pairEnergy K b b = _
  rw [AlphaZero.pairEnergy_even_swap logKernel_even rho b]
  change logPairEnergy rho + t * logMixedPairEnergy rho b +
    t * logMixedPairEnergy rho b + t ^ 2 * logPairEnergy b = _
  ring

/-- Literal Fubini pays the potential coefficient on the internal finite
bounded test set, before any continuity or height conclusion is used. -/
theorem logMixedPairEnergy_indicator_eq_setPotential {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hlog : FiniteLogMoment rho) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R) :
    IntegrableOn (logPotential rho) S (lebesgue N) ∧
      logMixedPairEnergy rho (CriticalProfile.densityIndicator S) =
        ∫ x in S, logPotential rho x ∂lebesgue N := by
  classical
  let b : Profile N := CriticalProfile.densityIndicator S
  let F : Space N × Space N → ℝ := fun z =>
    b z.1 * ((-Real.log ‖z.1 - z.2‖) * rho z.2)
  have hb1 : MemLp b 1 (lebesgue N) := CriticalProfile.densityIndicator_memLp hS hSf 1
  have hbb : MemLp b (ENNReal.ofReal beta) (lebesgue N) :=
    CriticalProfile.densityIndicator_memLp hS hSf _
  have hblog : FiniteLogMoment b := densityIndicator_finite_log_moment hS hSf hbounded
  have hcross := log_pair_integrable_of_log_moments hN hb hb1 hbb h1 hbeta hblog hlog
  have hF : Integrable F ((lebesgue N).prod (lebesgue N)) :=
    hcross.congr (Eventually.of_forall fun z => by
      change b z.1 * (-Real.log ‖z.1 - z.2‖) * rho z.2 =
        b z.1 * ((-Real.log ‖z.1 - z.2‖) * rho z.2)
      ring)
  have hrow (x : Space N) :
      (∫ y, F (x, y) ∂lebesgue N) = S.indicator (logPotential rho) x := by
    change (∫ y, b x * ((-Real.log ‖x - y‖) * rho y) ∂lebesgue N) = _
    rw [integral_const_mul]
    by_cases hx : x ∈ S
    · simp only [b, CriticalProfile.densityIndicator, indicator_of_mem hx,
        one_mul, logPotential]
    · simp only [b, CriticalProfile.densityIndicator, indicator_of_notMem hx, zero_mul]
  have hI : Integrable (S.indicator (logPotential rho)) (lebesgue N) :=
    hF.integral_prod_left.congr (Eventually.of_forall hrow)
  refine ⟨(integrable_indicator_iff hS).mp hI, ?_⟩
  rw [logMixedPairEnergy, ← AlphaZero.pairEnergy_even_swap logKernel_even rho b]
  calc
    AlphaZero.pairEnergy (fun z : Space N => -Real.log ‖z‖) b rho =
        ∫ z, F z ∂(lebesgue N).prod (lebesgue N) :=
      integral_congr_ae (Eventually.of_forall fun z => by
        change b z.1 * (-Real.log ‖z.1 - z.2‖) * rho z.2 =
          b z.1 * ((-Real.log ‖z.1 - z.2‖) * rho z.2)
        ring)
    _ = ∫ x, ∫ y, F (x, y) ∂lebesgue N ∂lebesgue N := integral_prod _ hF
    _ = ∫ x, S.indicator (logPotential rho) x ∂lebesgue N :=
      integral_congr_ae (Eventually.of_forall hrow)
    _ = _ := integral_indicator hS

/-- The actual full-integral path has its true derivative at zero. -/
theorem logPairEnergy_indicator_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hlog : FiniteLogMoment rho) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R) :
    HasDerivAt (fun t => logPairEnergy (CriticalProfile.indicatorPerturbation rho S t))
      (2 * ∫ x in S, logPotential rho x ∂lebesgue N) 0 := by
  have hcross := (logMixedPairEnergy_indicator_eq_setPotential hN hb h1 hbeta hlog
    hS hSf hbounded).2
  let L : ℝ := logMixedPairEnergy rho (CriticalProfile.densityIndicator S)
  let B : ℝ := logPairEnergy (CriticalProfile.densityIndicator S)
  have hpoly : HasDerivAt
      (fun t : ℝ => logPairEnergy rho + 2 * t * L + t ^ 2 * B) (2 * L) 0 := by
    have h := ((hasDerivAt_const 0 (logPairEnergy rho)).add
      ((hasDerivAt_id 0).const_mul (2 * L))).add (((hasDerivAt_id 0).pow 2).mul_const B)
    change HasDerivAt
      (fun t : ℝ => logPairEnergy rho + 2 * L * t + t ^ 2 * B)
      (0 + 2 * L * 1 + (2 : ℝ) * (0 : ℝ) ^ (2 - 1 : ℕ) * 1 * B) 0 at h
    have h' : HasDerivAt
        (fun t : ℝ => logPairEnergy rho + 2 * L * t + t ^ 2 * B) (2 * L) 0 := by
      convert h using 1 <;> first | rfl | norm_num
    have heq : (fun t : ℝ => logPairEnergy rho + 2 * L * t + t ^ 2 * B) =
        (fun t : ℝ => logPairEnergy rho + 2 * t * L + t ^ 2 * B) := by
      funext t
      ring
    rw [heq] at h'
    exact h'
  have hactual : HasDerivAt
      (fun t => logPairEnergy (CriticalProfile.indicatorPerturbation rho S t)) (2 * L) 0 :=
    hpoly.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      logPairEnergy_indicator_quadratic hN hb h1 hbeta hlog hS hSf hbounded t)
  simpa only [L, hcross] using hactual

end TfcTf000.CriticalLog
