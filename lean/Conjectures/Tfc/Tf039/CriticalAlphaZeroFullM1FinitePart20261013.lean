import Conjectures.Tfc.Tf039.AlphaZeroCriticalUpperLimit
import Conjectures.Tfc.Tf039.AlphaZeroMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.WithBot
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Full M1 finite-part prerequisite for the original TF-039 endpoint

Source-only draft. The full nonnegative L1/L2 comparison class includes
infinite near form; its value is bottom in that case. The bounded far form,
finite real supremum bounds, exact Gamma coefficient and original p=2,q=4
normalization/positive-alpha identity are proved here without a supplied
limit, maximizing subsequence, finite zero-alpha form, or selected branch.

This is the finite-part/supremum prerequisite. Attainment, strict rough-height
uniqueness and every-original-state maximizing capture remain unpaid; this
file does not claim TF-039 completion or any new TF-011/DN result.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- The logarithmic Gamma derivative appearing in the original statement. -/
def gammaLogDerivative (s : ℝ) : ℝ := deriv Real.Gamma s / Real.Gamma s

def kappa (N : ℕ) : ℝ :=
  -(gammaLogDerivative ((N : ℝ) / 2) + gammaLogDerivative 1) / 2 - Real.log 2

private theorem gamma_differentiableAt_pos {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ Real.Gamma s := by
  apply Real.differentiableAt_Gamma
  intro n
  exact ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hs)

/-- Compute the already accepted smooth coefficient, rather than supplying a jet. -/
theorem firstCoefficient_eq_kappa {N : ℕ} (hN : 1 ≤ N) :
    AlphaZero.firstCoefficient N = kappa N := by
  have hn : 0 < (N : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hg := gamma_differentiableAt_pos (half_pos hn)
  have hg1 := gamma_differentiableAt_pos (by norm_num : (0 : ℝ) < 1)
  have harg : HasDerivAt (fun a : ℝ => ((N : ℝ) - a) / 2) (-1 / 2) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_sub (N : ℝ)).div_const (2 : ℝ)
      using 1 <;> rfl
  have harg1 : HasDerivAt (fun a : ℝ => 1 + a / 2) (1 / 2) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).div_const (2 : ℝ)).const_add (1 : ℝ)
      using 1 <;> rfl
  have houter : HasDerivAt Real.Gamma (deriv Real.Gamma ((N : ℝ) / 2))
      (((N : ℝ) - (0 : ℝ)) / 2) := by
    simpa only [sub_zero] using hg.hasDerivAt
  have houter1 : HasDerivAt Real.Gamma (deriv Real.Gamma 1) (1 + (0 : ℝ) / 2) := by
    simpa only [zero_div, add_zero] using hg1.hasDerivAt
  have hnum : HasDerivAt (fun a : ℝ => Real.Gamma (((N : ℝ) - a) / 2))
      (deriv Real.Gamma ((N : ℝ) / 2) * (-1 / 2)) 0 := by
    simpa only [Function.comp_def] using houter.comp (h := fun a : ℝ => ((N : ℝ) - a) / 2) 0 harg
  have hgamma1 : HasDerivAt (fun a : ℝ => Real.Gamma (1 + a / 2))
      (deriv Real.Gamma 1 * (1 / 2)) 0 := by
    simpa only [Function.comp_def] using houter1.comp (h := fun a : ℝ => 1 + a / 2) 0 harg1
  have hpow : HasDerivAt (fun a : ℝ => (2 : ℝ) ^ a) (Real.log 2) 0 := by
    simpa using (Real.hasStrictDerivAt_const_rpow two_pos (0 : ℝ)).hasDerivAt
  have hden : HasDerivAt (fun a : ℝ =>
      Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ a * Real.Gamma (1 + a / 2))
      (Real.Gamma ((N : ℝ) / 2) * Real.log 2 +
        Real.Gamma ((N : ℝ) / 2) * (deriv Real.Gamma 1 * (1 / 2))) 0 := by
    have hdenRaw := (hpow.const_mul (Real.Gamma ((N : ℝ) / 2))).mul hgamma1
    have hdenFun :
        ((fun a : ℝ => Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ a) *
          (fun a : ℝ => Real.Gamma (1 + a / 2))) =
        (fun a : ℝ =>
          Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ a * Real.Gamma (1 + a / 2)) := by
      funext a
      rfl
    rw [hdenFun] at hdenRaw
    simpa only [Real.rpow_zero, zero_div, add_zero,
      Real.Gamma_one, mul_one] using hdenRaw
  have hgn : Real.Gamma ((N : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (half_pos hn)).ne'
  have hden0 : Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ (0 : ℝ) *
      Real.Gamma (1 + (0 : ℝ) / 2) ≠ 0 := by
    simpa only [Real.rpow_zero, mul_one, zero_div, add_zero, Real.Gamma_one] using hgn
  have hd : deriv (AlphaZero.kernelMassFactor N) 0 =
      ((deriv Real.Gamma ((N : ℝ) / 2) * (-1 / 2)) * Real.Gamma ((N : ℝ) / 2) -
        Real.Gamma ((N : ℝ) / 2) *
          (Real.Gamma ((N : ℝ) / 2) * Real.log 2 +
            Real.Gamma ((N : ℝ) / 2) * (deriv Real.Gamma 1 * (1 / 2)))) /
        Real.Gamma ((N : ℝ) / 2) ^ 2 := by
    have hquotFun :
        ((fun a : ℝ => Real.Gamma (((N : ℝ) - a) / 2)) /
          (fun a : ℝ =>
            Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ a * Real.Gamma (1 + a / 2))) =
        AlphaZero.kernelMassFactor N := by
      funext a
      simp only [AlphaZero.kernelMassFactor, Pi.div_apply]
    have hdRaw := (hnum.div hden hden0).deriv
    rw [hquotFun] at hdRaw
    simpa only [sub_zero, Real.rpow_zero, mul_one, zero_div, add_zero,
      Real.Gamma_one] using hdRaw
  rw [AlphaZero.firstCoefficient, hd]
  unfold kappa gammaLogDerivative
  rw [Real.Gamma_one]
  field_simp [hgn]
  <;> ring

/-- Exactly M1 up to AE representatives; no radial or finite-form restriction. -/
structure FullUnitDensity {N : ℕ} (rho : Profile N) : Prop where
  nonnegative : NonnegativeAE rho
  memLp_one : MemLp rho 1 (lebesgue N)
  memLp_two : MemLp rho 2 (lebesgue N)
  mass : (∫ x, rho x ∂lebesgue N) = 1
  square : massL2 rho = 1

/-- Every literal measurable M1 competitor belongs to the AE comparison class.
The two nonzero unit moments themselves force integrability; none is supplied. -/
theorem fullUnitDensity_of_measurable_unit_moments {N : ℕ} {rho : Profile N}
    (hmeas : Measurable rho) (hpos : ∀ x, 0 ≤ rho x)
    (hmass : (∫ x, rho x ∂lebesgue N) = 1)
    (hsquare : (∫ x, rho x ^ 2 ∂lebesgue N) = 1) :
    FullUnitDensity rho := by
  have hi : Integrable rho (lebesgue N) :=
    Integrable.of_integral_ne_zero (by rw [hmass]; norm_num)
  have hisq : Integrable (fun x => rho x ^ 2) (lebesgue N) :=
    Integrable.of_integral_ne_zero (by rw [hsquare]; norm_num)
  refine ⟨Eventually.of_forall hpos, memLp_one_iff_integrable.mpr hi,
    (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hisq, hmass, ?_⟩
  simpa only [massL2, sq_abs] using hsquare

def finitePartValue {N : ℕ} (rho : Profile N) : ℝ :=
  kappa N * massL2 rho -
    (AlphaZero.extendedNearTranslationIntegral 0 rho).toReal /
      (2 * AlphaZero.sphereCoefficient N) +
    AlphaZero.farCorrelationIntegral 0 rho / AlphaZero.sphereCoefficient N

/-- The original -infinity assignment is essential on the complete competitor class. -/
def fullFinitePart {N : ℕ} (rho : Profile N) : WithBot ℝ :=
  if AlphaZero.extendedNearTranslationIntegral 0 rho = ⊤ then ⊥
  else (finitePartValue rho : WithBot ℝ)

theorem fullFinitePart_eq_bot_of_infinite_near {N : ℕ} {rho : Profile N}
    (h : AlphaZero.extendedNearTranslationIntegral 0 rho = ⊤) :
    fullFinitePart rho = ⊥ := by
  simp only [fullFinitePart, if_pos h]

/-- The singular near form is precisely the punctured region 0<|z|<1.
At zero the translation difference vanishes, so no extra near finiteness is used. -/
theorem zero_near_integrand_eq_punctured {N : ℕ} (rho : Profile N) (z : Space N) :
    AlphaZero.criticalNearKernel N 0 z * AlphaZero.translationError rho z =
      {w : Space N | 0 < ‖w‖ ∧ ‖w‖ < 1}.indicator
        (fun w => ‖w‖ ^ (-(N : ℝ)) * AlphaZero.translationError rho w) z := by
  by_cases hz : z = 0
  · subst z
    simp [AlphaZero.criticalNearKernel, AlphaZero.translationError, massL2]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    by_cases hlt : ‖z‖ < 1
    · have hb : z ∈ Metric.ball (0 : Space N) 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hlt
      have hp : z ∈ {w : Space N | 0 < ‖w‖ ∧ ‖w‖ < 1} := ⟨hn, hlt⟩
      unfold AlphaZero.criticalNearKernel
      rw [indicator_of_mem hb, indicator_of_mem hp]
      simp only [zero_sub]
    · have hb : z ∉ Metric.ball (0 : Space N) 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hlt
      have hp : z ∉ {w : Space N | 0 < ‖w‖ ∧ ‖w‖ < 1} := fun hz => hlt hz.2
      unfold AlphaZero.criticalNearKernel
      rw [indicator_of_notMem hb, indicator_of_notMem hp, zero_mul]

/-- The open far region in the manuscript agrees with the accepted bare kernel AE. -/
theorem criticalFarKernel_zero_eq_open_ae (N : ℕ) :
    AlphaZero.criticalFarKernel N 0 =ᵐ[lebesgue N]
      {z : Space N | 1 < ‖z‖}.indicator (fun z => ‖z‖ ^ (-(N : ℝ))) := by
  have hs : ∀ᵐ z ∂lebesgue N, z ∉ Metric.sphere (0 : Space N) 1 :=
    measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere_of_ne_zero (lebesgue N) (0 : Space N) (by norm_num))
  filter_upwards [hs] with z hz
  have hne : ‖z‖ ≠ 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hz
  by_cases hlt : ‖z‖ < 1
  · have hclosed : z ∉ (Metric.ball (0 : Space N) 1)ᶜ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_not] using hlt
    have hopen : ¬1 < ‖z‖ := not_lt_of_ge hlt.le
    simp [AlphaZero.criticalFarKernel, hclosed, hopen]
  · have hclosed : z ∈ (Metric.ball (0 : Space N) 1)ᶜ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hlt
    have hopen : 1 < ‖z‖ := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    simp [AlphaZero.criticalFarKernel, hclosed, hopen]

theorem farCorrelationIntegral_zero_eq_open (N : ℕ) (rho : Profile N) :
    AlphaZero.farCorrelationIntegral 0 rho =
      ∫ z, {w : Space N | 1 < ‖w‖}.indicator
        (fun w => ‖w‖ ^ (-(N : ℝ))) z * AlphaZero.correlation rho z ∂lebesgue N := by
  apply integral_congr_ae
  filter_upwards [criticalFarKernel_zero_eq_open_ae N] with z hz
  rw [hz]

theorem FullUnitDensity.zero_far_data {N : ℕ} {rho : Profile N}
    (hrho : FullUnitDensity rho) :
    Integrable (fun z => AlphaZero.criticalFarKernel N 0 z * AlphaZero.correlation rho z)
        (lebesgue N) ∧
      |AlphaZero.farCorrelationIntegral 0 rho| ≤ 1 := by
  have h1 : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hi := AlphaZero.pairIntegrable_L1_bounded h1
    (AlphaZero.criticalFarKernel_measurable N 0) zero_le_one
    (AlphaZero.criticalFarKernel_zero_abs_le_one N)
  have hmass : (∫ x, |rho x| ∂lebesgue N) = 1 := by
    calc
      _ = ∫ x, rho x ∂lebesgue N := integral_congr_ae (by
        filter_upwards [hrho.nonnegative] with x hx
        exact abs_of_nonneg hx)
      _ = 1 := hrho.mass
  have hb := AlphaZero.pairEnergy_abs_bound_L1_bounded h1
    (AlphaZero.criticalFarKernel_measurable N 0) zero_le_one
    (AlphaZero.criticalFarKernel_zero_abs_le_one N)
  rw [AlphaZero.pairEnergy_eq_correlation hi, hmass] at hb
  refine ⟨AlphaZero.weighted_correlation_integrable hi, ?_⟩
  simpa only [AlphaZero.farCorrelationIntegral, one_pow, one_mul] using hb

theorem FullUnitDensity.fullFinitePart_upper {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : FullUnitDensity rho) :
    fullFinitePart rho ≤ ((kappa N + 1 / AlphaZero.sphereCoefficient N : ℝ) : WithBot ℝ) := by
  by_cases hinf : AlphaZero.extendedNearTranslationIntegral 0 rho = ⊤
  · rw [fullFinitePart_eq_bot_of_infinite_near hinf]
    exact bot_le
  · rw [fullFinitePart, if_neg hinf]
    apply WithBot.coe_le_coe.mpr
    have hS := AlphaZero.sphereCoefficient_pos hN
    have hnear : 0 ≤ (AlphaZero.extendedNearTranslationIntegral 0 rho).toReal /
        (2 * AlphaZero.sphereCoefficient N) :=
      div_nonneg ENNReal.toReal_nonneg (mul_pos two_pos hS).le
    have hfar : AlphaZero.farCorrelationIntegral 0 rho / AlphaZero.sphereCoefficient N ≤
        1 / AlphaZero.sphereCoefficient N :=
      div_le_div_of_nonneg_right (le_of_abs_le hrho.zero_far_data.2) hS.le
    dsimp only [finitePartValue]
    rw [hrho.square, mul_one]
    linarith

/-- Finite near integrability identifies the new extended form with the accepted real formula. -/
theorem fullFinitePart_eq_criticalForm_of_integrable {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N}
    (hi : Integrable (fun z => AlphaZero.criticalNearKernel N 0 z *
      AlphaZero.translationError rho z) (lebesgue N)) :
    fullFinitePart rho = (AlphaZero.criticalForm rho : WithBot ℝ) := by
  have he : ENNReal.ofReal (AlphaZero.nearTranslationIntegral 0 rho) =
      AlphaZero.extendedNearTranslationIntegral 0 rho :=
    ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z => AlphaZero.criticalNearIntegrand_nonneg 0 rho z)
  have hfinite : AlphaZero.extendedNearTranslationIntegral 0 rho ≠ ⊤ := by
    rw [← he]
    exact ENNReal.ofReal_ne_top
  have hreal : (AlphaZero.extendedNearTranslationIntegral 0 rho).toReal =
      AlphaZero.nearTranslationIntegral 0 rho := by
    rw [← he, ENNReal.toReal_ofReal (AlphaZero.nearTranslationIntegral_nonneg 0 rho)]
  simp only [fullFinitePart, if_neg hfinite, finitePartValue, hreal,
    AlphaZero.criticalForm, firstCoefficient_eq_kappa hN]

theorem ballTrial_fullUnitDensity {N : ℕ} (hN : 1 ≤ N) :
    FullUnitDensity (AlphaZero.ballTrial N) := by
  refine ⟨Eventually.of_forall (fun x => (AlphaZero.ballTrial_bounds N x).1),
    AlphaZero.ballTrial_memLp N 1, AlphaZero.ballTrial_memLp N 2, ?_,
    AlphaZero.ballTrial_massL2 hN⟩
  have h := AlphaZero.ballTrial_localLq hN (by norm_num : (0 : ℝ) < 1)
  simpa only [localLq, AlphaZero.ballTrial_absPow (by norm_num : (0 : ℝ) < 1)] using h

def finiteValueSet (N : ℕ) : Set ℝ :=
  {r | ∃ rho : Profile N, FullUnitDensity rho ∧ fullFinitePart rho = (r : WithBot ℝ)}

def fullSupremum (N : ℕ) : ℝ := sSup (finiteValueSet N)

theorem finiteValueSet_nonempty {N : ℕ} (hN : 1 ≤ N) :
    (finiteValueSet N).Nonempty := by
  refine ⟨AlphaZero.criticalForm (AlphaZero.ballTrial N), AlphaZero.ballTrial N,
    ballTrial_fullUnitDensity hN, ?_⟩
  exact fullFinitePart_eq_criticalForm_of_integrable hN
    (AlphaZero.ballTrial_zero_near_integrable hN)

theorem finiteValueSet_bddAbove {N : ℕ} (hN : 1 ≤ N) :
    BddAbove (finiteValueSet N) := by
  refine ⟨kappa N + 1 / AlphaZero.sphereCoefficient N, ?_⟩
  rintro r ⟨rho, hrho, he⟩
  have hb := FullUnitDensity.fullFinitePart_upper hN hrho
  rw [he] at hb
  exact WithBot.coe_le_coe.mp hb

theorem fullSupremum_bounds {N : ℕ} (hN : 1 ≤ N) :
    AlphaZero.criticalForm (AlphaZero.ballTrial N) ≤ fullSupremum N ∧
      fullSupremum N ≤ kappa N + 1 / AlphaZero.sphereCoefficient N := by
  constructor
  · apply le_csSup (finiteValueSet_bddAbove hN)
    exact ⟨AlphaZero.ballTrial N, ballTrial_fullUnitDensity hN,
      fullFinitePart_eq_criticalForm_of_integrable hN
        (AlphaZero.ballTrial_zero_near_integrable hN)⟩
  · apply csSup_le (finiteValueSet_nonempty hN)
    rintro r ⟨rho, hrho, he⟩
    have hb := FullUnitDensity.fullFinitePart_upper hN hrho
    rw [he] at hb
    exact WithBot.coe_le_coe.mp hb

theorem FullUnitDensity.fullFinitePart_le_fullSupremum {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : FullUnitDensity rho) :
    fullFinitePart rho ≤ (fullSupremum N : WithBot ℝ) := by
  by_cases hinf : AlphaZero.extendedNearTranslationIntegral 0 rho = ⊤
  · rw [fullFinitePart_eq_bot_of_infinite_near hinf]
    exact bot_le
  · have hm : finitePartValue rho ∈ finiteValueSet N :=
      ⟨rho, hrho, by simp only [fullFinitePart, if_neg hinf]⟩
    rw [fullFinitePart, if_neg hinf]
    exact WithBot.coe_le_coe.mpr (le_csSup (finiteValueSet_bddAbove hN) hm)

/-- A real maximizing value forces finite near form; it is not assumed in M1. -/
theorem finite_near_of_real_value {N : ℕ} {rho : Profile N} {r : ℝ}
    (h : fullFinitePart rho = (r : WithBot ℝ)) :
    AlphaZero.extendedNearTranslationIntegral 0 rho ≠ ⊤ := by
  intro hinf
  rw [fullFinitePart_eq_bot_of_infinite_near hinf] at h
  exact WithBot.bot_ne_coe h

def originalDensity {N : ℕ} (alpha : ℝ) (u : Profile N) : Profile N :=
  absPow 2 (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N 2 4 alpha) u)

/-- Every original own-P ground supplies M1; density L1 comes from root L2. -/
theorem original_ground_fullUnitDensity {N : ℕ} {alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 4 alpha) u) :
    FullUnitDensity (originalDensity alpha u) := by
  let params : Parameters := ⟨N, alpha, 2, 4⟩
  change IsGroundState params u at hu
  let w : Profile N := AlphaZero.normalizedProfile params u
  change FullUnitDensity (absPow 2 w)
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hw := AlphaZero.normalizedProfile_admissible hp had hnz
  have hd := AlphaZero.ground_normalized_density_data hu (by norm_num [params])
  have hm := AlphaZero.ground_critical_density_moments hu (by norm_num [params])
  have hWI : Integrable (fun x : Space N => |w x| ^ 2) (lebesgue N) :=
    hw.massL2_integrable
  have hWmass : massL2 w = 1 := AlphaZero.normalizedProfile_massL2 hp had hnz
  refine ⟨Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) _), ?_, ?_, ?_, ?_⟩
  · apply memLp_one_iff_integrable.mpr
    apply hWI.congr
    exact Eventually.of_forall fun x => by simp only [absPow, Real.rpow_two]
  · exact hd.1
  · calc
      (∫ x, absPow 2 w x ∂lebesgue N) = massL2 w := by
        unfold massL2
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by simp only [absPow, Real.rpow_two]
      _ = 1 := hWmass
  · exact hm.2

/-- Literal density coefficient and positive spatial scale in the original declaration. -/
theorem original_ground_normalization_data {N : ℕ} {alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 4 alpha) u) :
    let params := AlphaZero.zeroParameters N 2 4 alpha
    let A := massL2 u
    let B := localLq 4 u
    let ell := AlphaZero.normalizingRadius params u
    0 < ell ∧ ell ^ N = A ^ 2 / B ∧
      ∀ x : Space N, originalDensity alpha u x = (A / B) * u (ell • x) ^ 2 := by
  let params : Parameters := ⟨N, alpha, 2, 4⟩
  change IsGroundState params u at hu
  change 0 < AlphaZero.normalizingRadius params u ∧
    AlphaZero.normalizingRadius params u ^ N = (massL2 u) ^ 2 / localLq 4 u ∧
    ∀ x : Space N, absPow 2 (AlphaZero.normalizedProfile params u) x =
      (massL2 u / localLq 4 u) * u (AlphaZero.normalizingRadius params u • x) ^ 2
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hell := AlphaZero.normalizingRadius_pos hp had hnz
  have hc := AlphaZero.normalizingAmplitude_root hp had hnz
  have hc2 : AlphaZero.normalizingAmplitude params u ^ 2 =
      massL2 u / localLq 4 u := by
    change AlphaZero.normalizingAmplitude params u ^ ((4 : ℝ) - 2) =
      massL2 u / localLq 4 u at hc
    rw [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two] at hc
    exact hc
  have hellN := AlphaZero.normalizingRadius_root hp had hnz
  change AlphaZero.normalizingRadius params u ^ N =
    AlphaZero.normalizingAmplitude params u ^ 2 * massL2 u at hellN
  refine ⟨hell, ?_, ?_⟩
  · calc
      AlphaZero.normalizingRadius params u ^ N =
          AlphaZero.normalizingAmplitude params u ^ 2 * massL2 u := hellN
      _ = (massL2 u) ^ 2 / localLq 4 u := by
        rw [hc2, div_mul_eq_mul_div, pow_two]
  · intro x
    change |AlphaZero.normalizedProfile params u x| ^ (2 : ℝ) =
      (massL2 u / localLq 4 u) * u (AlphaZero.normalizingRadius params u • x) ^ 2
    rw [Real.rpow_two, sq_abs, AlphaZero.normalizedProfile_apply, mul_pow, hc2]

/-- Genuine original consumer: no near-zero finiteness or endpoint limit is assumed. -/
theorem original_ground_finite_part_and_Gamma_identity {N : ℕ} {alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 4 alpha) u) :
    FullUnitDensity (originalDensity alpha u) ∧
      fullFinitePart (originalDensity alpha u) ≤ (fullSupremum N : WithBot ℝ) ∧
      Integrable (fun z => AlphaZero.criticalNearKernel N alpha z *
        AlphaZero.translationError (originalDensity alpha u) z) (lebesgue N) ∧
      Integrable (fun z => AlphaZero.criticalFarKernel N alpha z *
        AlphaZero.correlation (originalDensity alpha u) z) (lebesgue N) ∧
      (interaction (AlphaZero.zeroParameters N 2 4 alpha)
        (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N 2 4 alpha) u) - 1) / alpha =
        (AlphaZero.kernelMassFactor N alpha - 1) / alpha -
          (rieszConstant N alpha / (2 * alpha)) *
            AlphaZero.nearTranslationIntegral alpha (originalDensity alpha u) +
          (rieszConstant N alpha / alpha) *
            AlphaZero.farCorrelationIntegral alpha (originalDensity alpha u) := by
  let params : Parameters := ⟨N, alpha, 2, 4⟩
  change IsGroundState params u at hu
  have hclass := original_ground_fullUnitDensity hu
  have hi := AlphaZero.ground_critical_first_order_identity hu
    (by norm_num [params])
  refine ⟨hclass, FullUnitDensity.fullFinitePart_le_fullSupremum hu.isAdmissible.1 hclass,
    ?_, ?_, ?_⟩
  · change Integrable (fun z : Space N => AlphaZero.criticalNearKernel N alpha z *
      AlphaZero.translationError (absPow 2 (AlphaZero.normalizedProfile params u)) z)
      (lebesgue N)
    exact hi.1
  · change Integrable (fun z : Space N => AlphaZero.criticalFarKernel N alpha z *
      AlphaZero.correlation (absPow 2 (AlphaZero.normalizedProfile params u)) z)
      (lebesgue N)
    exact hi.2.1
  · change (interaction params (AlphaZero.normalizedProfile params u) - 1) / alpha =
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha -
        (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha
          (absPow 2 (AlphaZero.normalizedProfile params u)) +
        (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha
          (absPow 2 (AlphaZero.normalizedProfile params u))
    exact hi.2.2

end TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013
