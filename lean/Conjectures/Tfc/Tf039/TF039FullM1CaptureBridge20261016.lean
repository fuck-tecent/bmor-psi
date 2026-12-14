import Conjectures.Tfc.Tf039.CriticalAlphaZeroFullM1FinitePart20261013
import Conjectures.Tfc.Tf039.CriticalProfileAttainment
import Conjectures.Tfc.Tf039.CriticalProfileDefinitions
import Conjectures.Tfc.Tf039.CriticalProfilePowerConvergence
import Conjectures.Tfc.Tf039.CriticalProfileStrongLimits
import Conjectures.Tfc.Tf039.CriticalProfileTranslation

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-! The first three analytic bridges for the full M1 capture contract. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace TfcTf000.TF039FullM1CaptureBridge20261016

private theorem localLq_one_eq_integral_of_nonnegative {N : ℕ} {rho : Profile N}
    (h : NonnegativeAE rho) :
    localLq 1 rho = ∫ x, rho x ∂lebesgue N := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [absPow, Real.rpow_one, abs_of_nonneg hx]

theorem fullUnitDensity_iff_densityClass_one {N : ℕ} {rho : Profile N} :
    CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho ↔
      CriticalProfile.DensityClass N 1 rho := by
  constructor
  · intro h
    refine ⟨h.nonnegative, ?_, h.memLp_two, ?_, h.square⟩
    · simpa only [ENNReal.ofReal_one] using h.memLp_one
    · rw [localLq_one_eq_integral_of_nonnegative h.nonnegative]
      exact h.mass
  · intro h
    refine ⟨h.nonnegative, ?_, h.memLp_two, ?_, h.moment_two⟩
    · simpa only [ENNReal.ofReal_one] using h.memLp_m
    · rw [← localLq_one_eq_integral_of_nonnegative h.nonnegative]
      exact h.moment_m

theorem finiteNearForm_iff_extendedNear_ne_top {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    CriticalProfile.FiniteNearForm rho ↔
      AlphaZero.extendedNearTranslationIntegral 0 rho ≠ ⊤ := by
  have hm : AEStronglyMeasurable (CriticalProfile.nearIntegrand rho) (lebesgue N) := by
    apply Measurable.aestronglyMeasurable
    exact (((measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball).mul
      (CriticalProfile.continuous_translationError hrho).measurable)
  have hn : 0 ≤ᵐ[lebesgue N] CriticalProfile.nearIntegrand rho :=
    Filter.Eventually.of_forall (fun z => AlphaZero.criticalNearIntegrand_nonneg 0 rho z)
  change Integrable (CriticalProfile.nearIntegrand rho) (lebesgue N) ↔
    (∫⁻ z, ENNReal.ofReal (CriticalProfile.nearIntegrand rho z) ∂lebesgue N) ≠ ⊤
  exact (lintegral_ofReal_ne_top_iff_integrable hm hn).symm

theorem fullFinitePart_eq_extendedEnergy {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    CriticalAlphaZeroFullM1FinitePart20261013.fullFinitePart rho =
      CriticalProfile.extendedEnergy rho := by
  by_cases hfinite : CriticalProfile.FiniteNearForm rho
  · calc
      CriticalAlphaZeroFullM1FinitePart20261013.fullFinitePart rho =
          (AlphaZero.criticalForm rho : WithBot ℝ) :=
        CriticalAlphaZeroFullM1FinitePart20261013.fullFinitePart_eq_criticalForm_of_integrable
          hN hfinite
      _ = CriticalProfile.extendedEnergy rho :=
        (CriticalProfile.extendedEnergy_eq_coe hfinite).symm
  · have hinf : AlphaZero.extendedNearTranslationIntegral 0 rho = ⊤ := by
      by_contra hne
      exact hfinite ((finiteNearForm_iff_extendedNear_ne_top hrho.memLp_two).2 hne)
    rw [CriticalAlphaZeroFullM1FinitePart20261013.fullFinitePart_eq_bot_of_infinite_near hinf,
      CriticalProfile.extendedEnergy_eq_bot hfinite]


/- Append after the first three heads inside TfcTf000.TF039FullM1CaptureBridge20261016.
   The provider module also imports TfcTf000.CriticalProfileAttainment. -/

open CriticalAlphaZeroFullM1FinitePart20261013

theorem fullSupremum_eq_variationalSupremum {N : ℕ} (hN : 1 ≤ N) :
    (fullSupremum N : WithBot ℝ) = CriticalProfile.variationalSupremum N 1 := by
  obtain ⟨J, hJ, rho, _hcenter, hmax, henergy⟩ :=
    CriticalProfile.critical_supremum_finite_attained hN
      (p := (2 : ℝ)) (by norm_num)
  have hmaxOne : CriticalProfile.IsGlobalMaximizer N 1 rho := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hmax
  have hJOne : CriticalProfile.variationalSupremum N 1 = (J : WithBot ℝ) := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hJ
  have hrho : FullUnitDensity rho :=
    (fullUnitDensity_iff_densityClass_one (N := N) (rho := rho)).2 hmaxOne.1
  have hvalue : fullFinitePart rho = (J : WithBot ℝ) :=
    (fullFinitePart_eq_extendedEnergy hN hrho).trans henergy
  have hmem : J ∈ finiteValueSet N := ⟨rho, hrho, hvalue⟩
  have hupper : ∀ r ∈ finiteValueSet N, r ≤ J := by
    rintro r ⟨eta, heta, heq⟩
    have hold : CriticalProfile.DensityClass N 1 eta :=
      (fullUnitDensity_iff_densityClass_one (N := N) (rho := eta)).1 heta
    have hcomp := hmaxOne.2.2 eta hold
    rw [← fullFinitePart_eq_extendedEnergy hN heta, heq, henergy] at hcomp
    exact WithBot.coe_le_coe.mp hcomp
  have hsup : fullSupremum N = J := by
    apply le_antisymm
    · exact csSup_le (finiteValueSet_nonempty hN) hupper
    · exact le_csSup (finiteValueSet_bddAbove hN) hmem
  calc
    (fullSupremum N : WithBot ℝ) = (J : WithBot ℝ) :=
      congrArg (fun r : ℝ => (r : WithBot ℝ)) hsup
    _ = CriticalProfile.variationalSupremum N 1 := hJOne.symm

theorem isGlobalMaximizer_iff_fullM1 {N : ℕ} (hN : 1 ≤ N) {rho : Profile N} :
    CriticalProfile.IsGlobalMaximizer N 1 rho ↔
      FullUnitDensity rho ∧
      fullFinitePart rho = (fullSupremum N : WithBot ℝ) := by
  constructor
  · intro hmax
    have hrho : FullUnitDensity rho :=
      (fullUnitDensity_iff_densityClass_one (N := N) (rho := rho)).2 hmax.1
    refine ⟨hrho, ?_⟩
    have hmaxTwo : CriticalProfile.IsGlobalMaximizer N (2 / (2 : ℝ)) rho := by
      simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hmax
    have heq := hmaxTwo.extendedEnergy_eq_variationalSupremum hN
      (by norm_num : (1 : ℝ) < 2)
    calc
      fullFinitePart rho = CriticalProfile.extendedEnergy rho :=
        fullFinitePart_eq_extendedEnergy hN hrho
      _ = CriticalProfile.variationalSupremum N 1 := by
        simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using heq
      _ = (fullSupremum N : WithBot ℝ) :=
        (fullSupremum_eq_variationalSupremum hN).symm
  · rintro ⟨hrho, hvalue⟩
    have hclass : CriticalProfile.DensityClass N 1 rho :=
      (fullUnitDensity_iff_densityClass_one (N := N) (rho := rho)).1 hrho
    have hnear : CriticalProfile.FiniteNearForm rho := by
      by_contra hnot
      have hbot := CriticalProfile.extendedEnergy_eq_bot hnot
      have hcollapse : (fullSupremum N : WithBot ℝ) = ⊥ := by
        calc
          (fullSupremum N : WithBot ℝ) = fullFinitePart rho := hvalue.symm
          _ = CriticalProfile.extendedEnergy rho := fullFinitePart_eq_extendedEnergy hN hrho
          _ = ⊥ := hbot
      simp at hcollapse
    refine ⟨hclass, hnear, ?_⟩
    intro eta heta
    have hetaFull : FullUnitDensity eta :=
      (fullUnitDensity_iff_densityClass_one (N := N) (rho := eta)).2 heta
    calc
      CriticalProfile.extendedEnergy eta = fullFinitePart eta :=
        (fullFinitePart_eq_extendedEnergy hN hetaFull).symm
      _ ≤ (fullSupremum N : WithBot ℝ) :=
        FullUnitDensity.fullFinitePart_le_fullSupremum hN hetaFull
      _ = fullFinitePart rho := hvalue.symm
      _ = CriticalProfile.extendedEnergy rho := fullFinitePart_eq_extendedEnergy hN hrho

theorem full_M1_supremum_attained {N : ℕ} (hN : 1 ≤ N) :
    ∃ rho : Profile N, CriticalProfile.CenteredRadial rho ∧
      FullUnitDensity rho ∧
      fullFinitePart rho = (fullSupremum N : WithBot ℝ) := by
  obtain ⟨_J, _hJ, rho, hcenter, hmax, _henergy⟩ :=
    CriticalProfile.critical_supremum_finite_attained hN
      (p := (2 : ℝ)) (by norm_num)
  have hmaxOne : CriticalProfile.IsGlobalMaximizer N 1 rho := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hmax
  exact ⟨rho, hcenter, (isGlobalMaximizer_iff_fullM1 hN).1 hmaxOne⟩

end TfcTf000.TF039FullM1CaptureBridge20261016
