import Conjectures.Tfc.Tf028.CriticalLogCompactTests
import Conjectures.Tfc.Tf028.CriticalLogFixedAlphaContinuity
import Conjectures.Tfc.Tf028.CriticalLogPartialGauge
import Conjectures.Tfc.Tf028.CriticalLogRadialCompactness
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual centered maximizing sequence for the entire nonradial raw supremum

F045 / TF028, original Section 1. Every full L1/Lbeta density produces actual
compact tests. Their canonical rearrangement is legal from the TESTS' genuine
L2, not from a strengthened full-source assumption. Frozen compact-test Riesz
comparison and generic layer-cake preserve both original test moments.
The SAME named original gauge restores the two unit moments and supplies
the actual centered witness; its denominator really tends to one.

An actual centered sequence then approaches the literal full nonradial
supremum. Fixed-alpha extraction, no moment loss, original Euler/physical
normalization and full-real own-P ground existence are separate obligations.
Every beta>1 including beta<2 and every positive-dimensional N is retained.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- EVERY full nonradial density has an actual centered two-unit-moment
trial arbitrarily close from below in its true raw Riesz energy. -/
theorem DensityClass.exists_centered_density_energy_gt
    {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ tau : Profile N, DensityClass N beta tau ∧ CenteredRadial tau ∧
      rawDensityEnergy epsilon rho - eta < rawDensityEnergy epsilon tau := by
  classical
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have ha : 0 < (N : ℝ) - epsilon := sub_pos.mpr heN
  have haN : (N : ℝ) - epsilon < (N : ℝ) := sub_lt_self _ he
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) := rieszConstant_pos ha haN
  have hErho := hrho.rawDensityEnergy_pos hN hb he heN hedual
  obtain ⟨g, hgLip, hgB, hgR, hgA, hgBeta, hgEnergy⟩ :=
    hrho.exists_compact_tests_moments_rawEnergy hN hb he hedual
  have hgMem (j : ℕ) (e : ENNReal) : MemLp (g j) e (lebesgue N) := by
    obtain ⟨K, hK⟩ := hgLip j
    exact CriticalProfile.compact_test_memLp hK.continuous (hgR j) e
  let r : ℕ → Profile N := fun j => OriginalRearrangement.schwarzRearrangement (N := N) (g j)
  have hrepr (j : ℕ) : OriginalRearrangement.IsSymmetricDecreasingRearrangement (g j) (r j) :=
    CriticalProfile.schwarzRearrangement_spec_of_nonnegative_memLp_two hN (hgMem j 2)
      (Eventually.of_forall fun x => (hgB j x).1)
  have hrOne (j : ℕ) : MemLp (r j) 1 (lebesgue N) := by
    have h := (hrepr j).memLp (by norm_num : (0 : ℝ) < 1)
      (hgMem j (ENNReal.ofReal (1 : ℝ)))
    simpa only [ENNReal.ofReal_one] using h
  have hrBeta (j : ℕ) : MemLp (r j) (ENNReal.ofReal beta) (lebesgue N) :=
    (hrepr j).memLp (zero_lt_one.trans hb) (hgMem j _)
  have hAeq (j : ℕ) : localLq 1 (r j) = localLq 1 (g j) :=
    (hrepr j).localLq_eq (by norm_num : (0 : ℝ) < 1) (hgMem j _)
  have hBetaeq (j : ℕ) : localLq beta (r j) = localLq beta (g j) :=
    (hrepr j).localLq_eq (zero_lt_one.trans hb) (hgMem j _)
  have hComparison (j : ℕ) : rawDensityEnergy epsilon (g j) ≤
      rawDensityEnergy epsilon (r j) := by
    obtain ⟨K, hK⟩ := hgLip j
    have h := (CriticalProfile.compact_test_schwarz_riesz_data hN ha haN
      (by positivity : 0 ≤ (j : ℝ) + 3) hK (hgB j) (hgR j)).2
    have hscaled : rieszConstant N ((N : ℝ) - epsilon) * rawDensityEnergy epsilon (g j) ≤
        rieszConstant N ((N : ℝ) - epsilon) * rawDensityEnergy epsilon (r j) := by
      calc
        _ = CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) (g j) :=
          (rieszDensityEnergy_eq_gamma_raw epsilon (g j)).symm
        _ ≤ CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) (r j) := h
        _ = _ := rieszDensityEnergy_eq_gamma_raw epsilon (r j)
    exact le_of_mul_le_mul_left hscaled hGamma
  let denominator : ℕ → ℝ := fun j => densityTrialDenominator N beta epsilon
    (localLq 1 (g j)) (localLq beta (g j))
  have hdenominator : Tendsto denominator atTop (𝓝 (1 : ℝ)) := by
    have hA := hgA.rpow_const (p := densityMassExponent N beta epsilon) (Or.inl one_ne_zero)
    have hB := hgBeta.rpow_const (p := densityLocalExponent N beta epsilon) (Or.inl one_ne_zero)
    simpa only [denominator, densityTrialDenominator, Real.one_rpow, one_mul] using hA.mul hB
  have hquotient : Tendsto (fun j => rawDensityEnergy epsilon (g j) / denominator j)
      atTop (𝓝 (rawDensityEnergy epsilon rho)) := by
    have h : Tendsto (fun j => rawDensityEnergy epsilon (g j) / denominator j)
        atTop (𝓝 (rawDensityEnergy epsilon rho / 1)) :=
      hgEnergy.div hdenominator one_ne_zero
    simpa only [div_one] using h
  have hpositive : ∀ᶠ j in atTop, 0 < rawDensityEnergy epsilon (g j) :=
    hgEnergy.eventually (lt_mem_nhds hErho)
  have hclose : ∀ᶠ j in atTop, rawDensityEnergy epsilon rho - eta <
      rawDensityEnergy epsilon (g j) / denominator j :=
    hquotient.eventually (lt_mem_nhds (sub_lt_self _ heta))
  obtain ⟨j, hjPositive, hjClose⟩ := (hpositive.and hclose).exists
  have hrPositive : 0 < rawDensityEnergy epsilon (r j) := hjPositive.trans_le (hComparison j)
  have hrNN : NonnegativeAE (r j) := Eventually.of_forall (hrepr j).target_nonnegative
  obtain ⟨hA, hB, hclass, henergy⟩ :=
    densityGauge_data hN hb he hedual hrNN (hrOne j) (hrBeta j) hrPositive
  have hradial := densityGauge_centered_of_rearrangement hN hb he hedual
    (hrepr j) (hrOne j) (hrBeta j) hrPositive
  have hdenEq : densityTrialDenominator N beta epsilon
      (localLq 1 (r j)) (localLq beta (r j)) = denominator j := by
    rw [hAeq j, hBetaeq j]
  have hdenPos : 0 < densityTrialDenominator N beta epsilon
      (localLq 1 (r j)) (localLq beta (r j)) := densityTrialDenominator_pos hA hB
  rw [hdenEq] at hdenPos
  refine ⟨densityGauge beta epsilon (r j), hclass, hradial, ?_⟩
  rw [henergy, hdenEq]
  exact hjClose.trans_le (div_le_div_of_nonneg_right (hComparison j) hdenPos.le)

/-- The genuine centered sequence is an OUTPUT at the same full nonradial
supremum, before any extraction, maximizer or original ground is known. -/
theorem exists_centered_unitDensity_maximizing_sequence
    {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    ∃ f : ℕ → Profile N, (∀ j, DensityClass N beta (f j)) ∧
      (∀ j, CenteredRadial (f j)) ∧
      Tendsto (fun j => rawDensityEnergy epsilon (f j)) atTop
        (𝓝 (unitDensitySupremum N beta epsilon)) := by
  classical
  obtain ⟨g, hg, _, hmax⟩ := exists_unitDensity_maximizing_sequence hN hb he hedual
  have htrial (j : ℕ) : ∃ f : Profile N, DensityClass N beta f ∧ CenteredRadial f ∧
      rawDensityEnergy epsilon (g j) - 1 / ((j : ℝ) + 1) < rawDensityEnergy epsilon f :=
    (hg j).exists_centered_density_energy_gt hN hb he hedual (by positivity)
  choose f hf hradial hgt using htrial
  refine ⟨f, hf, hradial, ?_⟩
  have hlow : Tendsto (fun j : ℕ => rawDensityEnergy epsilon (g j) - 1 / ((j : ℝ) + 1))
      atTop (𝓝 (unitDensitySupremum N beta epsilon)) := by
    simpa only [sub_zero] using hmax.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun j => (hgt j).le)
    (fun j => (hf j).rawDensityEnergy_le_unitDensitySupremum hN hb he hedual)

end TfcTf000.CriticalLog
end
end


section

/-!
# Both original unit moments and genuine full nonradial attainment

F045 / TF028, original Section 1. Actual whole-class centered maximizing
sequences, the actual deficient radial limit and true interaction continuity
pay the full-supremum energy identity. The SAME legal two-moment gauge and
positive original exponents then exclude either moment deficit.

The final density optimizer is produced internally for every N>=1 and
beta>1 in the original epsilon dual-power window. No maximizing limit,
unit limiting moment, ground or compactness premise is supplied to it.
Physical Euler/full-real-own-P existence and the logarithmic limit remain
separate original obligations.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Actual gauge comparison excludes BOTH original endpoint deficits. -/
theorem fixed_alpha_moments_eq_one_of_energy_eq_supremum {N : ℕ}
    (hN : 1 ≤ N) {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (h1 : MemLp rho 1 (lebesgue N)) (hA : localLq 1 rho ≤ 1)
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hB : localLq beta rho ≤ 1)
    (henergy : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    localLq 1 rho = 1 ∧ localLq beta rho = 1 := by
  have hS : 0 < unitDensitySupremum N beta epsilon :=
    unitDensitySupremum_pos hN hb he hedual
  have hE : 0 < rawDensityEnergy epsilon rho := by rw [henergy]; exact hS
  obtain ⟨hApos, hBpos, hgauge, hrestored⟩ :=
    densityGauge_data hN hb he hedual hnonnegative h1 hbeta hE
  have hbound := hgauge.rawDensityEnergy_le_unitDensitySupremum hN hb he hedual
  rw [hrestored, henergy] at hbound
  have hdenpos : 0 < densityTrialDenominator N beta epsilon (localLq 1 rho) (localLq beta rho) :=
    densityTrialDenominator_pos hApos hBpos
  have hdenge : 1 ≤ densityTrialDenominator N beta epsilon (localLq 1 rho) (localLq beta rho) := by
    have hmul := (div_le_iff₀ hdenpos).mp hbound
    nlinarith
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hparams := p2_parameters_admissible hN hb he heN hedual
  have heA : 0 < densityMassExponent N beta epsilon := by
    have h := AlphaZero.massExponent_pos hparams
    simpa only [original_massExponent_eq hN hb] using h
  have heB : 0 < densityLocalExponent N beta epsilon := by
    have h := AlphaZero.localExponent_pos hparams
    simpa only [original_localExponent_eq hN hb] using h
  have hAle := Real.rpow_le_one hApos.le hA heA.le
  have hBle := Real.rpow_le_one hBpos.le hB heB.le
  constructor
  · apply le_antisymm hA
    by_contra hnot
    have hAlt : localLq 1 rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hApos.le hAlt heA
    have hdenlt : densityTrialDenominator N beta epsilon (localLq 1 rho) (localLq beta rho) < 1 := by
      change localLq 1 rho ^ densityMassExponent N beta epsilon *
        localLq beta rho ^ densityLocalExponent N beta epsilon < 1
      calc
        _ ≤ localLq 1 rho ^ densityMassExponent N beta epsilon * 1 :=
          mul_le_mul_of_nonneg_left hBle (Real.rpow_nonneg hApos.le _)
        _ < 1 := by simpa only [mul_one] using hpowlt
    exact hdenlt.not_ge hdenge
  · apply le_antisymm hB
    by_contra hnot
    have hBlt : localLq beta rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hBpos.le hBlt heB
    have hdenlt : densityTrialDenominator N beta epsilon (localLq 1 rho) (localLq beta rho) < 1 := by
      change localLq 1 rho ^ densityMassExponent N beta epsilon *
        localLq beta rho ^ densityLocalExponent N beta epsilon < 1
      calc
        _ ≤ 1 * localLq beta rho ^ densityLocalExponent N beta epsilon :=
          mul_le_mul_of_nonneg_right hAle (Real.rpow_nonneg hBpos.le _)
        _ < 1 := by simpa only [one_mul] using hpowlt
    exact hdenlt.not_ge hdenge

/-- Unconditional actual centered attainment against EVERY full nonradial
trial. The maximizing sequence and all deficient-limit data are internal. -/
theorem exists_centered_unit_density_maximizer {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    ∃ rho : Profile N, CenteredRadial rho ∧ DensityClass N beta rho ∧
      rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon ∧
      ∀ tau : Profile N, DensityClass N beta tau →
        rawDensityEnergy epsilon tau ≤ rawDensityEnergy epsilon rho := by
  obtain ⟨f, hclass, hradial, hmax⟩ :=
    exists_centered_unitDensity_maximizing_sequence hN hb he hedual
  obtain ⟨sigma, hsigma, rho, hrad, hnn, _hmeas, h1, hA, hbeta, hB, _hpoint, hmiddle⟩ :=
    centered_unit_density_subsequence hN hb hclass hradial
  have hE := full_class_fixed_alpha_rawEnergy_tendsto hN hb he hedual
    (fun n => hclass (sigma n)) h1 hbeta (fun r hr1 hrb => (hmiddle r hr1 hrb).2.1)
  have hmaxSigma : Tendsto (fun n => rawDensityEnergy epsilon (f (sigma n)))
      atTop (𝓝 (unitDensitySupremum N beta epsilon)) := by
    simpa only [Function.comp_def] using hmax.comp hsigma.tendsto_atTop
  have henergy : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon :=
    (tendsto_nhds_unique hmaxSigma hE).symm
  obtain ⟨hAone, hBone⟩ := fixed_alpha_moments_eq_one_of_energy_eq_supremum
    hN hb he hedual hnn h1 hA hbeta hB henergy
  have hmass : (∫ x, rho x ∂lebesgue N) = 1 := by
    calc
      _ = localLq 1 rho := by
        apply integral_congr_ae
        filter_upwards [hnn] with x hx
        have hxnn : 0 ≤ rho x := hx
        simp only [TfcTf000.absPow, Real.rpow_one, abs_of_nonneg hxnn]
      _ = 1 := hAone
  refine ⟨rho, hrad, ⟨hnn, h1, hbeta, hmass, hBone⟩, henergy, ?_⟩
  intro tau htau
  rw [henergy]
  exact htau.rawDensityEnergy_le_unitDensitySupremum hN hb he hedual

end TfcTf000.CriticalLog
end
end
