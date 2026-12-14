import Conjectures.Tfc.Tf028.CriticalLogQuotientVariation
import Conjectures.Tfc.Tf028.CriticalProfileDensityEuler
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual changed-beta positive-level exhaustion

F045 / TF028, original Sections 1-2. Frozen concrete finite positive levels
and their actual exhaustion are reused. The true changed-moment zero set
integrals imply AE zero on each level and then the positive-set density law.
The actual full nonradial optimizer is constructed internally, given a
measurable pointwise nonnegative representative, and shown to satisfy that
law. All beta>1 including beta<2 remain. No optimizer/Euler/compactness
premise occurs in the nonvacuous producer. Zero-set complementarity,
physical ground existence and logarithmic classification remain distinct.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Actual AE transport preserves the full changed-beta class. -/
theorem DensityClass.congr_ae {N : ℕ} {beta : ℝ} {rho eta : Profile N}
    (hrho : DensityClass N beta rho) (h : rho =ᵐ[lebesgue N] eta) :
    DensityClass N beta eta := by
  refine ⟨(nonnegativeAE_congr_ae h).mp hrho.nonnegative,
    (MeasureTheory.memLp_congr_ae h).mp hrho.memLp_one,
    (MeasureTheory.memLp_congr_ae h).mp hrho.memLp_beta, ?_, ?_⟩
  · exact (integral_congr_ae h.symm).trans hrho.mass
  · exact (localLq_congr_ae h beta).symm.trans hrho.beta_moment

/-- The frozen generic product AE identity applies to the literal raw kernel. -/
theorem rawDensityEnergy_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (epsilon : ℝ) :
    rawDensityEnergy epsilon rho = rawDensityEnergy epsilon eta :=
  integral_congr_ae (CriticalProfile.pairIntegrand_congr_ae h (rawRieszKernel N epsilon))

/-- Actual L1 supplies a measurable representative; no density L2 is required. -/
theorem DensityClass.exists_measurable_nonnegative_representative {N : ℕ}
    {beta : ℝ} {rho : Profile N} (hrho : DensityClass N beta rho) :
    ∃ eta : Profile N, Measurable eta ∧ (∀ x, 0 ≤ eta x) ∧
      DensityClass N beta eta ∧ rho =ᵐ[lebesgue N] eta ∧
      ∀ epsilon : ℝ, rawDensityEnergy epsilon eta = rawDensityEnergy epsilon rho := by
  classical
  obtain ⟨g, hgm, hAE⟩ := hrho.memLp_one.aestronglyMeasurable
  let eta : Profile N := fun x => max (g x) 0
  have hmeas : Measurable eta := hgm.measurable.max measurable_const
  have hnn (x : Space N) : 0 ≤ eta x := le_max_right (g x) 0
  have hrep : rho =ᵐ[lebesgue N] eta := by
    filter_upwards [hAE, hrho.nonnegative] with x hx hxnn
    have hxnn' : 0 ≤ rho x := hxnn
    change rho x = max (g x) 0
    rw [← hx]
    exact (max_eq_left hxnn').symm
  exact ⟨eta, hmeas, hnn, hrho.congr_ae hrep, hrep,
    fun epsilon => (rawDensityEnergy_congr_ae hrep epsilon).symm⟩

/-- Genuine set integrals force zero residual on each frozen actual finite level. -/
theorem DensityClass.eulerResidual_ae_zero_on_level {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hmeas : Measurable rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) (n : ℕ) :
    ∀ᵐ x ∂lebesgue N, x ∈ CriticalProfile.positiveLevelSet rho n →
      densityEulerResidual N beta epsilon rho x = 0 := by
  let E : Set (Space N) := CriticalProfile.positiveLevelSet rho n
  have hE : MeasurableSet E := CriticalProfile.positiveLevelSet_measurable hmeas n
  have hEf : lebesgue N E ≠ ∞ := (CriticalProfile.positiveLevelSet_measure_lt_top rho n).ne
  have hd := (CriticalProfile.positiveLevelSet_level_data n).1
  have hdM := (CriticalProfile.positiveLevelSet_level_data n).2
  have hlevels : ∀ᵐ x ∂lebesgue N, x ∈ E →
      1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1 :=
    Eventually.of_forall fun _x hx => hx.2
  have hI : IntegrableOn (densityEulerResidual N beta epsilon rho) E (lebesgue N) :=
    (hrho.eulerResidual_integrableOn_and_integral_zero hN hb he hedual hmax
      hd hdM hE hEf hlevels).1
  have hzero : densityEulerResidual N beta epsilon rho =ᵐ[(lebesgue N).restrict E] 0 := by
    apply hI.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hS _hSf
    have hSE : MeasurableSet (S ∩ E) := hS.inter hE
    have hSEf : lebesgue N (S ∩ E) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hEf)).ne
    have hSElevels : ∀ᵐ x ∂lebesgue N, x ∈ S ∩ E →
        1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1 :=
      Eventually.of_forall fun _x hx => hx.2.2
    have hz := (hrho.eulerResidual_integrableOn_and_integral_zero hN hb he hedual hmax
      hd hdM hSE hSEf hSElevels).2
    change (∫ x, densityEulerResidual N beta epsilon rho x ∂((lebesgue N).restrict E).restrict S) = 0
    rw [Measure.restrict_restrict hS]
    exact hz
  exact (ae_restrict_iff' hE).mp hzero

/-- The already proved actual positive levels exhaust every positive density value. -/
theorem DensityClass.densityEuler_on_positive_set {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hmeas : Measurable rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    ∀ᵐ x ∂lebesgue N, 0 < rho x →
      SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x =
        CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
          (densityMassExponent N beta epsilon / 2 +
            beta * densityLocalExponent N beta epsilon / 2 * rho x ^ (beta - 1)) := by
  have hlevels : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      x ∈ CriticalProfile.positiveLevelSet rho n → densityEulerResidual N beta epsilon rho x = 0 :=
    ae_all_iff.mpr fun n => hrho.eulerResidual_ae_zero_on_level hN hb he hedual hmeas hmax n
  filter_upwards [hlevels] with x hx
  intro hxpos
  obtain ⟨n, hn⟩ := CriticalProfile.exists_mem_positiveLevelSet hxpos
  have hz := hx n hn
  change 2 * SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x -
    CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
      (densityMassExponent N beta epsilon +
        densityLocalExponent N beta epsilon * beta * rho x ^ (beta - 1)) = 0 at hz
  linear_combination (1 / 2 : ℝ) * hz

/-- The full optimizer and true Euler law are produced internally at each finite alpha. -/
theorem exists_centered_measurable_density_euler {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    ∃ rho : Profile N, Measurable rho ∧ (∀ x, 0 ≤ rho x) ∧ CenteredRadial rho ∧
      DensityClass N beta rho ∧
      rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon ∧
      (∀ᵐ x ∂lebesgue N, 0 < rho x →
        SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x =
          CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
            (densityMassExponent N beta epsilon / 2 +
              beta * densityLocalExponent N beta epsilon / 2 * rho x ^ (beta - 1))) := by
  obtain ⟨eta, hcenter, heta, hemax, _hfullmax⟩ :=
    exists_centered_unit_density_maximizer hN hb he hedual
  obtain ⟨rho, hmeas, hnn, hrho, hAE, henergy⟩ := heta.exists_measurable_nonnegative_representative
  have hcenterRho : CenteredRadial rho := by
    obtain ⟨U, hanti, hUnn, hUAE⟩ := hcenter
    exact ⟨U, hanti, hUnn, hAE.symm.trans hUAE⟩
  have hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon :=
    (henergy epsilon).trans hemax
  exact ⟨rho, hmeas, hnn, hcenterRho, hrho, hmax,
    hrho.densityEuler_on_positive_set hN hb he hedual hmeas hmax⟩

end TfcTf000.CriticalLog
