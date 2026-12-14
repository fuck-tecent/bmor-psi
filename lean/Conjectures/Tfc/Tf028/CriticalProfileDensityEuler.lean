import Conjectures.Tfc.Tf028.CriticalProfileCenteredSequence
import Conjectures.Tfc.Tf028.CriticalProfileQuotientVariation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-level exhaustion and a nonvacuous density Euler optimizer

F042 / TF029, original Section 1, (1.4). The finite measurable level sets
are actual Euclidean closed balls intersected with two positive density
levels. They exhaust EVERY positive finite density value. The previously
proved zero set integrals and actual integrability force the residual to
vanish a.e. on each set; a countable union pays the positive-set equation.
The full-class fixed-alpha optimizer is constructed, given a measurable
pointwise nonnegative AE representative, and shown to satisfy that equation.
Neither an Euler equation, maximizer nor compactness is a final premise.
The separate physical unit equation and full-real own-P minimum remain to
be proved. No zero-set differentiation of rho^m for m<1 is introduced.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Reuse the frozen actual Coulomb AE law, changing only association. -/
theorem rieszDensityEnergy_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (alpha : ℝ) :
    rieszDensityEnergy N alpha rho = rieszDensityEnergy N alpha eta := by
  let params : Parameters := AlphaZero.zeroParameters N 1 2 alpha
  have hc : coulombPair params rho rho = coulombPair params eta eta :=
    OuterShell.coulombPair_congr_ae h h
  calc
    _ = coulombPair params rho rho := riesz_pairEnergy_eq_coulombPair 1 alpha rho rho
    _ = coulombPair params eta eta := hc
    _ = _ := (riesz_pairEnergy_eq_coulombPair 1 alpha eta eta).symm

/-- The original AE domain supplies an actual measurable nonnegative
representative. Both moments and every literal Riesz energy are preserved. -/
theorem DensityClass.exists_measurable_nonnegative_representative {N : ℕ} {m : ℝ}
    {rho : Profile N} (hrho : DensityClass N m rho) :
    ∃ eta : Profile N, Measurable eta ∧ (∀ x, 0 ≤ eta x) ∧
      DensityClass N m eta ∧ rho =ᵐ[lebesgue N] eta ∧
      ∀ alpha : ℝ, rieszDensityEnergy N alpha eta = rieszDensityEnergy N alpha rho := by
  classical
  obtain ⟨g, hgm, hAE⟩ := hrho.memLp_two.aestronglyMeasurable
  let eta : Profile N := fun x => max (g x) 0
  have hmeas : Measurable eta := hgm.measurable.max measurable_const
  have hnn (x : Space N) : 0 ≤ eta x := le_max_right (g x) 0
  have hrep : rho =ᵐ[lebesgue N] eta := by
    filter_upwards [hAE, hrho.nonnegative] with x hx hxnn
    change rho x = max (g x) 0
    rw [← hx]
    exact (max_eq_left hxnn).symm
  exact ⟨eta, hmeas, hnn, hrho.congr_ae hrep, hrep,
    fun alpha => (rieszDensityEnergy_congr_ae hrep alpha).symm⟩

/-- The actual finite positive levels, with no origin or global upper bound. -/
def positiveLevelSet {N : ℕ} (rho : Profile N) (n : ℕ) : Set (Space N) :=
  Metric.closedBall 0 ((n : ℝ) + 1) ∩
    {x | 1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1}

theorem positiveLevelSet_measurable {N : ℕ} {rho : Profile N}
    (hmeas : Measurable rho) (n : ℕ) : MeasurableSet (positiveLevelSet rho n) := by
  simp only [positiveLevelSet, setOf_and]
  exact measurableSet_closedBall.inter
    ((measurableSet_le measurable_const hmeas).inter
      (measurableSet_le hmeas measurable_const))

theorem positiveLevelSet_measure_lt_top {N : ℕ} (rho : Profile N) (n : ℕ) :
    lebesgue N (positiveLevelSet rho n) < ∞ := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  exact (measure_mono (show positiveLevelSet rho n ⊆
    Metric.closedBall (0 : Space N) ((n : ℝ) + 1) from inter_subset_left)).trans_lt
      (isCompact_closedBall (0 : Space N) ((n : ℝ) + 1)).measure_lt_top

theorem positiveLevelSet_level_data (n : ℕ) :
    0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < (n : ℝ) + 1 := by linarith
  refine ⟨one_div_pos.mpr hpos, (div_le_iff₀ hpos).mpr ?_⟩
  nlinarith

/-- Every positive real density value belongs to an ACTUAL finite level.
Only the Archimedean property is used; no tightness or support is supplied. -/
theorem exists_mem_positiveLevelSet {N : ℕ} {rho : Profile N} {x : Space N}
    (hx : 0 < rho x) : ∃ n : ℕ, x ∈ positiveLevelSet rho n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ (max (rho x) (1 / rho x)))
  have hnNorm : ‖x‖ < (n : ℝ) :=
    (le_max_left ‖x‖ (max (rho x) (1 / rho x))).trans_lt hn
  have hnRho : rho x < (n : ℝ) :=
    ((le_max_left (rho x) (1 / rho x)).trans
      (le_max_right ‖x‖ (max (rho x) (1 / rho x)))).trans_lt hn
  have hnInv : 1 / rho x < (n : ℝ) :=
    ((le_max_right (rho x) (1 / rho x)).trans
      (le_max_right ‖x‖ (max (rho x) (1 / rho x)))).trans_lt hn
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hlo : 1 / ((n : ℝ) + 1) ≤ rho x := by
    apply (div_le_iff₀ hden).mpr
    have hprod : 1 < (n : ℝ) * rho x := (div_lt_iff₀ hx).mp hnInv
    nlinarith
  refine ⟨n, ?_⟩
  change x ∈ Metric.closedBall 0 ((n : ℝ) + 1) ∧
    1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1
  refine ⟨?_, hlo, by linarith⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (show ‖x‖ ≤ (n : ℝ) + 1 by linarith)

/-- Actual finite-level set integral identities force the source residual
to vanish a.e. on each level. The unrestricted test sets are genuine sets. -/
theorem DensityClass.eulerResidual_ae_zero_on_level {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) (hmeas : Measurable rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) (n : ℕ) :
    ∀ᵐ x ∂lebesgue N, x ∈ positiveLevelSet rho n → densityEulerResidual N p alpha rho x = 0 := by
  let E : Set (Space N) := positiveLevelSet rho n
  have hE : MeasurableSet E := positiveLevelSet_measurable hmeas n
  have hEf : lebesgue N E ≠ ∞ := (positiveLevelSet_measure_lt_top rho n).ne
  have hd := (positiveLevelSet_level_data n).1
  have hdM := (positiveLevelSet_level_data n).2
  have hlevels : ∀ᵐ x ∂lebesgue N, x ∈ E →
      1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1 :=
    Eventually.of_forall fun x hx => hx.2
  have hI : IntegrableOn (densityEulerResidual N p alpha rho) E (lebesgue N) :=
    (hrho.eulerResidual_integrableOn_and_integral_zero hN hp ha haN hac hmax
      hd hdM hE hEf hlevels).1
  have hzero : densityEulerResidual N p alpha rho =ᵐ[(lebesgue N).restrict E] 0 := by
    apply hI.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hS hSf
    have hSE : MeasurableSet (S ∩ E) := hS.inter hE
    have hSEf : lebesgue N (S ∩ E) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hEf)).ne
    have hSElevels : ∀ᵐ x ∂lebesgue N, x ∈ S ∩ E →
        1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1 :=
      Eventually.of_forall fun x hx => hx.2.2
    have hz := (hrho.eulerResidual_integrableOn_and_integral_zero hN hp ha haN hac hmax
      hd hdM hSE hSEf hSElevels).2
    change (∫ x, densityEulerResidual N p alpha rho x ∂((lebesgue N).restrict E).restrict S) = 0
    rw [Measure.restrict_restrict hS]
    exact hz
  exact (ae_restrict_iff' hE).mp hzero

/-- The countable ACTUAL levels exhaust the positive density set. No AE
equation or limiting optimizer is assumed instead of the original variation. -/
theorem DensityClass.densityEuler_on_positive_set {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) (hmeas : Measurable rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) :
    ∀ᵐ x ∂lebesgue N, 0 < rho x →
      SmallSetInteraction.densityPotential N alpha rho x =
        rieszDensityEnergy N alpha rho *
          ((p * alpha / ((N : ℝ) * (p - 1))) / p * rho x ^ (2 / p - 1) +
            (1 - alpha / ((N : ℝ) * (p - 1))) * rho x) := by
  have hlevels : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      x ∈ positiveLevelSet rho n → densityEulerResidual N p alpha rho x = 0 :=
    ae_all_iff.mpr fun n => hrho.eulerResidual_ae_zero_on_level hN hp ha haN hac hmeas hmax n
  filter_upwards [hlevels] with x hx
  intro hxpos
  obtain ⟨n, hn⟩ := exists_mem_positiveLevelSet hxpos
  have hz := hx n hn
  change 2 * SmallSetInteraction.densityPotential N alpha rho x -
    rieszDensityEnergy N alpha rho *
      ((p * alpha / ((N : ℝ) * (p - 1))) * (2 / p) * rho x ^ (2 / p - 1) +
        (1 - alpha / ((N : ℝ) * (p - 1))) * 2 * rho x) = 0 at hz
  linear_combination (1 / 2 : ℝ) * hz

/-- NONVACUOUS measurable centered full-class optimizer with the actual
density Euler equation, produced at EVERY original finite alpha. This is
not yet the physical unit-equation/full-own-P ground existence theorem. -/
theorem exists_centered_measurable_density_euler {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    ∃ rho : Profile N, Measurable rho ∧ (∀ x, 0 ≤ rho x) ∧ CenteredRadial rho ∧
      DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha ∧
      (∀ᵐ x ∂lebesgue N, 0 < rho x →
        SmallSetInteraction.densityPotential N alpha rho x =
          rieszDensityEnergy N alpha rho *
            ((p * alpha / ((N : ℝ) * (p - 1))) / p * rho x ^ (2 / p - 1) +
              (1 - alpha / ((N : ℝ) * (p - 1))) * rho x)) := by
  obtain ⟨eta, hcenter, heta, hemax, hfullmax⟩ :=
    exists_centered_fixed_alpha_density_maximizer hN hp ha haN hac
  obtain ⟨rho, hmeas, hnn, hrho, hAE, henergy⟩ := heta.exists_measurable_nonnegative_representative
  have hcenterRho : CenteredRadial rho := by
    obtain ⟨U, hanti, hUnn, hUAE⟩ := hcenter
    exact ⟨U, hanti, hUnn, hAE.symm.trans hUAE⟩
  have hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha :=
    (henergy alpha).trans hemax
  exact ⟨rho, hmeas, hnn, hcenterRho, hrho, hmax,
    hrho.densityEuler_on_positive_set hN hp ha haN hac hmeas hmax⟩

end TfcTf000.CriticalProfile
