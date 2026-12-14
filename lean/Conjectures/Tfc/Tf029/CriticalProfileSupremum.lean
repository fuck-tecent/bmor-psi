import Conjectures.Tfc.Tf029.CriticalProfileFar
import Conjectures.Tfc.Tf029.CriticalProfileMovingNear

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The finite real supremum of the original entire extended-energy class

F042 / TF029, original Sections 2 and 7. Actual far finiteness and its
uniform upper bound cover EVERY nonradial DensityClass member, including
the literal minus-infinity near branch. The actual volume-one ball has
finite near form, so the supremum is a real number before any original
ground is known to exist. This supporting theorem asserts no attainment.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.CriticalProfile

/-- An actual upper bound for the entire set of extended variational values. -/
theorem variational_energy_set_bddAbove {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    BddAbove {j : WithBot ℝ | ∃ rho : Profile N,
      DensityClass N (2 / p) rho ∧ extendedEnergy rho = j} := by
  refine ⟨((AlphaZero.firstCoefficient N +
    AlphaZero.criticalTailCost N p (AlphaZero.alphaZeroWindow N p) 1 /
      AlphaZero.sphereCoefficient N : ℝ) : WithBot ℝ), ?_⟩
  rintro j ⟨rho, hrho, rfl⟩
  exact extendedEnergy_upper_bound hN hp hrho

/-- Every original nonradial member is compared with the literal supremum. -/
theorem extendedEnergy_le_variationalSupremum {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    extendedEnergy rho ≤ variationalSupremum N (2 / p) := by
  exact le_csSup (variational_energy_set_bddAbove hN hp) ⟨rho, hrho, rfl⟩

/-- The full extended supremum is a FINITE REAL and has an actual finite
legal ball lower bound. There is no maximizer or ground-existence premise. -/
theorem full_variational_supremum_finite {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ J : ℝ, variationalSupremum N (2 / p) = (J : WithBot ℝ) ∧
      (AlphaZero.criticalForm (AlphaZero.ballTrial N) : WithBot ℝ) ≤ (J : WithBot ℝ) ∧
      ∀ rho : Profile N, DensityClass N (2 / p) rho →
        extendedEnergy rho ≤ (J : WithBot ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbclass : DensityClass N (2 / p) (AlphaZero.ballTrial N) :=
    ball_density_class hN (div_pos two_pos hp0)
  have hbnear : FiniteNearForm (AlphaZero.ballTrial N) :=
    AlphaZero.ballTrial_zero_near_integrable hN
  have hb : (AlphaZero.criticalForm (AlphaZero.ballTrial N) : WithBot ℝ) ≤
      variationalSupremum N (2 / p) := by
    simpa only [extendedEnergy_eq_coe hbnear] using
      extendedEnergy_le_variationalSupremum hN hp hbclass
  have hnb : variationalSupremum N (2 / p) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hb
    exact (not_le_of_gt (WithBot.bot_lt_coe _)) hb
  obtain ⟨J, hJ⟩ := WithBot.ne_bot_iff_exists.mp hnb
  refine ⟨J, hJ.symm, ?_, ?_⟩
  · simpa only [hJ] using hb
  · intro rho hrho
    simpa only [hJ] using extendedEnergy_le_variationalSupremum hN hp hrho

/-- A separately PROVED full-class maximizer attains the literal supremum.
This transports actual MomentRecovery outputs; it is not an existence theorem. -/
theorem IsGlobalMaximizer.extendedEnergy_eq_variationalSupremum
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) {rho : Profile N}
    (hmax : IsGlobalMaximizer N (2 / p) rho) :
    extendedEnergy rho = variationalSupremum N (2 / p) := by
  apply le_antisymm (extendedEnergy_le_variationalSupremum hN hp hmax.1)
  apply csSup_le
  · exact ⟨extendedEnergy rho, rho, hmax.1, rfl⟩
  · rintro j ⟨f, hf, rfl⟩
    exact hmax.2.2 f hf

end TfcTf000.CriticalProfile
