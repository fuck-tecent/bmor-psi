import Conjectures.Tfc.Tf039.CriticalProfileFar
import Conjectures.Tfc.Tf039.CriticalProfileGroundExistence
import Conjectures.Tfc.Tf039.CriticalProfileMovingNear
import Conjectures.Tfc.Tf039.CriticalProfileStrongLimits
import Mathlib.Analysis.SpecificLimits.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Nonvacuous full-class critical alpha-zero attainment

F042 / TF029, original Sections 1 and 7. Actual original ground existence
at every admissible finite alpha constructs a genuine alpha-downarrow-zero
family. The already proved EVERY-ground result supplies one strict
subsequence with the same density/root limits and full NONRADIAL maximizing
status. Its exact original gauge and nonball consequence are reused, not
replaced by a selected-branch compactness premise. The existing full extended
supremum bound then pays a finite real value attained in the entire class,
including its infinite-near branch and every m=2/p<1.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- An explicit sequence strictly inside the FULL original interval.
It is used only to pay nonvacuous attainment; the separately proved final
sequence theorem retains arbitrary alpha and arbitrary original grounds. -/
def originalCriticalAlphaSequence (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (min (N : ℝ) ((N : ℝ) * (p - 1)) / 2) * (1 / ((n : ℝ) + 1))

theorem originalCriticalAlphaSequence_domain {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) (n : ℕ) :
    0 < originalCriticalAlphaSequence N p n ∧
      originalCriticalAlphaSequence N p n < min (N : ℝ) ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hmin : 0 < min (N : ℝ) ((N : ℝ) * (p - 1)) :=
    lt_min hn (mul_pos hn (sub_pos.mpr hp))
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one hden).mpr (by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
  constructor
  · exact mul_pos (half_pos hmin) (one_div_pos.mpr hden)
  · calc
      _ ≤ min (N : ℝ) ((N : ℝ) * (p - 1)) / 2 := by
        change (min (N : ℝ) ((N : ℝ) * (p - 1)) / 2) * (1 / ((n : ℝ) + 1)) ≤ _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv (half_pos hmin).le
      _ < _ := half_lt_self hmin

theorem originalCriticalAlphaSequence_tendsto_zero (N : ℕ) (p : ℝ) :
    Tendsto (originalCriticalAlphaSequence N p) atTop (𝓝 (0 : ℝ)) := by
  change Tendsto (fun n : ℕ =>
    (min (N : ℝ) ((N : ℝ) * (p - 1)) / 2) * (1 / ((n : ℝ) + 1)))
    atTop (𝓝 (0 : ℝ))
  simpa only [mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (min (N : ℝ) ((N : ℝ) * (p - 1)) / 2)

/-- Actual original grounds, not a supplied family, pay nonempty limiting
attainment. The nonball limit is the same density furnished by the proved
all-choice source theorem, and compares with EVERY extended-energy density. -/
theorem critical_supremum_finite_attained_nonball {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ J : ℝ, variationalSupremum N (2 / p) = (J : WithBot ℝ) ∧
      ∃ rho : Profile N, CenteredRadial rho ∧ IsGlobalMaximizer N (2 / p) rho ∧
        extendedEnergy rho = (J : WithBot ℝ) ∧
        ¬ rho =ᵐ[lebesgue N] AlphaZero.ballTrial N := by
  classical
  let alpha : ℕ → ℝ := originalCriticalAlphaSequence N p
  have hadom (n : ℕ) : 0 < alpha n ∧ alpha n < min (N : ℝ) ((N : ℝ) * (p - 1)) :=
    originalCriticalAlphaSequence_domain hN hp n
  have hexists (n : ℕ) : ∃ u : Profile N,
      IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) u :=
    original_critical_ground_exists hN hp (hadom n).1
      ((hadom n).2.trans_le (min_le_left _ _))
      ((hadom n).2.trans_le (min_le_right _ _))
  choose u hu using hexists
  obtain ⟨sigma, hsigma, rho, hcenter, hmax, hm, htwo, hrootTwo, hrootQ, hnonball⟩ :=
    every_original_ground_sequence_critical_profile hN hp hadom
      (originalCriticalAlphaSequence_tendsto_zero N p) hu
  obtain ⟨J, hJ, hballLower, hfullUpper⟩ := full_variational_supremum_finite hN hp
  exact ⟨J, hJ, rho, hcenter, hmax,
    (hmax.extendedEnergy_eq_variationalSupremum hN hp).trans hJ, hnonball⟩

/-- The literal original finite-value attainment target, with no ground,
maximizer, compactness or convergence assumption. The underlying full
class remains nonradial and retains all infinite-near extended energies. -/
theorem critical_supremum_finite_attained {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ J : ℝ, variationalSupremum N (2 / p) = (J : WithBot ℝ) ∧
      ∃ rho : Profile N, CenteredRadial rho ∧ IsGlobalMaximizer N (2 / p) rho ∧
        extendedEnergy rho = (J : WithBot ℝ) := by
  obtain ⟨J, hJ, rho, hcenter, hmax, henergy, hnonball⟩ :=
    critical_supremum_finite_attained_nonball hN hp
  exact ⟨J, hJ, rho, hcenter, hmax, henergy⟩

end TfcTf000.CriticalProfile
end
end
