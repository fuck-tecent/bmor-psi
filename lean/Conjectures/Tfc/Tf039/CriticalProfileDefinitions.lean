import Conjectures.Tfc.Tf000.OriginalRearrangement
import Conjectures.Tfc.Tf039.AlphaZeroCriticalSeparation
import Mathlib.Order.ConditionallyCompleteLattice.Basic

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
