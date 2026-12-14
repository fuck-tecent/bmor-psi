import Conjectures.Tfc.Tf000.OriginalRearrangement
import Conjectures.Tfc.Tf010.AlphaZeroCriticalUpperLimit
import Conjectures.Tfc.Tf010.AlphaZeroTrialRestoring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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


section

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
