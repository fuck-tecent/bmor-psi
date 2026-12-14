import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.InghamBalance
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.ShortIntervalEstimates
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.ShortIntervalPrimeCounts

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.InghamApplications (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Filter Asymptotics
open scoped Topology

namespace LixiangAnalyticNumberTheory.PrimeDistribution

def InghamDensityEstimate : Prop :=
  ∃ D > (0:ℝ), ∀ σ ∈ Set.Icc (1/2:ℝ) 1, ∀ T : ℝ, 2 ≤ T →
    (zeroDensityN σ T : ℝ) ≤ D*T^(inghamExponent σ)*(Real.log T)^11

theorem inghamExponent_le_linear {σ : ℝ} (hσ : σ ≤ 1) :
    inghamExponent σ ≤ 3*(1-σ) :=
  div_le_self (by linarith) (by linarith)

theorem zeroDensityHypothesis_of_ingham_bound (h : InghamDensityEstimate) :
    ZeroDensityHypothesis 3 11 := by
  obtain ⟨D,hD,H⟩ := h
  refine ⟨D,hD,fun σ hσ T hT => (H σ hσ T hT).trans ?_⟩
  rw [show (Real.log T)^(11:ℝ)=(Real.log T)^11 by norm_cast]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (inghamExponent_le_linear hσ.2)) hD.le)
    (pow_nonneg (Real.log_nonneg (by linarith)) _)

theorem ingham_psi_shortInterval_of_superLogZeroFree (h : InghamDensityEstimate)
    (hZF : SuperLogZeroFreeHypothesis) {θ : ℝ} (hθ : 2/3 < θ) (hθ' : θ < 1) :
    (fun x : ℝ => Chebyshev.psi (x+x^θ)-Chebyshev.psi x) ~[atTop] fun x => x^θ :=
  psi_shortInterval_isEquivalent_of_zeroDensity (zeroDensityHypothesis_of_ingham_bound h)
    truncatedExplicitFormula hZF (by linarith) hθ' (by linarith)

theorem ingham_primePi_shortInterval_of_superLogZeroFree (h : InghamDensityEstimate)
    (hZF : SuperLogZeroFreeHypothesis) {θ : ℝ} (hθ : 2/3 < θ) (hθ' : θ < 1) :
    (fun x : ℝ => primePi (x+x^θ)-primePi x) ~[atTop] fun x => x^θ/Real.log x :=
  primePi_shortInterval_of_theta_equivalent hθ'.le (theta_shortInterval_of_psi_equivalent
    (by linarith) hθ'.le (ingham_psi_shortInterval_of_superLogZeroFree h hZF hθ hθ'))

theorem ingham_eventually_exists_prime_of_superLogZeroFree (h : InghamDensityEstimate)
    (hZF : SuperLogZeroFreeHypothesis) {θ : ℝ} (hθ : 2/3 < θ) (hθ' : θ < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x+x^θ :=
  eventually_exists_prime_shortInterval (zeroDensityHypothesis_of_ingham_bound h)
    truncatedExplicitFormula hZF (by linarith) hθ' (by linarith)

end LixiangAnalyticNumberTheory.PrimeDistribution
