import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.LeastPrimeZeroSum
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.LinnikReduction

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.PrimeDistribution.Linnik (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace LixiangAnalyticNumberTheory.PrimeDistribution

theorem linnik_least_prime :
    ∃ C L : ℝ, 0<C ∧ 0<L ∧ ∀ {q a : ℕ} (hq : q≠0) (ha : a.Coprime q),
      (leastPrimeAP hq ha:ℝ) ≤ C*(q:ℝ)^L :=
  leastPrimeAP_polynomial_of_high_moment_zero_sum linnik_zero_sum_le

theorem linnik_least_prime_power :
    ∃ L : ℝ, 0<L ∧ ∀ {q a : ℕ} (hq : 2≤q) (ha : a.Coprime q),
      (leastPrimeAP (by omega : q≠0) ha:ℝ) ≤ (q:ℝ)^L :=
  leastPrimeAP_power_of_polynomial linnik_least_prime

theorem exists_prime_modEq_le_pow :
    ∃ L : ℝ, 0<L ∧ ∀ {q a : ℕ}, 2≤q → a.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ (p:ℝ)≤(q:ℝ)^L := by
  obtain ⟨L,hL,hbound⟩ := linnik_least_prime_power
  refine ⟨L,hL,fun {q a} hq ha => ?_⟩
  have hq' : q≠0 := by omega
  exact ⟨leastPrimeAP hq' ha,(leastPrimeAP_spec hq' ha).1,
    (leastPrimeAP_spec hq' ha).2,hbound hq ha⟩

end LixiangAnalyticNumberTheory.PrimeDistribution
