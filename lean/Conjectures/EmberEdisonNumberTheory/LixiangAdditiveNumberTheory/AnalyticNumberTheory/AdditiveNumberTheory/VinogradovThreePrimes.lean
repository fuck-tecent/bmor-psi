import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachAsymptotic
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.AdditiveNumberTheory.VinogradovThreePrimes (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Filter
open LixiangAnalyticNumberTheory.PrimeDistribution

namespace LixiangAnalyticNumberTheory.AdditiveNumberTheory

theorem goldbachTernaryWeighted_asymptotic (A : ℕ) :
    (fun N : ℕ => goldbachTernaryWeighted N -
      goldbachTernarySingularSeries N * (N : ℝ) ^ 2 / 2) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ 2 / (Real.log N) ^ A) :=
  ternaryGoldbach_asymptotic siegelWalfisz A

theorem vinogradov_three_primes :
    ∀ᶠ N : ℕ in atTop, Odd N → ∃ p q r : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧
      r.Prime ∧ Odd r ∧ p + q + r = N :=
  eventually_odd_sum_three_odd_primes_of_siegelWalfisz siegelWalfisz

end LixiangAnalyticNumberTheory.AdditiveNumberTheory
