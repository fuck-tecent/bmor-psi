import Main
import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.LiLiuGoldbachS3RosserMainUpper

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper :
    (∀ ρ : ℝ, 0 < ρ →
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ (N : ℕ), Even N → ∀ (z Δ s : ℝ),
      z₀ ≤ z → 0 < Δ → s = Real.log Δ / Real.log z → 3 / 2 ≤ s → s ≤ 6 →
      let P := ((Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ ¬ p ∣ N)).prod id
      P.divisors.sum (fun d =>
        MathlibNt.SieveTheory.LinearSieve.upperRosserWeight P (Nat.floor Δ + 1) d /
          (Nat.totient d : ℝ)) ≤
        (MathlibNt.SieveTheory.suzukiContinuousUpperFactor s + ρ) *
          P.primeFactors.prod (fun p => 1 - 1 / ((p : ℝ) - 1))) := by
  intro ρ hρ
  obtain ⟨z₀, hz₀, hupper⟩ :=
    MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachS3RosserMain_upper_six ρ hρ
  refine ⟨z₀, hz₀, ?_⟩
  intro N hEven z Δ s hz hΔ hs hslo hshi
  let P := MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachS1ProdPrimes N z
  have h := hupper N hEven 0 z Δ s hz hΔ hs hslo hshi
  change _ ≤ _ * (P.primeFactors.prod (fun p => 1 - AnalyticNumberTheory.Sieve.goldbachNu p)) at h
  have hprod : (P.primeFactors.prod (fun p => 1 - AnalyticNumberTheory.Sieve.goldbachNu p)) =
      P.primeFactors.prod (fun p => 1 - 1 / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl ?_
    intro p hp
    rw [AnalyticNumberTheory.Sieve.goldbachNu_apply_prime (Nat.prime_of_mem_primeFactors hp)]
  rw [hprod] at h
  exact h
