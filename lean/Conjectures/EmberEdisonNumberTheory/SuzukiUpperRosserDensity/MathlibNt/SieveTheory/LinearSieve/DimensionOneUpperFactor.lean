import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.DimensionOneLowerFactor
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound
import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.AnalyticNumberTheory.Sieve.LinearSieve

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.DimensionOneUpperFactor (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace MathlibNt.SieveTheory.SwitchingPrinciple

noncomputable def jurkatRichertUpperLinearSieveFactor (s : ℝ) : ℝ :=
  if s ≤ 3 then
    2 * Real.exp Real.eulerMascheroniConstant / s
  else
    2 * Real.exp Real.eulerMascheroniConstant / s *
      (1 + jurkatRichertInnerIntegral s)

def DimensionOneUpperRosserDensityFundamentalLemma : Prop :=
  ∀ K ρ : ℝ, 1 < K → 0 < ρ →
    ∃ z₀ : ℝ, ∀ (S : BoundingSieve) (z Δ s : ℝ),
      z₀ ≤ z → 2 ≤ z → 0 < Δ →
      HasDimensionOneLocalProductBound S K →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
      s = Real.log Δ / Real.log z →
      3 / 2 ≤ s → s ≤ 4 →
      S.mainSum
          (LinearSieve.upperRosserWeight S.prodPrimes (Nat.floor Δ + 1)) ≤
        (jurkatRichertUpperLinearSieveFactor s + ρ) *
          AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S

end MathlibNt.SieveTheory.SwitchingPrinciple
