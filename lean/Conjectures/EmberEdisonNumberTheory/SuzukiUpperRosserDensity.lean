import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiUpperRosserDensityEndpointDirect
import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.JurkatRichert_JurkatRichert1965Section13HatSource

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity :
    (let F : ℝ → ℝ := fun s =>
      if s ≤ 3 then 2 * Real.exp Real.eulerMascheroniConstant / s
      else 2 * Real.exp Real.eulerMascheroniConstant / s *
        (1 + intervalIntegral (fun t : ℝ => Real.log (t - 1) / t)
          (2 : ℝ) (s - 1) MeasureTheory.volume)
    ∀ K ρ : ℝ, 1 < K → 0 < ρ →
      ∃ z₀ : ℝ, ∀ (S : BoundingSieve) (z Δ s : ℝ),
        z₀ ≤ z → 2 ≤ z → 0 < Δ →
        MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K →
        (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
        s = Real.log Δ / Real.log z → 3 / 2 ≤ s → s ≤ 4 →
        S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
          S.prodPrimes (Nat.floor Δ + 1)) ≤
          (F s + ρ) * S.prodPrimes.primeFactors.prod (fun p => 1 - S.nu p)) := by
  exact MathlibNt.SieveTheory.dimensionOneUpperRosserDensityFundamentalLemma_of_suzuki_allDepth
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatSourceContract
    (show MathlibNt.SieveTheory.SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) by
      constructor <;> norm_num)
