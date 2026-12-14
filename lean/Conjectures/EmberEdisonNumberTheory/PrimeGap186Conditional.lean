import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186.Kloosterman
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.GapReduction

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

theorem Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional :
    (RankThreeKloostermanBound186 →
    RankTwoKloostermanCorrelationBound186 →
    PrimeGap186.PhysicalIntegralBounds →

    (∀ H : Finset ℤ, H.card = 40 →
      (∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a) →
      Set.Infinite {n : ℤ | 2 ≤ (H.filter (fun h => (n + h).toNat.Prime)).card}) ∧
    Filter.liminf
      (fun n : ℕ => (Nat.nth Nat.Prime (n + 1) : EReal) - (Nat.nth Nat.Prime n : EReal))
      Filter.atTop ≤ (186 : EReal)) := by
  intro hRankThree hCorrelation hIntegrals
  exact ⟨PrimeGap186.dhl_40_2 hRankThree hCorrelation hIntegrals,
    PrimeGap186.primeGapLiminf_le_186 hRankThree hCorrelation hIntegrals⟩
