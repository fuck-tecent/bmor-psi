import Mathlib
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.EmberEdisonNumberTheory.PrimeGap186FromPhysicalIntegrals.GapReduction
import Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation

/-
SPDX-License-Identifier: Apache-2.0
Adapts PrimeGaps186 from OpenAI and contributors.
-/

theorem Conjectures.EmberEdisonNumberTheory.PrimeGap186FromPhysicalIntegrals :
    (PrimeGap186.PhysicalIntegralBounds →

    (∀ H : Finset ℤ, H.card = 40 →
      (∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a) →
      Set.Infinite {n : ℤ | 2 ≤ (H.filter (fun h => (n + h).toNat.Prime)).card}) ∧
    Filter.liminf
      (fun n : ℕ => (Nat.nth Nat.Prime (n + 1) : EReal) - (Nat.nth Nat.Prime n : EReal))
      Filter.atTop ≤ (186 : EReal)) := by
  intro hIntegrals
  exact ⟨PrimeGap186.PhysicalIntegralBridge.dhl_40_2 Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation hIntegrals,
    PrimeGap186.PhysicalIntegralBridge.primeGapLiminf_le_186 Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation hIntegrals⟩
