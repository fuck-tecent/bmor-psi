import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioDplusSevenTwelfthsPartition.ThreeBins

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Visio-Vanitas.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/DPlusSevenTwelfths.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioDplusSevenTwelfthsPartition : (∀ (t : List ℝ), t.Pairwise (· ≥ ·) → (∀ x ∈ t, 0 ≤ x) → t.sum ≤ 7 / 12 →
      (∀ (m : ℕ) (_hm : 2 * m < t.length), (t.take (2 * m)).sum + 3 * t[2 * m] ≤ 7 / 12) →
      ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 / 3 →
      ∃ a b c : List ℝ, List.Perm t (a ++ b ++ c) ∧
        let d₁ := a.sum
        let d₂ := b.sum
        let d₃ := c.sum
        0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃ ∧ d₁ ≤ ν ∧ 2 * ν + d₂ + 2 * d₃ ≤ 1 ∧
        2 * (7 / 64 : ℝ) * (2 * ν + 2 * d₃ - d₂) + (2 * ν + 5 * d₂ + 2 * d₃) ≤ 2 ∧
        2 * (7 / 32 : ℝ) * (ν + d₃ - d₂) + (2 * ν + 5 * d₂ + 2 * d₃) ≤ 2) := by
  intro t hsort hnonneg hsum hprefix ν hν₀ hν₁
  exact SieveParity.DPlusSevenTwelfths.dplus_seven_twelfths_partition_lists
    t ⟨hsort, hnonneg, hsum, hprefix⟩ ν hν₀ hν₁
