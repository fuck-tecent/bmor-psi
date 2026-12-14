import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPrimeGapRatioDensity.PrimeGaps.RatioCorollary

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimeGapRatioDensity :
    (by
  classical
  exact
    let p : ℕ → ℕ := fun n => Nat.nth Nat.Prime (n - 1)
    let count := fun (P : ℕ → Prop) (N : ℕ) =>
      ((Finset.Icc 1 N).filter P).card
    let inc := fun n : ℕ => 1 ≤ n ∧
      (p n : ℝ) / n < (p (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)
    0 < sSup {d : ℝ | ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      d ≤ (count inc N : ℝ) / (N : ℝ)}) := by
  intro p count inc
  exact OAI.Problem344.positive_lower_density_prime_ratio_increases
