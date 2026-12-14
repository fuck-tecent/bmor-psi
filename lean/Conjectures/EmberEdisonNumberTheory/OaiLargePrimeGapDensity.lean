import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiLargePrimeGapDensity.PrimeGaps.Main

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiLargePrimeGapDensity :
    (by
  classical
  exact
    let p : ℕ → ℕ := fun n => Nat.nth Nat.Prime (n - 1)
    let count := fun (P : ℕ → Prop) (N : ℕ) =>
      ((Finset.Icc 1 N).filter P).card
    ∀ C : ℝ, 0 < C → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ≤
        (count (fun n => C * Real.log (p n : ℝ) < (p (n + 1) : ℝ) - p n) N : ℝ)) := by
  intro p count
  exact OAI.LargePrimeGaps.main
