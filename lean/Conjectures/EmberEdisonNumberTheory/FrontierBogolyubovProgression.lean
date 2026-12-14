import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierBogolyubovProgression.Goldbach.Bogolyubov

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierBogolyubovProgression :
    (by
  classical
  exact ∀ (B : Finset ℤ) (D : ℝ), B.Nonempty → 1 ≤ D →
    ((Finset.image₂ (· - ·) B B).card : ℝ) ≤ D * B.card →
    ∃ (d : ℤ) (L : ℕ), (L = 0 ∨ d ≠ 0) ∧
      (∀ j : ℤ, |j| ≤ (L : ℤ) →
        j * d ∈ Finset.image₂ (· - ·) (Finset.image₂ (· + ·) B B) (Finset.image₂ (· + ·) B B)) ∧
      Real.log B.card ≤ (2 : ℝ)^73 * (1 + Real.log D)^(5 : ℕ) * (1 + Real.log (2 * (L : ℝ) + 1))) := by
  exact Goldbach.longProgression_fifthPower
