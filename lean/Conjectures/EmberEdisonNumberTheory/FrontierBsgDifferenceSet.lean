import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierBsgDifferenceSet.Goldbach.BSG

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierBsgDifferenceSet :
    (by
  classical
  exact ∃ c : ℝ, 1 ≤ c ∧ ∀ (A : Finset ℤ) (K : ℝ), A.Nonempty → 2 ≤ K →
    ((A.card : ℝ)) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
    ∃ B : Finset ℤ, B ⊆ A ∧ B.Nonempty ∧
      (A.card : ℝ) ≤ K ^ c * (B.card : ℝ) ∧ (((Finset.image₂ (· - ·) B B).card : ℝ)) ≤ K ^ c * (B.card : ℝ)) := by
  exact Goldbach.bsgStatement
