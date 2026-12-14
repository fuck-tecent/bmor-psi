import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy
import Conjectures.EmberEdisonNumberTheory.FrontierSquareShift.Goldbach.SquareShift

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierSquareShift :
    (Goldbach.MovingWindowBound →
      ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
        C * Real.log (2 * n) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
        ∃ s, 1 ≤ s ∧ s ≤ S ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2) ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q)) := by
  intro h
  exact Goldbach.goldbach_plus_two_squares_both_of
    (Goldbach.rowSumEnergyBound_of h) (Goldbach.rowDiffEnergyBound_of h)
