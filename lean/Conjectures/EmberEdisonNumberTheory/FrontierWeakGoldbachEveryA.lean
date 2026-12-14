import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeRatio

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachEveryA :
    (by
  classical
  exact ∀ a ε : ℝ, 1 < a → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun n =>
        Even n ∧ ¬ ∃ p r q : ℕ, p.Prime ∧ r.Prime ∧ q.Prime ∧ n = p + r*q ∧
          (r : ℝ) ≤ (q : ℝ) ^ (a - 1) ∧ r*q ∈ Finset.Ioc (X / 4) (X / 2)).card : ℝ) ≤ C * (X : ℝ) ^ ε) := by
  exact Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeRatio Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
