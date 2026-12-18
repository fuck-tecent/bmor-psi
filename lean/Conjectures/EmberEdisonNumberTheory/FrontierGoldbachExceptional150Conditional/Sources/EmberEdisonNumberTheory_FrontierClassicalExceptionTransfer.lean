import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierClassicalExceptionTransfer_Goldbach_ClassicalForm

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierClassicalExceptionTransfer :
    (by
      classical
      exact ∀ t : ℝ, 0 ≤ t →
        (∀ θ : ℝ, t < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
          ((Goldbach.sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ) →
        ∀ θ : ℝ, t < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
          ((((Finset.Icc 4 X).filter (fun n =>
            Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℕ) : ℝ) ≤
              C * (X : ℝ) ^ θ) := by
  exact Goldbach.classical_bound_of_dyadic_bound
