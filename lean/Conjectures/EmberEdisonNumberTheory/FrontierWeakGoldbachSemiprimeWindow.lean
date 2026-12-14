import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Semiprime

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow :
    (by
  classical
  exact ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∀ θ : ℝ, γ < θ →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Finset.Icc X (2 * X)).filter fun n =>
        Even n ∧ ¬ ∃ p r q : ℕ, p.Prime ∧ r.Prime ∧ q.Prime ∧ n = p + r*q ∧
          ⌈(X : ℝ) ^ γ⌉₊ ≤ r ∧ r < 2 * ⌈(X : ℝ) ^ γ⌉₊ ∧
          r*q ∈ Finset.Ioc (X / 4) (X / 2)).card : ℝ) ≤ C * (X : ℝ) ^ θ) := by
  classical
  intro γ hγ hγ₂ θ hθ
  exact Goldbach.goldbach_semiprime_exceptional_interval LFunction_eq_zero_re γ hγ hγ₂ θ hθ
