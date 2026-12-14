import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierSubrootSharp.Goldbach.SubrootSharp

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierSubrootSharp :
    (by
  classical
  exact
    ∀ (E : ℕ → Finset ℕ), (∀ X, E X ⊆ Finset.Icc X (2 * X)) →
      (∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((E X).card : ℝ) ^ 4 ≤
          C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy (E X) (E X) : ℝ)) →
      (∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
        (((Finset.range H).filter (fun j => n₀ + d * j ∈ E X)).card : ℝ) ≤
          C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B) →
      ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((E X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)) := by
  exact Goldbach.SubrootSharp.subroot_abstract
