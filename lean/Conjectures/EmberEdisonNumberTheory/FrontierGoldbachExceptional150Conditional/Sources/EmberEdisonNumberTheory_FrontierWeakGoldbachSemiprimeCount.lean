import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierWeakGoldbachSemiprimeCount_Goldbach_SemiprimeCountTransfer

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeCount :
    (by
  classical
  exact ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∀ θ : ℝ, γ < θ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Finset.Icc X (2 * X)).filter fun n => Even n ∧
          (((Finset.Icc 1 n).filter (fun p => p.Prime ∧ ∃ r q : ℕ,
    r.Prime ∧ q.Prime ∧ n = p + r*q ∧
    ⌈(X : ℝ)^γ⌉₊ ≤ r ∧ r < 2 * ⌈(X : ℝ)^γ⌉₊ ∧ r*q ∈ Finset.Ioc (X / 4) (X / 2))).card : ℝ) < c * (X : ℝ) / Real.log X ^ 3).card : ℝ)
        ≤ C * (X : ℝ) ^ θ) := by
  classical
  intro γ hγ hγ₂ θ hθ
  obtain ⟨C, hC, h⟩ := Goldbach.Semiprime.fewSemiprimeSummands LFunction_eq_zero_re γ hγ hγ₂ θ hθ
  exact ⟨1 / 5120, C, by norm_num, hC, h⟩
