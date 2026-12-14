import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiElliottFiniteDefect.OrdinaryCorrelations.Elliott.MeanZeroOfNonpretentious

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiElliottFiniteDefect :
    (by
  classical
  exact
    let mult := fun f : ℕ → ℂ => ∀ m n : ℕ,
      0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n
    let defect := fun (f : ℕ → ℂ) (p : ℕ) =>
      if p.Prime then (1 - ‖f p‖) / (p : ℝ) else 0
    ∀ (f g : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      mult f → mult g → ∀ h₁ h₂ : ℕ,
      (¬ Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
        Finset.sum (Finset.Icc 1 N) (fun n => f (n + h₁) * g (n + h₂)))
        Filter.atTop (nhds 0)) →
      f 1 = 1 ∧ g 1 = 1 ∧ Summable (defect f) ∧ Summable (defect g)) := by
  exact OAI.OrdinaryCorrelations.ElliottReductions.finite_defects_of_correlation_failure
