import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiMrtPrimePerturbation.TwoPoint.PublishedInputs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiMrtPrimePerturbation :
    (by
  classical
  exact
    let distance := fun (f g : ℕ → ℂ) (N : ℕ) =>
      Finset.sum ((Finset.range (N + 1)).filter Nat.Prime)
        (fun p => (1 - (f p * star (g p)).re) / (p : ℝ))
    let twist := fun (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) =>
      χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
    let lower := fun (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) =>
      ∀ q : ℕ, 0 < q →
        (q : ℝ) ≤ min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ)) →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
          M ≤ distance b (twist q χ t) X
    ∀ (f : ℕ → ℂ),
      (∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (K : ℝ),
        Filter.Eventually (fun N : ℕ => ∀ t : ℝ, |t| ≤ (N : ℝ) →
          K ≤ distance f (twist q χ t) N) Filter.atTop) →
      (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
      ∀ (P : Finset ℕ) (H : ℕ) (M : ℝ),
        Filter.Eventually (fun N : ℕ => ∀ b : ℕ → ℂ, (∀ n : ℕ, 0 < n → ‖b n‖ ≤ 1) →
          (∀ p : ℕ, Nat.Prime p → p ∉ P → b p = f p) → lower b N H M) Filter.atTop) := by
  intro distance twist lower f hfnp hf P H M
  exact OAI.TwoPointCorrelations.UniformlyNonpretentious.eventually_mrt_lower_bound hfnp hf P H M
