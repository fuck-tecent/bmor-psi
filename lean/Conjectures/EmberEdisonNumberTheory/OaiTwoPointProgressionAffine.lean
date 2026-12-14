import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiMrtPrimePerturbation
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointProgressionAffine.TwoPoint.Bounds.ProgressionDeduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiTwoPointProgressionAffine :
    (by
  classical
  exact
    let mult := fun f : ℕ → ℂ => ∀ m n : ℕ,
      0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n
    let oneBounded := fun f : ℕ → ℂ => ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
    let twist := fun (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) =>
      χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
    let distSq := fun (f g : ℕ → ℂ) (N : ℕ) =>
      Finset.sum ((Finset.range (N + 1)).filter Nat.Prime)
        (fun p => (1 - (f p * star (g p)).re) / (p : ℝ))
    let np := fun f : ℕ → ℂ =>
      ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (K : ℝ),
        Filter.Eventually (fun N : ℕ => ∀ t : ℝ, |t| ≤ (N : ℝ) →
          K ≤ distSq f (twist q χ t) N) Filter.atTop
    (∀ (f g : ℕ → ℂ), mult f → mult g → oneBounded f → oneBounded g →
      (np f ∨ np g) → ∀ h₁ h₂ : ℕ, h₁ ≠ h₂ →
      Filter.Tendsto (fun N : ℕ => Finset.sum (Finset.Icc 1 N)
        (fun n => f (n + h₁) * g (n + h₂)) / (N : ℂ)) Filter.atTop (nhds 0)) →
    (∀ (f g : ℕ → ℂ), mult f → mult g → oneBounded f → oneBounded g →
      (np f ∨ np g) → ∀ h l b : ℕ, 0 < h → 0 < l →
      Filter.Tendsto (fun N : ℕ => Finset.sum (Finset.Ioc 0 N)
        (fun n => if n % l = b % l then f n * g (n + h) else 0) / (N : ℂ))
        Filter.atTop (nhds 0)) ∧
    (∀ (f g : ℕ → ℂ), mult f → mult g → oneBounded f → oneBounded g →
      (np f ∨ np g) → ∀ a₁ a₂ b₁ b₂ : ℕ, 0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
      Filter.Tendsto (fun N : ℕ => Finset.sum (Finset.Icc 1 N)
        (fun n => f (a₁ * n + b₁) * g (a₂ * n + b₂)) / (N : ℂ)) Filter.atTop (nhds 0))) := by
  intro mult oneBounded twist distSq np hbinary
  exact ⟨OAI.TwoPointCorrelations.BinaryCorrectedElliott.progression hbinary,
    OAI.TwoPointCorrelations.BinaryCorrectedElliott.affine hbinary⟩
