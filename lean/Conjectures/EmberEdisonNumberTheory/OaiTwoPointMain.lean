import Mathlib
import Conjectures.Erdos.EpsMrtShortExponential
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPointCorrelations.FinalMain

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain :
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
    let liou := fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)
    let affine := fun (f g : ℕ → ℂ) (a₁ a₂ b₁ b₂ N : ℕ) =>
      Finset.sum (Finset.Icc 1 N) (fun n => f (a₁ * n + b₁) * g (a₂ * n + b₂))
    (∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ, 0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
        ‖affine liou liou a₁ a₂ b₁ b₂ ⌊X⌋₊‖ ≤ C * X / Real.rpow (Real.log X) c) ∧
    (∀ (f g : ℕ → ℂ), mult f → mult g → oneBounded f → oneBounded g →
      (np f ∨ np g) → ∀ h₁ h₂ : ℕ, h₁ ≠ h₂ →
        Filter.Tendsto (fun N : ℕ => Finset.sum (Finset.Icc 1 N)
          (fun n => f (n + h₁) * g (n + h₂)) / (N : ℂ)) Filter.atTop (nhds 0)) ∧
    (∀ (f g : ℕ → ℂ), mult f → mult g → oneBounded f → oneBounded g →
      (np f ∨ np g) → ∀ a₁ a₂ b₁ b₂ : ℕ, 0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
        Filter.Tendsto (fun N : ℕ => affine f g a₁ a₂ b₁ b₂ N / (N : ℂ)) Filter.atTop (nhds 0))) := by
  intro mult oneBounded twist distSq np liou affine
  exact ⟨OAI.OrdinaryTwoPointCorrelations.liouville_log_saving,
    OAI.OrdinaryTwoPointCorrelations.binary_corrected_elliott,
    OAI.OrdinaryTwoPointCorrelations.affine_corrected_elliott⟩
