import Mathlib
import Conjectures.Erdos.EpsMrtShortExponential

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiMrtNaturalShortIntervals :
    (by
  classical
  exact
    let mult := fun f : ℕ → ℂ => ∀ m n : ℕ,
      0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n
    let oneBounded := fun f : ℕ → ℂ => ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
    let twist := fun (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) =>
      χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
    let distSq := fun (f g : ℕ → ℂ) (X : ℕ) =>
      Finset.sum ((Finset.range (X + 1)).filter Nat.Prime)
        (fun p => (1 - (f p * star (g p)).re) / (p : ℝ))
    let cutoff := fun (X H : ℕ) =>
      min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ))
    let lower := fun (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) =>
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ cutoff X H →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
          M ≤ distSq b (twist q χ t) X
    let error := fun (X H : ℕ) =>
      Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
        (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ))
    let integral := fun (b : ℕ → ℂ) (X H : ℕ) (α : ℝ) =>
      intervalIntegral (fun y : ℝ => ‖Finset.sum (Finset.Icc (Nat.floor y + 1)
        (Nat.floor (y + (H : ℝ)))) (fun n =>
        b n * Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I))‖)
        (0 : ℝ) (X : ℝ) MeasureTheory.volume
    let liou := fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)
    (∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, 10 ≤ H → H ≤ X →
      ∀ b : ℕ → ℂ, mult b → oneBounded b → ∀ M : ℝ, lower b X H M → ∀ α : ℝ,
        integral b X H α ≤ C * (H : ℝ) * (X : ℝ) * (Real.exp (-M / 20) + error X H)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, 10 ≤ H → H ≤ X → ∀ α : ℝ,
      integral liou X H α ≤ C * (H : ℝ) * (X : ℝ) * error X H)) := by
  intro mult oneBounded twist distSq cutoff lower error integral liou
  exact ⟨OAI.TwoPointCorrelations.mrtShortExponentialInput,
    OAI.TwoPointCorrelations.mrtLiouvilleShortInput⟩
