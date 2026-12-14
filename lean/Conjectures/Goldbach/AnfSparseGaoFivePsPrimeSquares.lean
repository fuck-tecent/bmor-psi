import Mathlib
import Main
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.Assembly

theorem Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares : (by
  classical
  exact
    ∀ γ₁ γ₂ γ₃ γ₄ γ₅ : ℝ,
      (28 : ℝ) / 29 < γ₁ → γ₁ < 1 →
      (28 : ℝ) / 29 < γ₂ → γ₂ < 1 →
      (28 : ℝ) / 29 < γ₃ → γ₃ < 1 →
      (28 : ℝ) / 29 < γ₄ → γ₄ < 1 →
      (28 : ℝ) / 29 < γ₅ → γ₅ < 1 →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → n % 24 = 5 →
          ∃ m₁ m₂ m₃ m₄ m₅ : ℕ,
            1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃ ∧ 1 ≤ m₄ ∧ 1 ≤ m₅ ∧
            (⌊(m₁ : ℝ) ^ (1 / γ₁)⌋₊).Prime ∧
            (⌊(m₂ : ℝ) ^ (1 / γ₂)⌋₊).Prime ∧
            (⌊(m₃ : ℝ) ^ (1 / γ₃)⌋₊).Prime ∧
            (⌊(m₄ : ℝ) ^ (1 / γ₄)⌋₊).Prime ∧
            (⌊(m₅ : ℝ) ^ (1 / γ₅)⌋₊).Prime ∧
            n = (⌊(m₁ : ℝ) ^ (1 / γ₁)⌋₊) ^ 2 + (⌊(m₂ : ℝ) ^ (1 / γ₂)⌋₊) ^ 2 +
                (⌊(m₃ : ℝ) ^ (1 / γ₃)⌋₊) ^ 2 + (⌊(m₄ : ℝ) ^ (1 / γ₄)⌋₊) ^ 2 +
                (⌊(m₅ : ℝ) ^ (1 / γ₅)⌋₊) ^ 2) := by
  exact Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.proof_from_grh LFunction_eq_zero_re
