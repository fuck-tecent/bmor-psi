import Mathlib
import Main
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.UpperAndLower

theorem Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares : (by
  classical
  exact
    ∃ g₀ : ℕ, 25 ≤ g₀ ∧
      ∀ (g b : ℕ), g₀ ≤ g → b < g →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          ∃ k₀ : ℕ, 2 ≤ k₀ ∧
            ∀ k : ℕ, k₀ ≤ k →
              let A : Finset ℕ := (Finset.Icc 1 (g ^ k)).filter (fun n =>
                ∀ j : ℕ, g ^ j ≤ n → (n / (g ^ j)) % g ≠ b)
              let S : Finset ℕ := A.filter (fun n =>
                ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q ^ 2)
              c₁ * (A.card : ℝ) /
                  ((Real.log ((g ^ k : ℕ) : ℝ)) ^ 3 *
                    (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) ^ 4) ≤ (S.card : ℝ) ∧
              (S.card : ℝ) ≤ c₂ * (A.card : ℝ) / (Real.log ((g ^ k : ℕ) : ℝ)) ^ 2) := by
  exact Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.proof_from_grh
    LFunction_eq_zero_re
