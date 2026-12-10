import Mathlib
import Main
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Proof

theorem Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares : (
  letI := Classical.propDecidable;
  (∀ (p₁ p₂ p₃ p₄ p₅ : ℕ),
    5 ≤ p₁ → 5 ≤ p₂ → 5 ≤ p₃ → 5 ≤ p₄ → 5 ≤ p₅ →
    p₁.Prime → p₂.Prime → p₃.Prime → p₄.Prime → p₅.Prime →
    (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2) % 24 = 5) ∧
  (∃ N₀ : ℕ, 29 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → N % 24 = 5 →
      ∃ p₁ ∈ Finset.Icc 5 N, ∃ p₂ ∈ Finset.Icc 5 N,
        ∃ p₃ ∈ Finset.Icc 5 N, ∃ p₄ ∈ Finset.Icc 5 N, ∃ p₅ ∈ Finset.Icc 5 N,
          p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₅.Prime ∧
          p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N)
) :=
  Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.proof_from_grh
    LFunction_eq_zero_re
