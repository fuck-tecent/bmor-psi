import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.FullRange

theorem Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let r := fun L m : ℕ =>
      ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L, ∑ c ∈ Finset.Icc 1 L,
        w (m-((2 : ℕ)^a + 2^b + 2^c))
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N → ∀ L : ℕ, (Nat.log 2 N)^3 ≤ L^4 → L ≤ Nat.log 2 N →
        (∑ m ∈ (Finset.range (N+1)).filter Odd, (r L m-2*(L : ℝ)^3)^2) ≤
          (1-δ)*2*(N : ℝ)*(L : ℝ)^6) := by
  exact GBLin.Fiber.short_saving
