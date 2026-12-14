import Mathlib
import Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares

theorem Conjectures.Goldbach.Legendre1798ThreeSquareTheorem : (letI := Classical.propDecidable;
∀ n : ℕ, (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) ↔
  ¬(∃ u v : ℕ, n = 4 ^ u * (8 * v + 7))) := by
  exact Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares.2
