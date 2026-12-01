import Mathlib
import Main
import Statements

theorem wheel_large_floor :
  ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (0 : ℝ) < x4.re → x4.re < (1 : ℝ) → DirichletCharacter.LFunction x3 x4 = (0 : ℂ) → x4.re = (1 / 2 : ℝ)) →   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log (↑x2 : ℝ) else (0 : ℝ);   have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), x2 x4 * x2 (x3 - x4);   have x4 : ℕ → ℕ → Finset ℕ := fun (x4 x5 : ℕ) => {x6 ∈ Finset.range x4 | x6.Coprime x4 ∧ (x5 + x4 - x6).Coprime x4};   ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → Even x6 → (2 : ℕ) ≤ x7 → Even x7 → Squarefree x7 → x7 ^ (12 : ℕ) ≤ x6 → (↑x6 : ℝ) ^ (1 / 24 : ℝ) ≤ (↑x7 : ℝ) → (1 / 1000 : ℝ) * (↑x6 : ℝ) * (↑x7 : ℝ) * (↑(x4 x7 x6).card : ℝ) ≤ (↑x7.totient : ℝ) ^ (2 : ℕ) * (x3 x6 + x3 (x6 + x7))) := by
  sorry
