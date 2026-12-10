import Mathlib
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.HalfOdd
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25

theorem Conjectures.Cuts.Task8a134f5e610b68feac708f69 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a x hq hmax heven ha hcop hlo hhi hx
  by_cases ho : Odd (q / 2)
  · exact Conjectures.Cuts.Task8a134f5e610b68feac708f69.HalfOdd q a x hq hmax heven ho ha hcop hlo hhi hx
  · exact Conjectures.Cuts.Taska27ac046d59fdce26986bd25 q a x hq hmax heven ho ha hcop hlo hhi hx
