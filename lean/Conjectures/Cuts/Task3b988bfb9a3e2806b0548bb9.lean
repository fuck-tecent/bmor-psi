import Main
import Mathlib
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08

theorem Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (100000000000 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 h3 h105 hodd hlt hcop hlo h12 hhi
  have hhi' : x3 ≤ (10 : ℕ) ^ (11 : ℕ) := le_trans hhi (by norm_num)
  by_cases hp : Nat.Prime x1
  · exact Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d x1 x2 x3 h3 h105 hodd hp hlt hcop hlo h12 hhi'
  · exact T3B988.compAll x1 x2 x3 h3 h105 hodd hp hlt hcop hlo h12 hhi'
