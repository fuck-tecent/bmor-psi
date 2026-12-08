import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcJ
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcH
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcK
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcE
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SeventhRow

theorem Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 → (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) := by
  exact PrimePowerAP.CellCheck.of_checks PrimePowerAP.uniform_bounds (by
    intro q a hm ha hc i hi
    rcases hm with rfl | rfl | rfl | rfl
    · exact PrimePowerAP.Q9Checks.finite_checks a ha hc i hi
    · exact PrimePowerAP.Q25Checks.finite_checks a ha hc i hi
    · exact PrimePowerAP.Q27Checks.finite_checks a ha hc i hi
    · exact PrimePowerAP.Q49Checks.finite_checks a ha hc i hi)
