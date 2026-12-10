import Mathlib
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Analytic
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q15Checks
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q21Checks
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q33Checks
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q35Checks
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q39Checks
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q45Checks
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Q51Checks

theorem Conjectures.Cuts.Task1e6f865cb896baafce502f88 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → (¬∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ (0 : ℕ) < x8 ∧ x1 = x7 ^ x8) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) := by
  exact CompositeAP.CellCheck2.of_checks2 CompositeAP.uniform_bounds (by
    intro q a hm ha hc i hi
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CompositeAP.Q15Checks.finite_checks a ha hc i hi
    · exact CompositeAP.Q21Checks.finite_checks a ha hc i hi
    · exact CompositeAP.Q33Checks.finite_checks a ha hc i hi
    · exact CompositeAP.Q35Checks.finite_checks a ha hc i hi
    · exact CompositeAP.Q39Checks.finite_checks a ha hc i hi
    · exact CompositeAP.Q45Checks.finite_checks a ha hc i hi
    · exact CompositeAP.Q51Checks.finite_checks a ha hc i hi
  )
