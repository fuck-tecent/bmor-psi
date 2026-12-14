import Mathlib
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.BridgeAndCheckA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q7Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q13Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q17Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q31Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q37Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43Checks
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47Checks

theorem Conjectures.Cuts.Task2cc7d5494c890b16a605349e : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) := by
  intro x1 x2 x3 h3 h51 ho hp ha hc hn
  exact PrimeAP.CellCheck3.of_checks3 (by
    intro q a hm ha' hc' i hi
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PrimeAP.Q3Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q5Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q7Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q11Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q13Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q17Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q19Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q23Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q29Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q31Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q37Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q41Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q43Checks.checked a ha' hc' i hi
    · exact PrimeAP.Q47Checks.checked a ha' hc' i hi)
    x1 x2 x3 h3 h51 ho hp ha hc hn
