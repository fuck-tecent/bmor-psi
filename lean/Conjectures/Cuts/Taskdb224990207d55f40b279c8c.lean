import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q20Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q24Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q28Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q36Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q40Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q44Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q48Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q52Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q56Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q60Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q68Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q72Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q76Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q80Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q84Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q88Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q92Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q96Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q100Checks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q104Checks

private theorem checksForGood20 (q a : ℕ) (hm : Even4AP.Good20 q) (ha : a < q) (hc : a.Coprime q) :
    ∀ i < Even4AP.cellCount q, Even4AP.CellCheckEven.checkedEven q a i := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Even4AP.Q20Checks.finite_checks a ha hc
  · exact Even4AP.Q24Checks.finite_checks a ha hc
  · exact Even4AP.Q28Checks.finite_checks a ha hc
  · exact Even4AP.Q36Checks.finite_checks a ha hc
  · exact Even4AP.Q40Checks.finite_checks a ha hc
  · exact Even4AP.Q44Checks.finite_checks a ha hc
  · exact Even4AP.Q48Checks.finite_checks a ha hc
  · exact Even4AP.Q52Checks.finite_checks a ha hc
  · exact Even4AP.Q56Checks.finite_checks a ha hc
  · exact Even4AP.Q60Checks.finite_checks a ha hc
  · exact Even4AP.Q68Checks.finite_checks a ha hc
  · exact Even4AP.Q72Checks.finite_checks a ha hc
  · exact Even4AP.Q76Checks.finite_checks a ha hc
  · exact Even4AP.Q80Checks.finite_checks a ha hc
  · exact Even4AP.Q84Checks.finite_checks a ha hc
  · exact Even4AP.Q88Checks.finite_checks a ha hc
  · exact Even4AP.Q92Checks.finite_checks a ha hc
  · exact Even4AP.Q96Checks.finite_checks a ha hc
  · exact Even4AP.Q100Checks.finite_checks a ha hc
  · exact Even4AP.Q104Checks.finite_checks a ha hc

theorem Conjectures.Cuts.Taskdb224990207d55f40b279c8c : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → (¬∃ (x7 : ℕ), x1 = (2 : ℕ) ^ x7) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3)) := by
  intro q a n h3 h105 h4 hpow ha hc hn
  have hg := Even4AP.modulus_cases h3 h105 h4 hpow
  change q = 12 ∨ Even4AP.Good20 q at hg
  rcases hg with rfl | hm
  · exact Even4AP.Q12Checks.bound12 ha hc hn
  · exact Even4AP.CellCheckEven.of_checks20 checksForGood20 q a n hm ha hc hn
