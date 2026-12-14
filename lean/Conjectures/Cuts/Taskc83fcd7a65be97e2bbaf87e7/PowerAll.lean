import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk0
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk1
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk2
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk3
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk4

/- Adapted from yxydw98, Task526c9b49614d44d25300ea64.EngineB,
revision 77918ecd6 (Apache-2.0).

Each block encloses both integer endpoints of every step using the two
quadratic bounds for the exponential. If the common bounds are too wide,
the checker splits the block and checks both halves. -/

namespace QuadAP

theorem power_all {q a n : ℕ} (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    (ha : a < q) (hc : a.Coprime q) (hn : 10^11 ≤ n) (hx : n ≤ 10^12) :
    |∑ m ∈ Finset.range (n+1) with m % q = a % q, ArithmeticFunction.vonMangoldt m -
      (n : ℝ) / (q.totient : ℝ)| ≤ 4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact Power.result0 a n ha hc hn hx
  · exact Power.result1 a n ha hc hn hx
  · exact Power.result2 a n ha hc hn hx
  · exact Power.result3 a n ha hc hn hx
  · exact Power.result4 a n ha hc hn hx

end QuadAP
