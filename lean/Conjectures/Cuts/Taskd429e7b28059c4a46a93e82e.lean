import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Combine
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LargeReady
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d
import Conjectures.Cuts.Task1e6f865cb896baafce502f88
import Conjectures.Cuts.Task7f711c3212f9c97c8f16ab2b
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d

theorem Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  exact PrimeAP.combine_bounds PrimeAP.largeReady
    Conjectures.Cuts.Task2cc7d5494c890b16a605349e
    Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d
    Conjectures.Cuts.Task1e6f865cb896baafce502f88
    Conjectures.Cuts.Task7f711c3212f9c97c8f16ab2b
    Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d
