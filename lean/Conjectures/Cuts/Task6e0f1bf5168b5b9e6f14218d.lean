import Mathlib
import Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d
import Conjectures.Cuts.Task1e6f865cb896baafce502f88
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K39

theorem Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  exact CutSound.Low14.entry_of Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19
    Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d Conjectures.Cuts.Task1e6f865cb896baafce502f88
    CutSound.LowAllF.certs
