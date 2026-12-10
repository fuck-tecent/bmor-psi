import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17
import Conjectures.Cuts.Task1456d31ee3f0184895bdb826.Scale

theorem Conjectures.Cuts.Task1456d31ee3f0184895bdb826 : (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :=
  Af9deScale.upper_from_half Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17
