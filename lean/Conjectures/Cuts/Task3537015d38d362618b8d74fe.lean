import Mathlib
import Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b

theorem Conjectures.Cuts.Task3537015d38d362618b8d74fe : (∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x2 + x2 < x1 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a n h11 h30 ha hcop hn _
  exact Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b q a n (by omega) (by omega) h30 ha hcop hn
