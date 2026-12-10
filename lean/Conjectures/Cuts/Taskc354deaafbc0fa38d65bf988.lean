import Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b

/- Specializes the independently verified all-moduli bound Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b.
Analytic and computational inputs belong to its upstream contributors. -/

theorem Conjectures.Cuts.Taskc354deaafbc0fa38d65bf988 : (∀ (x1 x2 x3 : ℕ), (21 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a n hqlo hq30 ha hcop hn
  exact Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b q a n (by omega) (by omega) hq30 ha hcop hn
