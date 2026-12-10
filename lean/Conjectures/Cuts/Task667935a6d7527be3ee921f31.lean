import Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b

/- Corollary of the independently verified all-moduli q ≤ 30 bound
Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b, read at repository snapshot
e6583f2d. All analytic and computational input belongs to that contribution. -/

theorem Conjectures.Cuts.Task667935a6d7527be3ee921f31 : (∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a n hqlo hq30 ha hcop hn
  exact Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b
    q a n (by omega) (by omega) hq30 ha hcop hn
