import Mathlib
import Conjectures.Goldbach.HardyRamanujan1918PartitionFunctionAsymptotic

theorem Conjectures.Goldbach.HardyRamanujan1918PartitionAsymptotic : (letI := Classical.propDecidable;
∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, N₀ ≥ 1 ∧ ∀ n : ℕ, n ≥ N₀ →
  |((Fintype.card (Nat.Partition n) : ℝ) /
      ((1 / (4 * (n : ℝ) * Real.sqrt 3)) *
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)))) - 1| ≤ ε) := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp
      Conjectures.Goldbach.HardyRamanujan1918PartitionFunctionAsymptotic) ε hε
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  simpa [Real.dist_eq] using le_of_lt (hN n hnN)
