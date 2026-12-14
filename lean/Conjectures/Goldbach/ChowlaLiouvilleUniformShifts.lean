import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuOuter

theorem Conjectures.Goldbach.ChowlaLiouvilleUniformShifts : (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ h : ℕ, 1 ≤ h → h ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
        (ArithmeticFunction.liouville (n + h) : ℝ)| ≤ ε * (N : ℝ)) := by
  exact CU.outer
