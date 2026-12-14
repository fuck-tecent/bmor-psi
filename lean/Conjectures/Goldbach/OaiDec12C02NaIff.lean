import Mathlib

theorem Conjectures.Goldbach.OaiDec12C02NaIff : (by
  classical
  exact
    ∀ {x : ℤ} {n : ℕ}, (x.natAbs ≤ n ↔ ‖x‖ ≤ n)) := by
  intro x n
  rw [Int.norm_eq_abs]
  have e : |(x:ℝ)| = (x.natAbs:ℝ) := by
    cases x with
    | ofNat m => simp
    | negSucc m => simp [Int.negSucc_eq, abs_of_nonneg, Nat.cast_nonneg]
  rw [e, Nat.cast_le]
