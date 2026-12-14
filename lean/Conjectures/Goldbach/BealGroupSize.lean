import Mathlib.Data.Nat.Basic

theorem Conjectures.Goldbach.BealGroupSize : (by
  classical
  exact
    ∀ e : ℕ, 2 ≤ e →
    let j := (e+4095)/4096
    let d := e/j
    1 ≤ d ∧ d ≤ 4096) := by
  intro e he
  have hj : 0 < (e + 4095) / 4096 := by omega
  change 1 ≤ e / ((e + 4095) / 4096) ∧ e / ((e + 4095) / 4096) ≤ 4096
  constructor
  · apply (Nat.le_div_iff_mul_le hj).2
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hj).2
    omega
