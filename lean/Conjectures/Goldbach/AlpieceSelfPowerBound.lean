import Mathlib

theorem Conjectures.Goldbach.AlpieceSelfPowerBound : (by
  classical
  exact
    ∀ (g : ℕ), g ^ g ≤ 2 ^ (g * g)) := by
  intro g
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := g)).le g
