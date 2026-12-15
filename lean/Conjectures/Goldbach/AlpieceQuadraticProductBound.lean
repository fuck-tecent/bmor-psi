import Mathlib

theorem Conjectures.Goldbach.AlpieceQuadraticProductBound : (by
  classical
  exact
    ∀ (a β : ℕ), 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6)) := by
  intro a β
  have h : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have ha : a ≤ 2 ^ a := by omega
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by
    have := Nat.pow_le_pow_left h 2
    nlinarith
  calc
    _ ≤ 2^(β+2)*(2^a)^2*(4*(2^a)^2)^2 := by gcongr
    _ = _ := by
      rw [show β + 6*a + 6 = β + 2 + a*6 + 4 by omega, pow_add _ _ 4, pow_add _ (β+2), pow_mul]
      ring
