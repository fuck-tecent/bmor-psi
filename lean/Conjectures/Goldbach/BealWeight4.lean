import Mathlib

theorem Conjectures.Goldbach.BealWeight4 : (by
  classical
  exact
    ∀ x a H : ℕ, 0 < x → 4 ≤ a → x^a ≤ H → x^12 ≤ H^3) := by
  intro x a H hx ha h
  calc
    x ^ 12 = (x ^ 4) ^ 3 := by rw [← pow_mul]
    _ ≤ H ^ 3 := Nat.pow_le_pow_left ((Nat.pow_le_pow_right hx ha).trans h) 3
