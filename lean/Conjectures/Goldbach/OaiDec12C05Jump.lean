import Mathlib

theorem Conjectures.Goldbach.OaiDec12C05Jump : (by
  classical
  exact
    ∀ {x y z i j : ℕ} (h : x < z) (hy : 0 < y) (hij : i < j), x * z^i < y * z^j) := by
  intro x y z i j h hy hij
  have hz : 0 < z := lt_of_le_of_lt (Nat.zero_le _) h
  calc
    x * z^i < z * z^i := Nat.mul_lt_mul_of_pos_right h (pow_pos hz _)
    _ = z^(i+1) := by rw [pow_succ']
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ y * z^j := Nat.le_mul_of_pos_left _ hy
