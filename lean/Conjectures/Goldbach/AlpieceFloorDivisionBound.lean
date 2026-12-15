import Mathlib

theorem Conjectures.Goldbach.AlpieceFloorDivisionBound : (by
  classical
  exact
    ∀ {a b : ℕ} (hb : 0 < b) (h : b ≤ a), a ≤ 2 * b * (a / b)) := by
  intro a b hb h
  have h₁ := Nat.mod_lt a hb
  have h₂ := Nat.mod_add_div a b
  have h₃ : b ≤ b * (a / b) := Nat.le_mul_of_pos_right _ (Nat.div_pos h hb)
  rw [mul_assoc]
  omega
