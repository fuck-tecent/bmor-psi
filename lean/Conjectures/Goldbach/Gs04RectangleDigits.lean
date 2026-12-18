import Mathlib

theorem Conjectures.Goldbach.Gs04RectangleDigits : (by
  classical
  exact
    ∀ a b c t : ℕ, 0<b → b≤a+1 → t≤a+b*c →
      ∃ x y : ℕ, x≤a ∧ y≤c ∧ t=x+b*y) := by
  intro a b c t hb ha ht
  by_cases h : t / b ≤ c
  · refine ⟨t % b, t / b, ?_, h, (Nat.mod_add_div t b).symm⟩
    have := Nat.mod_lt t hb
    omega
  · have hc : b * c ≤ t :=
      le_trans (Nat.mul_le_mul_left b (Nat.le_of_not_ge h)) (Nat.mul_div_le t b)
    exact ⟨t - b * c, c, by omega, le_rfl, by omega⟩
