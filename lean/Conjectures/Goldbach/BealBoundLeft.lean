import Mathlib

theorem Conjectures.Goldbach.BealBoundLeft : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → x^a < z^c ∧ y^b < z^c) := by
  intro x y z a b c hx hy _ _ _ _ h
  rw [← h]
  exact ⟨Nat.lt_add_of_pos_right (pow_pos hy b), Nat.lt_add_of_pos_left (pow_pos hx a)⟩
