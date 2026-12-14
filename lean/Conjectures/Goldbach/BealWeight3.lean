import Mathlib

theorem Conjectures.Goldbach.BealWeight3 : (by
  classical
  exact
    ∀ x a H : ℕ, 0 < x → 3 ≤ a → x^a ≤ H → x^12 ≤ H^4) := by
  intro x a H hx ha h
  have h1 : x ^ 3 ≤ x ^ a := Nat.pow_le_pow_right hx ha
  calc x ^ 12 = (x ^ 3) ^ 4 := by ring
    _ ≤ H ^ 4 := Nat.pow_le_pow_left (le_trans h1 h) 4
