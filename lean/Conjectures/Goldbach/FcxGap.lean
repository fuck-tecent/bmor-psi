import Mathlib

theorem Conjectures.Goldbach.FcxGap : (by
  classical
  exact
    ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → a*b+b*c+c*a < a*b*c →
    42*(a*b+b*c+c*a) ≤ 41*a*b*c) := by
  intro a b c ha hb hc hh
  rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ 7 ≤ a) with rfl | rfl | rfl | rfl | rfl | ha7 <;>
  rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ 7 ≤ b) with rfl | rfl | rfl | rfl | rfl | hb7 <;>
  rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ 7 ≤ c) with rfl | rfl | rfl | rfl | rfl | hc7 <;>
  first
  | omega
  | nlinarith
  | nlinarith [Nat.mul_le_mul (le_refl (a*b)) ‹7 ≤ c›, Nat.mul_le_mul (le_refl (b*c)) ‹7 ≤ a›,
      Nat.mul_le_mul (le_refl (c*a)) ‹7 ≤ b›]
