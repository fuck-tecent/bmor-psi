import Mathlib

theorem Conjectures.Goldbach.R32QnUnitsSubset : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ x : ZMod n, IsUnit x → Q n x) := by
  intro Q n inst h2 x hx
  dsimp only [Q]
  exact Or.inl hx
