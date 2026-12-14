import Mathlib

theorem Conjectures.Goldbach.AntoMatEisensteinHermitianDetAndFfourFreedom : (by
  classical
  exact
    let detEH : ℤ → ℤ → ℤ → ℤ → ℤ := fun a d x y => a * d - (x ^ 2 + x * y + y ^ 2)
    (∀ a d x y : ℤ, 0 < a → 0 < d → 2 * (x ^ 2 + x * y + y ^ 2) ≤ a * d → 0 < detEH a d x y) ∧
    (∀ A D X Y : ℤ, ∃ a₁ d₁ x₁ y₁ a₂ d₂ x₂ y₂ : ℤ,
      Odd (detEH a₁ d₁ x₁ y₁) ∧ Odd (detEH a₂ d₂ x₂ y₂) ∧
      a₁ + a₂ = A ∧ d₁ + d₂ = D ∧ x₁ + x₂ = X ∧ y₁ + y₂ = Y)) := by
  dsimp only
  constructor
  · intro a d x y ha hd h
    linarith [mul_pos ha hd]
  · intro A D X Y
    have aux (t : ℤ) : Odd (0 - (1 + t + t ^ 2)) := by
      obtain ⟨k,hk⟩ := Int.even_mul_succ_self t
      exact ⟨-k-1, by linarith⟩
    refine ⟨A, 0, 1, Y-1, 0, D, X-1, 1, ?_, ?_, by ring, by ring, by ring, by ring⟩
    · convert aux (Y-1) using 1 <;> ring
    · convert aux (X-1) using 1 <;> ring
