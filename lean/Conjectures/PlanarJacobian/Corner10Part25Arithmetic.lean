import Mathlib

theorem Conjectures.PlanarJacobian.Corner10Part25Arithmetic : (by
  classical
  exact
    ∀ (r s f₁ f₂ : ℕ), s < r → r < 10 →
      2 ≤ f₁ → f₁ < 10 → 10 * f₂ = 25 * f₁ →
      let g := Nat.gcd (f₁ - 1) (f₂ - 1)
      let ρ : ℤ := ((f₂ - 1) / g : ℕ)
      let σ : ℤ := -(((f₁ - 1) / g : ℕ) : ℤ)
      ρ ≤ 10 → ρ * (r : ℤ) + σ * (s : ℤ) = 10 * ρ + 25 * σ →
        (r, s, ρ, σ) = (4, 1, 4, -1) ∨ (r, s, ρ, σ) = (2, 1, 3, -1)) := by
  intro r s f₁ f₂ hsr hr hf₁ hf₁' hratio
  have choices :
      (f₁ = 2 ∧ f₂ = 5) ∨ (f₁ = 4 ∧ f₂ = 10) ∨
      (f₁ = 6 ∧ f₂ = 15) ∨ (f₁ = 8 ∧ f₂ = 20) := by omega
  rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals norm_num [Nat.gcd]
  all_goals omega
