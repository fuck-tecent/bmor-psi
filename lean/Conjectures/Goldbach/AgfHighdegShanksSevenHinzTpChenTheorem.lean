import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BombieriVinogradov
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7ChenAssembly
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7TargetReduction

theorem Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1}
    let mk7 : ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a b c =>
      Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)
    let tr7 : ℤ → ℤ → ℤ → ℤ := fun a b c => 3 * a - b + 5 * c
    let s27 : ℤ → ℤ → ℤ → ℤ := fun a b c => 3 * a ^ 2 - 2 * a * b + 10 * a * c - 2 * b ^ 2 - b * c + 6 * c ^ 2
    let nm7 : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c + 6 * a * c ^ 2 + b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3
    ∃ N₀ : ℕ, ∀ a b c : ℤ,
      0 < tr7 a b c → 0 < s27 a b c → (N₀ : ℤ) ≤ nm7 a b c →
      ∃ x₁ y₁ z₁ x₂ y₂ z₂ : ℤ,
        0 < tr7 x₁ y₁ z₁ ∧ 0 < s27 x₁ y₁ z₁ ∧ 0 < nm7 x₁ y₁ z₁ ∧
        0 < tr7 x₂ y₂ z₂ ∧ 0 < s27 x₂ y₂ z₂ ∧ 0 < nm7 x₂ y₂ z₂ ∧
        Prime (mk7 x₁ y₁ z₁) ∧
        (Prime (mk7 x₂ y₂ z₂) ∨ ∃ u v : Polynomial ℤ ⧸ I, Prime u ∧ Prime v ∧ mk7 x₂ y₂ z₂ = u * v) ∧
        x₁ + x₂ = a ∧ y₁ + y₂ = b ∧ z₁ + z₂ = c) :=
  Shanks7.shanks7_chen_frozen
    (Shanks7.balancedChen_of_bv Shanks7.shanks_bv_boxW_prime_count Shanks7.shanks_bv_chen_bilinear)
