import Mathlib

theorem Conjectures.Goldbach.AcantRomanovS06 : (by
  classical
  exact ∀ n p q k l : ℕ,
    n = p + 2 ^ k → n = q + 2 ^ l → k = l → p = q) := by
  classical
  intro n p q k l h₁ h₂ hkl
  subst l
  omega
