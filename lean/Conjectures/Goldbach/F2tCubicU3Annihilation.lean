import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach



theorem F2tCubicU3Annihilation :
    ∀ (R : Type) [CommRing R] [CharP R 2] (u z b₁ b₂ b₃ : R),
      (u + z) ^ 3 + (u + b₁ + z) ^ 3 + (u + b₂ + z) ^ 3 + (u + b₁ + b₂ + z) ^ 3 +
      (u + b₃ + z) ^ 3 + (u + b₁ + b₃ + z) ^ 3 + (u + b₂ + b₃ + z) ^ 3 +
      (u + b₁ + b₂ + b₃ + z) ^ 3 = 0 := by
  intro R _ _ u z b₁ b₂ b₃
  have even0 : ∀ n : ℕ, ((2 * n : ℕ) : R) = 0 := by
    intro n; rw [CharP.cast_eq_zero_iff R 2]; exact ⟨n, rfl⟩
  have h24 : (24 : R) = 0 := by simpa using even0 12
  have h12 : (12 : R) = 0 := by simpa using even0 6
  have h8 : (8 : R) = 0 := by simpa using even0 4
  have h6 : (6 : R) = 0 := by simpa using even0 3
  have h4 : (4 : R) = 0 := by simpa using even0 2
  ring_nf
  simp [h24, h12, h8, h6, h4]

end Conjectures.Goldbach
