import Mathlib

theorem Conjectures.Goldbach.OaiStepRealDescent : (by
  classical
  exact
    ∀ (x : ℝ) (z : ℂ), (x : ℂ) = z → Transcendental ℚ z → Irrational x) := by
  rintro x z rfl h ⟨q, rfl⟩
  rw [Complex.ofReal_ratCast] at h
  exact h (isAlgebraic_ratCast ℚ q)
