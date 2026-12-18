import Mathlib

theorem Conjectures.EhMomentFrontier.EhR4CenteredProductExpansion : (by
  classical
  exact ∀ (A B c : ℝ),
    ((A - c)^2 - (B - c)^2)^2 =
      ((A - B) * (A + B - 2*c))^2) := by
  intro A B c
  ring
