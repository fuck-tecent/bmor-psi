import Mathlib

theorem Conjectures.Goldbach.TgfqtFiber : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    ∀ h B Q u v W : Polynomial K, h+B*u = Q*v → h+B*(u+Q*W) = Q*(v+B*W)) := by
  intro K _ _ q h B Q u v W base
  rw [mul_add, ← add_assoc, base, mul_add Q, mul_left_comm B Q W]
