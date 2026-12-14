import Mathlib

theorem Conjectures.Goldbach.AgfMatPosTwoByTwoConvexityNecessaryBound : (by
  classical
  exact ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
    (∃ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j : Fin 2, 1 ≤ X i j ∧ 1 ≤ Y i j) ∧
      2 ≤ X.det ∧ 2 ≤ Y.det ∧ X + Y = A) →
    A 0 0 + A 0 1 + A 1 0 + A 1 1 ≤ A 0 0 * A 1 1) := by
  rintro A ⟨X, Y, h, hx, hy, rfl⟩
  rw [Matrix.det_fin_two] at hx hy
  simp only [Matrix.add_apply]
  have aux (a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 ≤ (a - 1) * (b - 1) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  linarith only [hx, hy, aux _ _ (h 0 1).1 (h 1 0).1, aux _ _ (h 0 1).2 (h 1 0).2,
    aux _ _ (h 0 0).1 (h 1 1).2, aux _ _ (h 0 0).2 (h 1 1).1]
