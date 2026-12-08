import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem Conjectures.Goldbach.R20MatrixHuWeiZero : (by
    classical
    exact ∀ (p q : ℤ),
      (∃ X Y : Matrix (Fin 2) (Fin 2) ℤ, X + Y = 0 ∧ X.det = p ∧ Y.det = q) ↔ p = q) := by
  intro p q
  constructor
  · rintro ⟨X, Y, hXY, hp, hq⟩
    have hY : Y = (-1 : ℤ) • X := by
      rw [eq_neg_of_add_eq_zero_right hXY, neg_one_smul]
    rw [← hp, ← hq, hY, Matrix.det_smul]
    simp
  · intro hpq
    subst hpq
    let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -p else 0)
    refine ⟨X, -X, add_neg_cancel X, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp [X]
    · have hX : -X = (-1 : ℤ) • X := by simp
      rw [hX, Matrix.det_smul]
      simp [Matrix.det_fin_two, X]
