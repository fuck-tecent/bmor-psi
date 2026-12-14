import Mathlib

theorem Conjectures.Cuts.Refute525c86930b18616a69341a9c : ¬ (by
  classical
  exact ∀ (k : ℕ), 1 ≤ k → ∀ A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ,
    ∃ (X Y : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ) (p q : ℕ),
      p.Prime ∧ q.Prime ∧ p ≠ q ∧
      X + Y = A ∧ X.det = (p : ℤ) ∧ Y.det = (q : ℤ)) := by
  classical
  intro h
  obtain ⟨X, Y, p, q, _, _, hne, hsum, hdetX, hdetY⟩ := h 1 (le_refl 1) 0
  have hY : Y = -X := eq_neg_of_add_eq_zero_right hsum
  have hdet : Y.det = X.det := by
    rw [hY, Matrix.det_neg, Fintype.card_fin]
    norm_num
  have hpq : (p : ℤ) = (q : ℤ) := by linarith
  exact hne (Int.ofNat.inj hpq)
