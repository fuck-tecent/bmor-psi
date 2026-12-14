import Mathlib

theorem Conjectures.Goldbach.AgfMatEvenDimZeroNonassociateDetObstruction : (by
  classical
  exact ∀ (R : Type) [CommRing R] [IsDomain R] (k : ℕ),
    ¬ ∃ X Y : Matrix (Fin (2 * k)) (Fin (2 * k)) R,
      X + Y = 0 ∧ ¬ Associated X.det Y.det) := by
  classical
  intro R _ _ k h
  obtain ⟨X, Y, hsum, hnon⟩ := h
  have hX : X = -Y := by
    calc
      X = (X + Y) + (-Y) := by simp [add_assoc]
      _ = -Y := by rw [hsum, zero_add]
  have hdet : X.det = Y.det := by
    rw [hX, Matrix.det_neg, Fintype.card_fin, pow_mul, neg_one_sq, one_pow, one_mul]
  exact hnon (by simpa only [hdet] using Associated.refl Y.det)
