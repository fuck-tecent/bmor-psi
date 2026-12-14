import Mathlib

theorem Conjectures.Goldbach.Anon15Graph : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (B : Matrix (Fin 4) (Fin 4) (ZMod n)), B.transpose * B = -1 → B * B.transpose = -1 → ∀ u v : Fin 4 → ZMod n,
    ((∀ x : Fin 4 → ZMod n, dotProduct u x + dotProduct v (B.mulVec x) = 0) ↔ v = B.mulVec u)) := by
  intro n _ B h1 h2 u v
  have key : ∀ w x : Fin 4 → ZMod n, dotProduct w (B.mulVec x) = dotProduct (B.transpose.mulVec w) x := by
    intro w x
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  constructor
  · intro h
    have hw : u + B.transpose.mulVec v = 0 := by
      funext i
      have hi := h (Pi.single i 1)
      rw [key, ← add_dotProduct, dotProduct_single, mul_one] at hi
      simpa using hi
    have h3 : B.mulVec (u + B.transpose.mulVec v) = 0 := by rw [hw, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h2, Matrix.neg_mulVec, Matrix.one_mulVec] at h3
    exact (add_neg_eq_zero.mp h3).symm
  · rintro rfl x
    rw [key, Matrix.mulVec_mulVec, h1, Matrix.neg_mulVec, Matrix.one_mulVec, neg_dotProduct, add_neg_cancel]
