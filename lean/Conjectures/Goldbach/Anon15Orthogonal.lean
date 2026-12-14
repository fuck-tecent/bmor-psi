import Mathlib

theorem Conjectures.Goldbach.Anon15Orthogonal : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (B : Matrix (Fin 4) (Fin 4) (ZMod n)), ∀ (t : ZMod n) (u v : Fin 4 → ZMod n),
    (∀ x : Fin 4 → ZMod n, x 3 = t*x 0 → dotProduct u x + dotProduct v (B.mulVec x) = 0) ↔
    ∃ c : ZMod n, u + B.transpose.mulVec v = c • ![-t,0,0,1]) := by
  classical
  intro n hn B t u v
  let w := u + B.transpose.mulVec v
  have e (x : Fin 4 → ZMod n) :
      dotProduct u x + dotProduct v (B.mulVec x) = dotProduct w x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← add_dotProduct]
  simp only [e]
  change _ ↔ ∃ c : ZMod n, w = c • ![-t,0,0,1]
  constructor
  · intro h
    have h₀ := h ![1,0,0,t] (by simp)
    have h₁ := h ![0,1,0,0] (by simp)
    have h₂ := h ![0,0,1,0] (by simp)
    simp [dotProduct, Fin.sum_univ_succ] at h₀ h₁ h₂
    refine ⟨w 3,?_⟩
    funext i
    fin_cases i <;> simp [h₁,h₂,eq_neg_of_add_eq_zero_left h₀]
  · rintro ⟨c,h⟩ x hx
    rw [h]
    simp [dotProduct, Fin.sum_univ_succ, hx]
    ring
