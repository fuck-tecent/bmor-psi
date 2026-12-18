import Mathlib

theorem Conjectures.EhMomentFrontier.EhR4CharacterShift : (by
  classical
  exact ∀ (q : ℕ) [NeZero q] (f : (ZMod q)ˣ → ℝ),
    let S := fun χ : DirichletCharacter ℂ q =>
      ∑ a : (ZMod q)ˣ, (f a : ℂ) * χ (a : ZMod q)
    let T := fun ξ : DirichletCharacter ℂ q =>
      ∑ χ : DirichletCharacter ℂ q, S (ξ * χ) * star (S χ)
    ∀ ξ : DirichletCharacter ℂ q,
      T ξ = (q.totient : ℂ) *
        ∑ a : (ZMod q)ˣ, ((f a ^ 2 : ℝ) : ℂ) * ξ (a : ZMod q)) := by
  classical
  intro q hq f S T ξ
  have h (a b : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) :
      (f a : ℂ) * (ξ * χ) (a : ZMod q) * star ((f b : ℂ) * χ (b : ZMod q)) =
      ((f a : ℂ) * f b * ξ (a : ZMod q)) *
        (χ ((b : ZMod q)⁻¹) * χ (a : ZMod q)) := by
    rw [MulChar.mul_apply, star_mul, MulChar.star_apply', MulChar.inv_apply,
      Ring.inverse_unit, ZMod.inv_coe_unit, Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [T, S, star_sum, Finset.sum_mul, Finset.mul_sum, h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    (Units.isUnit _) _, Units.val_inj]
  simp [mul_ite, Complex.ofReal_pow]
  <;> ring

