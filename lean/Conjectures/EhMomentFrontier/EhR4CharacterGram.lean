import Mathlib

private theorem shiftGram : (by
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
  ring

theorem Conjectures.EhMomentFrontier.EhR4CharacterGram : (by
  classical
  exact ∀ (q : ℕ) [NeZero q] (f : (ZMod q)ˣ → ℝ),
    let S := fun χ : DirichletCharacter ℂ q =>
      ∑ a : (ZMod q)ˣ, (f a : ℂ) * χ (a : ZMod q)
    let T := fun ξ : DirichletCharacter ℂ q =>
      ∑ χ : DirichletCharacter ℂ q, S (ξ * χ) * star (S χ)
    (∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      Complex.normSq (T ξ)) =
      (q.totient : ℝ) ^ 3 * ∑ a : (ZMod q)ˣ,
        (f a ^ 2 - (∑ b : (ZMod q)ˣ, f b ^ 2) / (q.totient : ℝ)) ^ 2) := by
  classical
  intro q hq f S T
  let g := fun a : (ZMod q)ˣ => f a ^ 2
  let G := fun ξ : DirichletCharacter ℂ q =>
    ∑ a : (ZMod q)ˣ, (g a : ℂ) * ξ (a : ZMod q)
  have ht (ξ : DirichletCharacter ℂ q) :
      T ξ = (q.totient : ℂ) * G ξ := shiftGram q f ξ
  have hp : (∑ ξ : DirichletCharacter ℂ q, Complex.normSq (G ξ)) =
      (q.totient : ℝ) * ∑ a, g a ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, ← Complex.mul_conj, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    simpa only [G, one_mul, MulChar.one_apply_coe, mul_one, Complex.star_def]
      using shiftGram q g 1
  have h1 : G 1 = ((∑ a, g a : ℝ) : ℂ) := by
    simp only [G, MulChar.one_apply_coe, mul_one, Complex.ofReal_sum]
  have hn : Complex.normSq (q.totient : ℂ) = (q.totient : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast, Complex.normSq_ofReal, sq]
  have hpos : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [ht, map_mul, hn, ← Finset.mul_sum]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hp, h1, Complex.normSq_ofReal]
  simp only [g, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card_units_eq_totient, nsmul_eq_mul]
  field_simp
  ring

