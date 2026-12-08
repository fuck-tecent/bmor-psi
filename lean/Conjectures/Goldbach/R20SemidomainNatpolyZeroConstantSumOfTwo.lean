import Mathlib

namespace Conjectures.Goldbach.R20SemidomainNatpolyZeroConstantSumOfTwoAux

private lemma irreducible_X_nat : Irreducible (Polynomial.X : Polynomial ℕ) := by
  refine ⟨Polynomial.not_isUnit_X, ?_⟩
  intro a b hab
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hab
    exact Polynomial.X_ne_zero hab
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hab
    exact Polynomial.X_ne_zero hab
  have hd : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha hb, ← hab, Polynomial.natDegree_X]
  have h1 : (a * b).coeff 1 = 1 := by
    rw [← hab]
    simp
  rcases Nat.eq_zero_or_pos a.natDegree with ha0 | ha0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at h1 ⊢
    rw [Polynomial.coeff_C_mul] at h1
    have hc : a.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_right h1
    rw [hc, Polynomial.C_1]
    exact isUnit_one
  · right
    have hb0 : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at h1 ⊢
    rw [Polynomial.coeff_mul_C] at h1
    have hc : b.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_left h1
    rw [hc, Polynomial.C_1]
    exact isUnit_one

private lemma eq_X_of_coeff_zero_of_irreducible (f : Polynomial ℕ)
    (h0 : f.coeff 0 = 0) (hf : Irreducible f) : f = Polynomial.X := by
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
  rcases hf.isUnit_or_isUnit rfl with hX | hg
  · exact absurd hX Polynomial.not_isUnit_X
  · obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hg
    rw [Nat.isUnit_iff] at hr
    subst hr
    simp

end Conjectures.Goldbach.R20SemidomainNatpolyZeroConstantSumOfTwoAux

theorem Conjectures.Goldbach.R20SemidomainNatpolyZeroConstantSumOfTwo : (by
    classical
    exact ∀ (f : Polynomial ℕ), f.coeff 0 = 0 →
      ((∃ u v : Polynomial ℕ, Irreducible u ∧ Irreducible v ∧ f = u + v) ↔
        f = Polynomial.C 2 * Polynomial.X)) := by
  intro f hf0
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    have huv0 : u.coeff 0 + v.coeff 0 = 0 := by
      simpa [Polynomial.coeff_add] using hf0
    have hu0 : u.coeff 0 = 0 := by omega
    have hv0 : v.coeff 0 = 0 := by omega
    rw [Conjectures.Goldbach.R20SemidomainNatpolyZeroConstantSumOfTwoAux.eq_X_of_coeff_zero_of_irreducible u hu0 hu,
        Conjectures.Goldbach.R20SemidomainNatpolyZeroConstantSumOfTwoAux.eq_X_of_coeff_zero_of_irreducible v hv0 hv]
    simp [two_mul]
  · intro hf
    refine ⟨Polynomial.X, Polynomial.X,
      Conjectures.Goldbach.R20SemidomainNatpolyZeroConstantSumOfTwoAux.irreducible_X_nat,
      Conjectures.Goldbach.R20SemidomainNatpolyZeroConstantSumOfTwoAux.irreducible_X_nat, ?_⟩
    rw [hf]
    simp [two_mul]
