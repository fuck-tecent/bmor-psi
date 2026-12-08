import Mathlib

open Polynomial

namespace CexR20

lemma expand : ((1 + X ^ 2) * (1 + X ^ 2) : ℕ[X]) = 1 + C 2 * X ^ 2 + X ^ 4 := by
  simp only [map_ofNat]; ring

lemma coeff0 : (1 + C 2 * X ^ 2 + X ^ 4 : ℕ[X]).coeff 0 = 1 := by
  simp [coeff_X_pow, coeff_one, coeff_C_mul]

lemma coeff1 : (1 + C 2 * X ^ 2 + X ^ 4 : ℕ[X]).coeff 1 = 0 := by
  simp [coeff_X_pow, coeff_one, coeff_C_mul]

lemma coeff4 : (1 + C 2 * X ^ 2 + X ^ 4 : ℕ[X]).coeff 4 = 1 := by
  simp [coeff_X_pow, coeff_one, coeff_C_mul]

lemma not_unit : ¬ IsUnit (1 + X ^ 2 : ℕ[X]) := by
  intro hu
  have h := natDegree_eq_zero_of_isUnit hu
  have h2 : (1 + X ^ 2 : ℕ[X]).natDegree = 2 := by
    rw [add_comm]; rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  omega

lemma unit_coeff0 (w : ℕ[X]) (hw : IsUnit w) : w.coeff 0 ≠ 0 := by
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  intro h0
  have := congrArg (fun p => p.coeff 0) hw'
  simp [mul_coeff_zero, h0] at this

lemma zero_const_irred (v : ℕ[X]) (hv : Irreducible v) (h0 : v.coeff 0 = 0) :
    v.coeff 1 ≠ 0 := by
  obtain ⟨w, rfl⟩ := X_dvd_iff.mpr h0
  rcases hv.isUnit_or_isUnit rfl with hx | hw
  · exact absurd hx not_isUnit_X
  · rw [coeff_X_mul]; exact unit_coeff0 w hw

theorem not_stmt : ¬ (∀ (f : Polynomial ℕ), f.coeff 0 ≠ 0 → f.support.card > 1 →
      Irreducible f ∨
        ∃ u v : Polynomial ℕ, Irreducible u ∧ Irreducible v ∧ f = u + v) := by
  intro h
  have hsupp : (1 + C 2 * X ^ 2 + X ^ 4 : ℕ[X]).support.card > 1 := by
    rw [gt_iff_lt, Finset.one_lt_card]
    refine ⟨0, ?_, 4, ?_, by decide⟩
    · rw [mem_support_iff, coeff0]; decide
    · rw [mem_support_iff, coeff4]; decide
  rcases h _ (by rw [coeff0]; decide) hsupp with hirr | ⟨u, v, hu, hv, huv⟩
  · rw [← expand] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h1 | h1 <;> exact not_unit h1
  · have e0 : (1 : ℕ) = u.coeff 0 + v.coeff 0 := by rw [← coeff0, huv, coeff_add]
    have e1 : (0 : ℕ) = u.coeff 1 + v.coeff 1 := by rw [← coeff1, huv, coeff_add]
    rcases Nat.eq_zero_or_pos (u.coeff 0) with hu0 | hu0
    · have := zero_const_irred u hu hu0; omega
    · have hv0 : v.coeff 0 = 0 := by omega
      have := zero_const_irred v hv hv0; omega

end CexR20

theorem Conjectures.Cuts.Refute413b32d74130ffe3634fae48 : ¬ (by
    classical
    exact ∀ (f : Polynomial ℕ), f.coeff 0 ≠ 0 → f.support.card > 1 →
      Irreducible f ∨
        ∃ u v : Polynomial ℕ, Irreducible u ∧ Irreducible v ∧ f = u + v) :=
  CexR20.not_stmt
