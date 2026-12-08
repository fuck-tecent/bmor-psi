import Mathlib

open Polynomial in
theorem Conjectures.Goldbach.PolyIntLinearTwoIrreducibles : (by
    classical
    exact ∀ f : Polynomial ℤ, f.degree = 1 →
      ∃ g h : Polynomial ℤ, Irreducible g ∧ Irreducible h ∧
        g.degree = 1 ∧ h.degree = 1 ∧ f = g + h) := by
  -- A linear polynomial c X + d over ℤ with coprime coefficients is irreducible.
  have lin : ∀ c d : ℤ, c ≠ 0 → IsRelPrime d c →
      Irreducible (C c * X + C d) ∧ (C c * X + C d).degree = 1 := by
    intro c d hc hcd
    have hdeg : (C c * X + C d).degree = 1 := degree_linear hc
    refine ⟨irreducible_of_degree_eq_one_of_isRelPrime_coeff hdeg ?_, hdeg⟩
    have h0 : (C c * X + C d).coeff 0 = d := by
      rw [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, mul_zero, zero_add]
    have h1 : (C c * X + C d).coeff 1 = c := by
      rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, mul_one, add_zero]
    rw [h0, h1]
    exact hcd
  intro f hf
  have hf' := eq_X_add_C_of_degree_le_one hf.le
  have hb : f.coeff 1 ≠ 0 := coeff_ne_zero_of_eq_degree hf
  set b := f.coeff 1
  set a := f.coeff 0
  by_cases hb1 : b = -1
  · obtain ⟨hg, hgd⟩ := lin (-2) 1 (by norm_num) isRelPrime_one_left
    obtain ⟨hh, hhd⟩ := lin 1 (a - 1) one_ne_zero isRelPrime_one_right
    refine ⟨_, _, hg, hh, hgd, hhd, ?_⟩
    rw [hf', hb1]
    simp only [map_neg, map_one, map_sub, map_ofNat]
    ring
  · have hb1' : b + 1 ≠ 0 := fun h => hb1 (by omega)
    obtain ⟨hg, hgd⟩ := lin (b + 1) 1 hb1' isRelPrime_one_left
    obtain ⟨hh, hhd⟩ := lin (-1) (a - 1) (by norm_num) (isUnit_one.neg).isRelPrime_right
    refine ⟨_, _, hg, hh, hgd, hhd, ?_⟩
    rw [hf']
    simp only [map_neg, map_one, map_sub, map_add]
    ring
