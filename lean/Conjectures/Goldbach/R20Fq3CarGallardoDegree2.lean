import Mathlib

namespace fq3NS

open Polynomial

lemma rep (M : Polynomial (ZMod 3)) (hM : M.Monic) (hd : M.natDegree = 2) :
    M = X ^ 2 + C (M.coeff 1) * X + C (M.coeff 0) := by
  have h2 : M.coeff 2 = 1 := by
    have := hM.coeff_natDegree
    rw [hd] at this
    exact this
  ext n
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp [h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

lemma sqf (e f : ZMod 3) (h : e ≠ 0 ∨ f ≠ 0) : Squarefree (C e * X + C f) := by
  by_cases he : e = 0
  · have hf : f ≠ 0 := by tauto
    subst he
    simp only [map_zero, zero_mul, zero_add]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hf)).squarefree
  · exact (irreducible_of_degree_eq_one (degree_linear he)).squarefree

lemma lin_le (e f : ZMod 3) : (C e * X + C f).natDegree ≤ 2 := by
  have := natDegree_linear_le (a := e) (b := f)
  omega

lemma irr1 : Irreducible (X ^ 2 + C (0 : ZMod 3) * X + C 1) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 2 + C (0 : ZMod 3) * X + C 1).natDegree = 2 := by compute_degree!
    rw [this]; decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    fin_cases x <;> decide

lemma irr2 : Irreducible (X ^ 2 + C (1 : ZMod 3) * X + C 2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 2 + C (1 : ZMod 3) * X + C 2).natDegree = 2 := by compute_degree!
    rw [this]; decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    fin_cases x <;> decide

end fq3NS

open Polynomial in
theorem Conjectures.Goldbach.R20Fq3CarGallardoDegree2 : (by
    classical
    exact ∀ (M : Polynomial (ZMod 3)), M.Monic → M.natDegree = 2 →
      ∃ P Q : Polynomial (ZMod 3), P.Monic ∧ Irreducible P ∧ P.natDegree = 2 ∧
        Squarefree Q ∧ Q.natDegree ≤ 2 ∧ M = P + Q) := by
  intro M hM hd
  have hr := fq3NS.rep M hM hd
  set a := M.coeff 1
  set b := M.coeff 0
  by_cases h : a = 0 ∧ b = 1
  · refine ⟨X ^ 2 + C (1 : ZMod 3) * X + C 2, C (a - 1) * X + C (b - 2),
      by monicity!, fq3NS.irr2, by compute_degree!, fq3NS.sqf _ _ ?_, fq3NS.lin_le _ _, ?_⟩
    · left; rw [h.1]; decide
    · rw [hr]; simp only [map_sub]; ring
  · refine ⟨X ^ 2 + C (0 : ZMod 3) * X + C 1, C (a - 0) * X + C (b - 1),
      by monicity!, fq3NS.irr1, by compute_degree!, fq3NS.sqf _ _ ?_, fq3NS.lin_le _ _, ?_⟩
    · by_contra hc
      simp only [not_or, not_not] at hc
      exact h ⟨by simpa using hc.1, sub_eq_zero.mp hc.2⟩
    · rw [hr]; simp only [map_sub]; ring
