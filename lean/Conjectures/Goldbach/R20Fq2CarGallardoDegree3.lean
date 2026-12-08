import Mathlib

open Polynomial

theorem Conjectures.Goldbach.R20Fq2CarGallardoDegree3 : (by
    classical
    exact ∀ (M : Polynomial (ZMod 2)), M.Monic → M.natDegree = 3 →
      ∃ P Q : Polynomial (ZMod 2), P.Monic ∧ Irreducible P ∧ P.natDegree = 3 ∧
        Squarefree Q ∧ Q.natDegree ≤ 3 ∧ M = P + Q) := by
  intro M hm hd
  let a := M.coeff 0
  let b := M.coeff 1
  let c := M.coeff 2
  have h3 : M.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  have hc : M = X ^ 3 + C c * X ^ 2 + C b * X + C a := by
    ext i
    by_cases hi : i ≤ 3
    · interval_cases i <;> simp [a, b, c, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X, h3]
    · simp [coeff_X_pow, coeff_C_mul, coeff_C, coeff_X, coeff_eq_zero_of_natDegree_lt (show M.natDegree < i by omega),
        show i ≠ 0 by omega, show 1 ≠ i by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
  have h01 (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  let P₀ : Polynomial (ZMod 2) := X ^ 3 + X + 1
  let P₁ : Polynomial (ZMod 2) := X ^ 3 + X ^ 2 + 1
  have hP₀ : P₀.Monic ∧ Irreducible P₀ ∧ P₀.natDegree = 3 := by
    have hn : P₀.natDegree = 3 := by dsimp [P₀]; compute_degree!
    refine ⟨monic_of_natDegree_le_of_coeff_eq_one 3 hn.le (by simp [P₀, coeff_X_pow, coeff_X, coeff_one]), ?_, hn⟩
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hn]; decide)
    intro z
    rcases h01 z with hz | hz <;> simp [P₀, hz, IsRoot, htwo, add_assoc]
  have hP₁ : P₁.Monic ∧ Irreducible P₁ ∧ P₁.natDegree = 3 := by
    have hn : P₁.natDegree = 3 := by dsimp [P₁]; compute_degree!
    refine ⟨monic_of_natDegree_le_of_coeff_eq_one 3 hn.le (by simp [P₁, coeff_X_pow, coeff_one]), ?_, hn⟩
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hn]; decide)
    intro z
    rcases h01 z with hz | hz <;> simp [P₁, hz, IsRoot, htwo, add_assoc]
  have hQ (u v : ZMod 2) : Squarefree (C u * X ^ 2 + X + C v) ∧
      (C u * X ^ 2 + X + C v).natDegree ≤ 3 := by
    have hder : derivative (C u * X ^ 2 + X + C v) = 1 := by
      simp [htwo]
    refine ⟨Separable.squarefree ?_, ?_⟩
    · rw [separable_def, hder]
      exact isCoprime_one_right
    · compute_degree!
  have hb := h01 b
  rcases hb with hb | hb
  · let Q := C c * X ^ 2 + X + C (a - 1)
    exact ⟨P₀, Q, hP₀.1, hP₀.2.1, hP₀.2.2, (hQ _ _).1, (hQ _ _).2, by
      rw [hc, hb]
      simp [P₀, Q, map_sub]
      have hXX : (X : Polynomial (ZMod 2)) + X = 0 := by
        have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
          rw [← C_1, ← map_add, htwo, map_zero]
        calc
          X + X = (1 + 1) * X := by rw [add_mul, one_mul]
          _ = 0 := by rw [h11, zero_mul]
      linear_combination -hXX⟩
  · let Q := C (c - 1) * X ^ 2 + X + C (a - 1)
    exact ⟨P₁, Q, hP₁.1, hP₁.2.1, hP₁.2.2, (hQ _ _).1, (hQ _ _).2, by
      rw [hc, hb]
      simp [P₁, Q, map_sub]
      ring⟩
