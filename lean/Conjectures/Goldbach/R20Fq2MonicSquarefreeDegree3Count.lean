import Mathlib

open Polynomial

theorem Conjectures.Goldbach.R20Fq2MonicSquarefreeDegree3Count : (by
    classical
    exact (Finset.univ.filter (fun c : Fin 3 → ZMod 2 =>
      let P := (∑ i : Fin 3, Polynomial.C (c i) *
        (Polynomial.X : Polynomial (ZMod 2)) ^ (i : ℕ)) +
      (Polynomial.X : Polynomial (ZMod 2)) ^ 3
      Squarefree P)).card = 4) := by
  classical
  let P (c : Fin 3 → ZMod 2) : Polynomial (ZMod 2) :=
    (∑ i : Fin 3, C (c i) * X ^ (i : ℕ)) + X ^ 3
  change (Finset.univ.filter (fun c => Squarefree (P c))).card = 4
  have h01 (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  have hp (c : Fin 3 → ZMod 2) : P c = C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + X ^ 3 := by
    simp [P, Fin.sum_univ_three]
  have hs (c : Fin 3 → ZMod 2) : Squarefree (P c) ↔ c 0 + c 1 * c 2 ≠ 0 := by
    let b := c 1
    have hb2 : b ^ 2 = b := by rcases h01 b with h | h <;> simp [h]
    have hb3 : b ^ 3 = b := by rcases h01 b with h | h <;> simp [h]
    have hd : derivative (P c) = (X - C b) ^ 2 := by
      have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
        rw [← C_1, ← map_add, htwo, map_zero]
      have h2 : (2 : ZMod 2) = 0 := by decide
      have he : (X - C b) ^ 2 = X ^ 2 + C b := by
        have hc : C b ^ 2 = C b := by rw [← map_pow, hb2]
        calc
          _ = X ^ 2 + C b ^ 2 - (1 + 1) * X * C b := by ring
          _ = _ := by rw [h11, hc]; simp
      rw [he, hp]
      simp [htwo, h2, b, add_comm]
    have he : (P c).eval b = c 0 + c 1 * c 2 := by
      rw [hp]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hb2, hb3]
      have hbb : b * b + b = 0 := by rcases h01 b with h | h <;> simp [h, htwo]
      change c 0 + b * b + c 2 * b + b = c 0 + b * c 2
      linear_combination hbb
    rw [← PerfectField.separable_iff_squarefree, separable_def, hd,
      IsCoprime.pow_right_iff (by decide : 0 < 2), isCoprime_comm]
    have hir := irreducible_X_sub_C b
    constructor
    · intro h hz
      have hdiv : X - C b ∣ P c := dvd_iff_isRoot.mpr (he.trans hz)
      exact hir.not_isUnit (h.isUnit_of_dvd' (dvd_refl _) hdiv)
    · intro h
      refine (hir.isCoprime_or_dvd (P c)).resolve_right ?_
      intro hdiv
      exact h (he.symm.trans (dvd_iff_isRoot.mp hdiv))
  have hf : Finset.univ.filter (fun c => Squarefree (P c)) =
      Finset.univ.filter (fun c : Fin 3 → ZMod 2 => c 0 + c 1 * c 2 ≠ 0) := by
    ext c
    simp [hs]
  rw [hf]
  decide
