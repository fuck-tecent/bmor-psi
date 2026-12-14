import Mathlib

open Polynomial in
set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.AgfSemidomainCuspTwoThreeInfiniteZeroConstAtoms : (by
  classical
  exact
    let inCusp : Polynomial ℕ → Prop := fun f => f.coeff 1 = 0
    let isCuspAtom : Polynomial ℕ → Prop := fun f =>
      inCusp f ∧ f ≠ 0 ∧ f ≠ 1 ∧
      ∀ u v : Polynomial ℕ, inCusp u → inCusp v → u * v = f → u = 1 ∨ v = 1
    isCuspAtom (Polynomial.X ^ 2) ∧
    isCuspAtom (Polynomial.X ^ 3) ∧
    (Polynomial.X ^ 2 : Polynomial ℕ) ^ 3 = (Polynomial.X ^ 3 : Polynomial ℕ) ^ 2 ∧
    (∀ a : ℕ, 1 ≤ a → isCuspAtom (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X ^ 3))) := by
  intro S atom
  have small (f : Polynomial ℕ) (k : ℕ) (hk : k ≠ 0) (hs : S f) (hd : f.natDegree ≤ 3)
      (hc : f.coeff k = 1) : atom f := by
    have hf : f ≠ 0 := by
      intro h
      simp [h] at hc
    refine ⟨hs, hf, ?_, ?_⟩
    · intro h
      simp [h, coeff_one, hk] at hc
    intro u v hu hv e
    have huv : u*v ≠ 0 := e ▸ hf
    have hdeg (g : Polynomial ℕ) (h : S g) (hg : g ≠ 0) : g.natDegree ≠ 1 := by
      intro he
      apply leadingCoeff_ne_zero.mpr hg
      rw [← coeff_natDegree, he]
      exact h
    have hconst (g r : Polynomial ℕ) (hg : g.natDegree = 0) (hr : g*r = f) : g = 1 := by
      have h := congrArg (fun p : Polynomial ℕ => p.coeff k) hr
      change (g*r).coeff k = f.coeff k at h
      rw [eq_C_of_natDegree_eq_zero hg, coeff_C_mul, hc] at h
      rw [eq_C_of_natDegree_eq_zero hg, Nat.eq_one_of_mul_eq_one_right h, map_one]
    have h₁ := left_ne_zero_of_mul huv
    have h₂ := right_ne_zero_of_mul huv
    rw [← e, natDegree_mul h₁ h₂] at hd
    have du := hdeg u hu h₁
    have dv := hdeg v hv h₂
    rcases (show u.natDegree = 0 ∨ v.natDegree = 0 by omega) with h | h
    · exact Or.inl (hconst u v h e)
    · exact Or.inr (hconst v u h ((mul_comm _ _).trans e))
  refine ⟨small _ 2 (by decide) ?_ ?_ ?_, small _ 3 (by decide) ?_ ?_ ?_, by ring, ?_⟩
  all_goals norm_num [S, coeff_X_pow]
  intro a _
  apply small _ 2 (by decide)
  · norm_num [S, coeff_C_mul, coeff_X_pow]
  · exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  · norm_num [coeff_C_mul, coeff_X_pow]
