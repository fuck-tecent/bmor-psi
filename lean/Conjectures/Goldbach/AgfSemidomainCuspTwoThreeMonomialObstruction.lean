import Mathlib

open Polynomial in
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.AgfSemidomainCuspTwoThreeMonomialObstruction : (by
  classical
  exact
    let inCusp : Polynomial ℕ → Prop := fun f => f.coeff 1 = 0
    let isCuspAtom : Polynomial ℕ → Prop := fun f =>
      inCusp f ∧ f ≠ 0 ∧ f ≠ 1 ∧
      ∀ u v : Polynomial ℕ, inCusp u → inCusp v → u * v = f → u = 1 ∨ v = 1
    (∀ k : ℕ, 4 ≤ k →
      ¬ isCuspAtom (Polynomial.C 2 * Polynomial.X ^ k) ∧
      ¬ ∃ g h : Polynomial ℕ, isCuspAtom g ∧ isCuspAtom h ∧ g + h = Polynomial.C 2 * Polynomial.X ^ k) ∧
    (∀ a : ℕ, 2 ≤ a →
      ∃ g h : Polynomial ℕ, isCuspAtom g ∧ isCuspAtom h ∧
        g + h = Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X ^ 3)) := by
  intro S atom
  constructor
  · intro k hk
    have hn : k-2 ≠ 0 := by omega
    have ho : 1 ≠ k-2 := by omega
    have notAtom (b : ℕ) : ¬atom (C b * X^k) := by
      intro h
      have he : X^2 * (C b * X^(k-2)) = (C b * X^k : Polynomial ℕ) := by
        rw [mul_left_comm, ← pow_add, show 2 + (k-2) = k by omega]
      rcases h.2.2.2 _ _ (by norm_num [S, coeff_X_pow])
          (by simp [S, coeff_X_pow, ho]) he with hu | hv
      · have hh := congrArg natDegree hu
        simp at hh
      · have hh := congrArg (fun r : Polynomial ℕ => r.coeff 0) hv
        simp [coeff_X_pow, Ne.symm hn] at hh
    refine ⟨notAtom 2, ?_⟩
    rintro ⟨g,h,hg,_,he⟩
    apply notAtom (g.coeff k)
    have eg : g = C (g.coeff k) * X^k := by
      ext i
      by_cases e : i = k
      · simp [e, coeff_X_pow]
      · have hi := congrArg (fun r : Polynomial ℕ => r.coeff i) he
        simp [coeff_X_pow, e] at hi
        simp [coeff_X_pow, e, hi.1]
    exact eg ▸ hg
  intro a ha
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
  have hbin (b : ℕ) : atom (X^2+C b*X^3) := by
    apply small _ 2 (by decide)
    · norm_num [S, coeff_C_mul, coeff_X_pow]
    · exact (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    · norm_num [coeff_C_mul, coeff_X_pow]
  refine ⟨_,_,hbin 1,hbin (a-1),?_⟩
  have he : (C a : Polynomial ℕ) = C 1 + C (a-1) := by
    rw [← map_add, show 1 + (a-1) = a by omega]
  rw [he, show (C 2 : Polynomial ℕ) = 2 by norm_num]
  ring
