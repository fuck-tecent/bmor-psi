import Mathlib

theorem Conjectures.Goldbach.R20SemidomainNatpolyAdditiveAtoms : (by
    classical
    exact ∀ (f : Polynomial ℕ),
      (f ≠ 0 ∧ ∀ g h : Polynomial ℕ, f = g + h → g = 0 ∨ h = 0) ↔
      ∃ i : ℕ, f = Polynomial.X ^ i) := by
  classical
  intro f
  constructor
  · rintro ⟨hf, hatom⟩
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hf
    have hc := Polynomial.mem_support_iff.mp hi
    let r := Polynomial.monomial i (f.coeff i - 1) + f.erase i
    have hsplit : f = Polynomial.X ^ i + r := by
      calc
        f = Polynomial.monomial i (f.coeff i) + f.erase i :=
          (Polynomial.monomial_add_erase f i).symm
        _ = Polynomial.monomial i (1 + (f.coeff i - 1)) + f.erase i := by
          exact congrArg (fun c : ℕ => Polynomial.monomial i c + f.erase i) (by omega)
        _ = Polynomial.X ^ i + r := by
          simp only [r, map_add, Polynomial.monomial_one_right_eq_X_pow, add_assoc]
    rcases hatom _ _ hsplit with hx | hr
    · exact ((pow_ne_zero i Polynomial.X_ne_zero) hx).elim
    · exact ⟨i, by simpa only [hr, add_zero] using hsplit⟩
  · rintro ⟨i, rfl⟩
    refine ⟨pow_ne_zero i Polynomial.X_ne_zero, ?_⟩
    intro g h he
    have hcoeff (j : ℕ) : g.coeff j + h.coeff j = if j = i then 1 else 0 := by
      simpa only [Polynomial.coeff_add, Polynomial.coeff_X_pow] using
        congrArg (fun p : Polynomial ℕ => p.coeff j) he.symm
    have hoff (j : ℕ) (hj : j ≠ i) : g.coeff j = 0 ∧ h.coeff j = 0 := by
      have hs := hcoeff j
      rw [if_neg hj] at hs
      omega
    have hone : g.coeff i + h.coeff i = 1 := by simpa using hcoeff i
    have hor : g.coeff i = 0 ∨ h.coeff i = 0 := by omega
    have vanish (p : Polynomial ℕ) (hi : p.coeff i = 0)
        (ha : ∀ j, j ≠ i → p.coeff j = 0) : p = 0 := by
      apply Polynomial.ext
      intro j
      rw [Polynomial.coeff_zero]
      by_cases hj : j = i
      · simpa only [hj] using hi
      · exact ha j hj
    rcases hor with hg | hh
    · exact Or.inl (vanish g hg (fun j hj => (hoff j hj).1))
    · exact Or.inr (vanish h hh (fun j hj => (hoff j hj).2))
