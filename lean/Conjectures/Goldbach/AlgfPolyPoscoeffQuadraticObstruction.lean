import Mathlib

namespace AlgfPolyQuadAux

private lemma not_irred_X_add_one_sq :
    ¬ Irreducible (Polynomial.X ^ 2 + 2 * Polynomial.X + 1 : Polynomial ℤ) := by
  intro hirr
  have hfac : (Polynomial.X ^ 2 + 2 * Polynomial.X + 1 : Polynomial ℤ) =
      (Polynomial.X + 1) * (Polynomial.X + 1) := by ring
  have hnu : ¬ IsUnit (Polynomial.X + 1 : Polynomial ℤ) := by
    intro hu
    have hd : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hd1 : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 := by compute_degree!
    omega
  exact (hirr.isUnit_or_isUnit hfac).elim hnu hnu

end AlgfPolyQuadAux

theorem Conjectures.Goldbach.AlgfPolyPoscoeffQuadraticObstruction : (by
  classical
  exact ¬ ∃ g h : Polynomial ℤ,
    g.natDegree = 2 ∧ h.natDegree = 2 ∧
    (∀ k : ℕ, k ≤ 2 → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
    Irreducible g ∧ Irreducible h ∧
    g + h = 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 2) := by
  rintro ⟨g, h, hgd, hhd, hpos, hgi, hhi, hsum⟩
  have h0 : g.coeff 0 + h.coeff 0 = 2 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) hsum
    simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X] using this
  have h1 : g.coeff 1 + h.coeff 1 = 3 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 1) hsum
    simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X] using this
  have h2 : g.coeff 2 + h.coeff 2 = 2 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 2) hsum
    simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X] using this
  have hg0 : g.coeff 0 = 1 := by have := (hpos 0 (by omega)).1; have := (hpos 0 (by omega)).2; omega
  have hh0 : h.coeff 0 = 1 := by have := (hpos 0 (by omega)).1; have := (hpos 0 (by omega)).2; omega
  have hg2 : g.coeff 2 = 1 := by have := (hpos 2 (by omega)).1; have := (hpos 2 (by omega)).2; omega
  have hh2 : h.coeff 2 = 1 := by have := (hpos 2 (by omega)).1; have := (hpos 2 (by omega)).2; omega
  have hcase : g.coeff 1 = 2 ∨ h.coeff 1 = 2 := by
    have := (hpos 1 (by omega)).1; have := (hpos 1 (by omega)).2; omega
  rcases hcase with hg1 | hh1
  · have hgeq : g = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
      ext k
      by_cases hk : k ≤ 2
      · interval_cases k <;> simp [hg0, hg1, hg2, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      · have hgt : g.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have hk0 : k ≠ 0 := by omega
        have hk1 : k ≠ 1 := by omega
        have hk2 : k ≠ 2 := by omega
        have hX : (2 * Polynomial.X : Polynomial ℤ).coeff k = 0 := by
          rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, if_neg hk1.symm, mul_zero]
        simp [hk0, hk2, hX]
    rw [hgeq] at hgi
    exact AlgfPolyQuadAux.not_irred_X_add_one_sq hgi
  · have hheq : h = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
      ext k
      by_cases hk : k ≤ 2
      · interval_cases k <;> simp [hh0, hh1, hh2, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      · have hgt : h.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have hk0 : k ≠ 0 := by omega
        have hk1 : k ≠ 1 := by omega
        have hk2 : k ≠ 2 := by omega
        have hX : (2 * Polynomial.X : Polynomial ℤ).coeff k = 0 := by
          rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, if_neg hk1.symm, mul_zero]
        simp [hk0, hk2, hX]
    rw [hheq] at hhi
    exact AlgfPolyQuadAux.not_irred_X_add_one_sq hhi
