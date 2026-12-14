import Mathlib

theorem Conjectures.Goldbach.AntOkpolyEisensteinMonicDegreeNSplit : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (π : NumberField.RingOfIntegers K) (n : ℕ),
    Prime π → 2 ≤ n →
    ∃ g h : Polynomial (NumberField.RingOfIntegers K),
      g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
      g.natDegree = n ∧ h.natDegree = 1 ∧
      Polynomial.X ^ n + Polynomial.X + Polynomial.C (2 * π) = g + h) := by
  classical
  intro K _ _ π n hp hn
  let R := NumberField.RingOfIntegers K
  let g : Polynomial R := Polynomial.X ^ n + Polynomial.C π
  let h : Polynomial R := Polynomial.X + Polynomial.C π
  let P : Ideal R := Ideal.span {π}
  have hpP : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hn0 : n ≠ 0 := by omega
  have hg : g.Monic := by
    apply Polynomial.monic_X_pow_add_C
    exact hn0
  have hh : h.Monic := Polynomial.monic_X_add_C π
  have hgN : g.natDegree = n := Polynomial.natDegree_X_pow_add_C
  have hdeg : g.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero, hgN]
  have hconst : g.coeff 0 = π := by
    simp [g, Polynomial.coeff_X_pow, Ne.symm hn0]
  have hgI : Irreducible g := by
    apply Polynomial.irreducible_of_eisenstein_criterion hpP
    · rw [show g.leadingCoeff = 1 from hg]
      exact (Ideal.ne_top_iff_one P).mp hpP.ne_top
    · intro i hi
      rw [hdeg] at hi
      have hil : i < n := by exact_mod_cast hi
      by_cases hi0 : i = 0
      · subst i
        rw [hconst]
        exact Ideal.subset_span (by simp)
      · simp [g, Polynomial.coeff_X_pow, hil.ne, Polynomial.coeff_C, hi0]
    · rw [hdeg]
      exact_mod_cast (show 0 < n by omega)
    · rw [hconst, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨r, he⟩
      have he' : π * 1 = π * (π * r) := by simpa [pow_two, mul_assoc] using he
      exact hp.not_isUnit (isUnit_iff_exists_inv.mpr
        ⟨r, (mul_left_cancel₀ hp.ne_zero he').symm⟩)
    · exact hg.isPrimitive
  have hhI : Irreducible h := by
    simpa [h, sub_eq_add_neg] using (Polynomial.irreducible_X_sub_C (-π))
  refine ⟨g, h, hg, hh, hgI, hhI, hgN, Polynomial.natDegree_X_add_C π, ?_⟩
  rw [show 2 * π = π + π by ring, Polynomial.C_add]
  dsimp [g, h]
  ring
