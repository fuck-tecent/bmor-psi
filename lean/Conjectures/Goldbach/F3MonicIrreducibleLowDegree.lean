import Mathlib

theorem Conjectures.Goldbach.F3MonicIrreducibleLowDegree : (by
    classical
    exact ∀ f : Polynomial (ZMod 3), f.Monic → f.natDegree ≤ 2 →
      (Irreducible f ↔ f = Polynomial.X ∨ f = Polynomial.X + 1 ∨ f = Polynomial.X + 2 ∨
        f = Polynomial.X ^ 2 + 1 ∨ f = Polynomial.X ^ 2 + Polynomial.X + 2 ∨
        f = Polynomial.X ^ 2 + 2 * Polynomial.X + 2)) := by
  intro f hmon hdeg
  -- A polynomial of degree at most two is determined by three coefficients.
  have key : ∀ T : Polynomial (ZMod 3), T.natDegree ≤ 2 →
      (f = T ↔ f.coeff 0 = T.coeff 0 ∧ f.coeff 1 = T.coeff 1 ∧ f.coeff 2 = T.coeff 2) := by
    intro T hT
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩
      ext n
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | n + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [key Polynomial.X (by compute_degree!), key (Polynomial.X + 1) (by compute_degree!),
    key (Polynomial.X + 2) (by compute_degree!), key (Polynomial.X ^ 2 + 1) (by compute_degree!),
    key (Polynomial.X ^ 2 + Polynomial.X + 2) (by compute_degree!),
    key (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) (by compute_degree!)]
  simp [Polynomial.coeff_X, Polynomial.coeff_one]
  have hlead := hmon.coeff_natDegree
  obtain h0 | h1 | h2 : f.natDegree = 0 ∨ f.natDegree = 1 ∨ f.natDegree = 2 := by omega
  · -- Degree zero: f = 1 is a unit.
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon h0
    have hirr : ¬ Irreducible f := by
      rw [hf1]
      exact not_irreducible_one
    rw [h0] at hlead
    have e1 : f.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have e2 : f.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [iff_false_intro hirr, hlead, e1, e2]
    decide
  · -- Degree one: always irreducible.
    have hirr : Irreducible f := by
      apply Polynomial.irreducible_of_degree_eq_one
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, h1]
      rfl
    rw [h1] at hlead
    have e2 : f.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [iff_true_intro hirr, hlead, e2]
    generalize f.coeff 0 = a
    revert a
    decide
  · -- Degree two: irreducible exactly when there is no root.
    rw [h2] at hlead
    have hirr : Irreducible f ↔ ∀ x : ZMod 3, f.coeff 0 + f.coeff 1 * x + x ^ 2 ≠ 0 := by
      rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
        Multiset.eq_zero_iff_forall_notMem]
      apply forall_congr'
      intro x
      rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def,
        Polynomial.eval_eq_sum_range, h2]
      simp [Finset.sum_range_succ, hlead]
    rw [hirr, hlead]
    generalize f.coeff 0 = a
    generalize f.coeff 1 = b
    revert a b
    decide
