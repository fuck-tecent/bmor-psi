import Mathlib.Algebra.Polynomial.FieldDivision

theorem Conjectures.Goldbach.R20PolyConstantNotIrreducible : (by
    classical
    exact ∀ (K : Type) [Field K] (f : Polynomial K), f.natDegree = 0 → ¬ Irreducible f) := by
  intro K _ f hf hirr
  have hne : f ≠ 0 := hirr.ne_zero
  have hunit : IsUnit f := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hf]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hf, h0, map_zero])))
  exact hirr.not_isUnit hunit
