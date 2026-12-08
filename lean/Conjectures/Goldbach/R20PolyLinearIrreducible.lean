import Mathlib.Algebra.Polynomial.FieldDivision

theorem Conjectures.Goldbach.R20PolyLinearIrreducible : (by
    classical
    exact ∀ (K : Type) [Field K] (f : Polynomial K), f.natDegree = 1 → Irreducible f) := by
  intro K _ f hf
  have hne : f ≠ 0 := by rintro rfl; simp at hf
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_eq_natDegree hne, hf]
  rfl
