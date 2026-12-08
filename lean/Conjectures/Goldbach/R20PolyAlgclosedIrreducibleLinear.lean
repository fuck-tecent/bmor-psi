import Mathlib

theorem Conjectures.Goldbach.R20PolyAlgclosedIrreducibleLinear : (by
    classical
    exact ∀ (K : Type) [Field K] [IsAlgClosed K] (f : Polynomial K),
      Irreducible f → f.natDegree = 1) := by
  intro K _ _ f hf
  exact Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible K hf)
