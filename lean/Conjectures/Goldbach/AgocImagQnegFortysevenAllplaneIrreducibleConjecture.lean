import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Conclusion

theorem Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture : (by
  classical
  exact ∀ z : QuadraticAlgebra ℤ (-12) 1,
    ∃ u v : QuadraticAlgebra ℤ (-12) 1, Irreducible u ∧ Irreducible v ∧ u + v = z) := by
  exact Disc47.representation
