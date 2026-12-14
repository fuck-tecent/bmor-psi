import Mathlib
import Conjectures.Goldbach.AgfImagZnegFourteenIrreducibleAllplaneConjecture.Conclusion

theorem Conjectures.Goldbach.AgfImagZnegFourteenIrreducibleAllplaneConjecture : (by
  classical
  exact ∀ z : Zsqrtd (-14),
    ∃ u v : Zsqrtd (-14), Irreducible u ∧ Irreducible v ∧ u + v = z) := by
  exact Irred14.representation
