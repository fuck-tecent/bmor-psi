import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Completion

theorem Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture : (by
  classical
  exact ∀ z : Zsqrtd (-41),
    ∃ u v : Zsqrtd (-41), Irreducible u ∧ Irreducible v ∧ u + v = z) := by
  exact Disc164.representation
