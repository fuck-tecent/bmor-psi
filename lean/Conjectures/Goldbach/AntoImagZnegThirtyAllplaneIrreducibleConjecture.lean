import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtyAllplaneIrreducibleConjecture.SieveBase

theorem Conjectures.Goldbach.AntoImagZnegThirtyAllplaneIrreducibleConjecture : (by
  classical
  exact ∀ z : Zsqrtd (-30),
    ∃ u v : Zsqrtd (-30), Irreducible u ∧ Irreducible v ∧ u + v = z) := by
  exact Irred30.representation
