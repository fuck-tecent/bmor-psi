import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Finish

/- Adapted from littlett0704, AgfImagZnegTwentyoneIrreducibleAllplaneConjecture,
03cd43662, and andrewli06, ed5f9ad1f, under Apache-2.0.
For discriminant -132 the norm is x² + 33y². The ideals of norms
1, 2, 3 and 6 again give four distinct classes. The product of the
conjugates of 1 + √(-33) is 34, and lattice padding is now 34. -/

theorem Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture : (by
  classical
  exact ∀ z : Zsqrtd (-33),
    ∃ u v : Zsqrtd (-33), Irreducible u ∧ Irreducible v ∧ u + v = z) := by
  exact Irred33.representation
