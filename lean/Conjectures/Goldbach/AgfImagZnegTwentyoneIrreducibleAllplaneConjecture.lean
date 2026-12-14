import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Conclusion

/- The sieve and ray class estimates follow andrewli06,
Conjectures.Goldbach.AgfImagZnegFourteenIrreducibleAllplaneConjecture,
commit ed5f9ad1f in this repository, under Apache-2.0.
For discriminant -84, the two ramified ideals above 2 and 3 and
their product supply three distinct nontrivial classes. The norm
and the two ramified residues require new lattice and local choices. -/
theorem Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture : (by
  classical
  exact ∀ z : Zsqrtd (-21),
    ∃ u v : Zsqrtd (-21), Irreducible u ∧ Irreducible v ∧ u + v = z) := by
  exact Irred21.representation
