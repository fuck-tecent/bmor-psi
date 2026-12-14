import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Complete104

/- For discriminant -104 the prime above 2 can occur once in the first summand.
The single-class argument handles even real part and class numbers at least eight.
For class number six we sieve the two summands at different thresholds, then
bound minimal neutral subproducts with the appropriate subgroup of the class group.
Adapted from andrewli06's discriminant -164 proof, including the integral model
based on work by ji-jia (Apache-2.0, Goldbach commit 1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac). -/

theorem Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture : (by
  classical
  exact ∀ z : Zsqrtd (-26),
    ∃ u v : Zsqrtd (-26), Irreducible u ∧ Irreducible v ∧ u + v = z) := by
  exact Disc104.Fine.complete
