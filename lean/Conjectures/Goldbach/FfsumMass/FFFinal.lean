import Conjectures.Goldbach.FfsumMass.FFOriginFinal
import Conjectures.Goldbach.FfsumMass.PatternOriginGlobal

section FFFinal

/-!
# Adjacent degrees over the field of three elements

This proof adapts the odd characteristic strategy of Sihan Chen,
Critical polynomials and factorization patterns, Theorem 1.2 and Corollary 1.3,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
The argument here is specialized to three elements and proves the positive
lower bounds needed below. It does not require the sharp numerical constant.

The proof first compares the signed and unsigned statistics of the two
factorization patterns to independent models. The case of two empty marks
is estimated on successively refined residue and leading coefficient classes.
The remaining rows use a second moment, reciprocal estimates and a finite
grid of rational bounds. The final projection uses the exact short degree
and the complement F minus the short polynomial.
-/

namespace FFSum.Pattern.Degree.Assembly

theorem complete : Survival ∧ Mass ∧ Ternary :=
  Unmarked.three_from_box Unmarked.global_box

end FFSum.Pattern.Degree.Assembly

end FFFinal
