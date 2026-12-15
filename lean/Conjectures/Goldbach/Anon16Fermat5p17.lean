import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p17.A118
import Conjectures.Goldbach.Anon16Fermat5p17.BConclusion

/- Generalized Fermat, signature (5,5,17).
The curve descent follows the exponent 11 proof by bangbangcow,
Anon16Fermat5p11, commit 55c73d3df49b794af3baad1ebe7025c5e224f61c,
and our exponent 13 proof, Anon16Fermat5p13, commit 01d27d29b.
For the rational-point method see M. Stoll, arXiv:1506.04286, Theorem 8.8.
The B modules treat the ramified case in the real subfield of conductor 17.
The A and Q modules handle ideal arithmetic, square classes and dyadic descent.
EGeometry proves a Blichfeldt bound for the ideal class representatives.
The N modules check prime coverage and norms in the pure degree 17 field.
All arithmetic certificates are checked by kernel reduction. -/

theorem Conjectures.Goldbach.Anon16Fermat5p17 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^17) := by
  exact Fermat517.from_C17 (fun x y h => F517Half.COverlap.c17 h)
