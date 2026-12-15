import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p13.A118
import Conjectures.Goldbach.Anon16Fermat5p13.BConclusion

/- Signature (5,5,13), following the descent and ideal machinery of
bangbangcow, Anon16Fermat5p11, commit 55c73d3df49b794af3baad1ebe7025c5e224f61c.
For the rational-point strategy see M. Stoll, arXiv:1506.04286, Theorem 8.8.
A modules adapt the curve, ideal arithmetic and dyadic descent.
N modules certify the class group calculation for the pure field of degree 13.
Q modules handle global square classes. The F modules distinguish the four
exceptional local profiles by retaining five coefficients at infinity.
B modules handle the quintic reduction and the ramified case by descent
in the real subfield of conductor 13. -/

theorem Conjectures.Goldbach.Anon16Fermat5p13 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^13) := by
  exact Fermat513.from_C13 (fun x y h => F513Half.COverlap.c13 h)
