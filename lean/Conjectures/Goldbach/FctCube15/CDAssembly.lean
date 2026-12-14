import Conjectures.Goldbach.FctCube15.CDHalving
import Conjectures.Goldbach.FctCube15.CDNormalize
import Conjectures.Goldbach.FctCube15.CDIterate

namespace FctCube15

open Polynomial

/- A common genus two descent for the two reducible quartics.
The fifth power in the Eisenstein ring gives a trace equation.
We halve quadratic polynomials representing pairs of points by
linear interpolation, then lift one bit at a time at two. -/

theorem excludeCDSquare (hi : Irreducible CD.F)
    (hs : ∀ U V : ℚ[X], CD.Good U V → U ∣ V^2 + CD.A*V - X^5 →
      ∃ B : ℚ[X], CD.F ∣ B^2-U)
    {s t z : ℤ} (hcand : CDCandidate s t z) : False := by
  apply excludeCDLocal _ hcand
  apply CD.local_of_halves
  intro U V hg he h0 hn
  exact CD.normalize hg (CD.polyHalf U V hg.1 hg.2.1 he h0 hn hi (hs U V hg he))

end FctCube15
