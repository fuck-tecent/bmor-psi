import Mathlib

namespace FctCube15.CD

open Polynomial

noncomputable def A : ℚ[X] := 125 + 50*X + 10*X^2

noncomputable def F : ℚ[X] := A^2 + 4*X^5

def PolyHalf (U V : ℚ[X]) : Prop :=
  ∃ L G H : ℚ[X], (L ≠ 0 ∨ G ≠ 0 ∨ H ≠ 0) ∧
    L.natDegree ≤ 3 ∧ G.natDegree ≤ 1 ∧ H.natDegree ≤ 2 ∧
    L.coeff 0 = 125 * G.coeff 0 ∧ U ∣ L + V*G ∧
    L^2 - A*L*G - X^5*G^2 = -X*U*H^2

end FctCube15.CD
