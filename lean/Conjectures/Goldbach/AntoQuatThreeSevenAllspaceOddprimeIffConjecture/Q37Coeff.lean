import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Base

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).

namespace Q37
open scoped Classical

noncomputable def M (P : Params) (q a : ℕ) : ℂ :=
  ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
    Q37MaxCore.e ((a:ℝ) / q * ((P.g j : ℝ) - (i:ℝ))) *
      (if IsUnit ((P.c' + (P.D:ℤ)*((i:ℤ) - P.A*(j:ℤ)) : ℤ) : ZMod (P.D * P.A * q))
       then ((P.D:ℂ)*P.A)/(P.D * P.A * q).totient else 0) *
      (if IsUnit ((P.c + (P.D:ℤ)*(i:ℤ) : ℤ) : ZMod (P.D*q))
       then (P.D:ℂ)/(P.D*q).totient else 0)

end Q37
