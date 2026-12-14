import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Base

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,5,10).

namespace Q25
open scoped Classical

noncomputable def M (P : Params) (q a : ℕ) : ℂ :=
  ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
    Q25MaxCore.e ((a:ℝ) / q * ((P.g j : ℝ) - (i:ℝ))) *
      (if IsUnit ((P.c' + (P.D:ℤ)*((i:ℤ) - P.A*(j:ℤ)) : ℤ) : ZMod (P.D * P.A * q))
       then ((P.D:ℂ)*P.A)/(P.D * P.A * q).totient else 0) *
      (if IsUnit ((P.c + (P.D:ℤ)*(i:ℤ) : ℤ) : ZMod (P.D*q))
       then (P.D:ℂ)/(P.D*q).totient else 0)

end Q25
