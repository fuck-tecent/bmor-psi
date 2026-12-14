import Mathlib
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L2Fourier
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L2PretDist

/-!
# PROB-L2 Main Assembly (`L2Main`)

Combines the Fourier reduction (`L2Fourier.l2_of_l1_and_pretDist`) with the GRH pretentious
distance lower bound (`L2PretDist.pretDistConstRoot_of_grh`) to prove
`L-goldbach-ogp07-residues-distinct` (`L2Target`) unconditionally from `L2GrhHyp` and `L2L1Hyp`.
-/

namespace Conjectures.Goldbach.Ogp07.L2

/-- Complete conditional proof of `L-goldbach-ogp07-residues-distinct` from Dirichlet GRH
and `L-goldbach-ogp07-cancellation-different`. -/
theorem l2_of_grh_and_l1 (hGRH : L2GrhHyp) (hL1 : L2L1Hyp) : L2Target :=
  l2_of_l1_and_pretDist hL1 (pretDistConstRoot_of_grh hGRH)

end Conjectures.Goldbach.Ogp07.L2
