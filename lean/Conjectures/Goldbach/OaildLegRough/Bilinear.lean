import Conjectures.Goldbach.OaildLegRough.Level
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorput
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearRemainder

/- SPDX-License-Identifier: Apache-2.0
Sieve estimates adapted from zhilizeng6648, Goldbach-Proofs ed3d2a671,
IwaniecLaborde1981P2ShortIntervals9over20/LinearSieveBridge.lean.
The square gap permits the lower parameter 5/2 and upper parameter 2. -/

open IwaniecLaborde
namespace Conjectures.Goldbach.OaildLegRough_aux

/-- Instantiate the bilinear estimate with the verified Poisson and fourth derivative bounds. -/
theorem strip_bilinear : StripBilinear := by
  intro ε J hε₀ hε₁
  obtain ⟨δ, hδ, C, hC, bound⟩ :=
    bilinear_remA_of_expansion lemma3_trivial_bound lemma3_poisson_b vdc_fourth_deriv_sqrt
      ε hε₀ hε₁ J
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro r x y A B c cost hx hy hy' _ _ hA hB hcost hexp
  exact bound x y A B c cost hx hy hy' hA hB hcost hexp

end Conjectures.Goldbach.OaildLegRough_aux
