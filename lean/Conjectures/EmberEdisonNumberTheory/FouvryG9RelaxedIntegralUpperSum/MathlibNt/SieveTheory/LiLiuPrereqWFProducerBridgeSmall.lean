import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridgeSieve

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridgeSmall (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset
open scoped Classical

noncomputable def smallDensityBoundingSieve (P : Finset ℕ) (D ε : ℝ)
    (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
    (hg : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1) : BoundingSieve :=
  densityBoundingSieve (geometricSmallPrimes P D ε) (smallPrimes_prime P D ε) g hgm hg

variable (P : Finset ℕ) (D ε : ℝ) (g : ArithmeticFunction ℝ)
  (hgm : g.IsMultiplicative)
  (hg : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1)

theorem smallDensityBoundingSieve_localProduct {K : ℝ} (hK : 0 ≤ K)
    (hdim : DimensionOneProductBound P g K) :
    let S := smallDensityBoundingSieve P D ε g hgm hg
    ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      (∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - S.nu p)⁻¹) ≤
          Real.log z / Real.log w * (1 + K / Real.log w) := by
  exact densityBoundingSieve_localProduct (geometricSmallPrimes P D ε)
    (smallPrimes_prime P D ε) g hgm hg hK
    (dimensionOneProductBound_truncate hdim hK (D ^ (ε ^ 2)))

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
