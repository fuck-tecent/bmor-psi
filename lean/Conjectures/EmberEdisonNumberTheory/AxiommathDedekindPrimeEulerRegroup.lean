import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindPrimeEulerRegroup.EulerProductRegrouping
import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindPrimeEulerRegroup.WeightedIdealEulerProducts

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/EulerProductRegrouping.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathDedekindPrimeEulerRegroup : (by
  classical
  exact
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] (s : ℂ), 1 < s.re →
        HasProd
          (fun p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
            ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers L),
              (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹)
          (NumberField.dedekindZeta L s)) ∧
    (∀ (K : Type) [Field K] [NumberField K]
        (w : Ideal (NumberField.RingOfIntegers K) → ℂ),
        (∀ I J, w (I * J) = w I * w J) →
        w ⊤ = 1 → w ⊥ = 0 → (∀ I, ‖w I‖ ≤ 1) →
        ∀ s : ℂ, 1 < s.re →
        HasProd
          (fun p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
            (1 - w p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
          (∑' I : Ideal (NumberField.RingOfIntegers K),
            w I * (Ideal.absNorm I : ℂ) ^ (-s)))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro K L _ _ _ _ _ s hs
    exact DedekindZetaZeroFree.AbelianQuotient.primeEulerRegroup K L s hs
  · intro K _ _ w hmul htop hbot hnorm s hs
    exact DedekindZetaZeroFree.AbelianQuotient.weightedIdealEulerProduct_hasProd
      K w hmul htop hbot hnorm s hs
