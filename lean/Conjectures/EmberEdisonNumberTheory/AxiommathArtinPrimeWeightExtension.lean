import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathArtinPrimeWeightExtension.IdealPrimeWeights

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/Arithmetic/Ideals/PrimeFactorization.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathArtinPrimeWeightExtension : (∀ (K : Type) [Field K] [NumberField K]
      (a : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℂ),
    (∀ P, ‖a P‖ ≤ 1) →
      ∃ w : Ideal (NumberField.RingOfIntegers K) →*₀ ℂ,
        (∀ P, w P.asIdeal = a P) ∧ (∀ I, ‖w I‖ ≤ 1)) := by
  exact DedekindZetaZeroFree.AbelianQuotient.idealPrimeWeightExtension
