import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathArtinPrimeValueOverBase.PrimeArtinValue
import Conjectures.EmberEdisonNumberTheory.AxiommathAbelianDedekindArtinFactorization.ArtinCharacterFactorization

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/GaloisCharacterFactorization.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathAbelianDedekindArtinFactorization : (by
  classical
  exact ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L],
    letI : CommGroup (L ≃ₐ[K] L) := {
      (inferInstance : Group (L ≃ₐ[K] L)) with
      mul_comm := fun σ τ => mul_comm' σ τ }
    ∃ w : DedekindZetaZeroFree.AbelianQuotient.ComplexDual (L ≃ₐ[K] L) → (Ideal (NumberField.RingOfIntegers K) →*₀ ℂ),
      (∀ (ρ : DedekindZetaZeroFree.AbelianQuotient.ComplexDual (L ≃ₐ[K] L))
        (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (W : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
        W.asIdeal.LiesOver p.asIdeal → w ρ p.asIdeal = DedekindZetaZeroFree.AbelianQuotient.primeArtinValue ρ W) ∧
      (∀ ρ I, ‖w ρ I‖ ≤ 1) ∧
      (∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta L s =
        ∏ ρ : DedekindZetaZeroFree.AbelianQuotient.ComplexDual (L ≃ₐ[K] L), ∑' I : Ideal (NumberField.RingOfIntegers K),
          w ρ I * (Ideal.absNorm I : ℂ) ^ (-s))) := by
  classical
  intro K L _ _ _ _ _ _
  exact DedekindZetaZeroFree.AbelianQuotient.abelianDedekindArtinFactorization K L
