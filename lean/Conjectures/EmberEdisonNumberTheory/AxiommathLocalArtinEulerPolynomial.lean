import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathInertiaCharacterEulerPolynomial.ComplexDual
import Conjectures.EmberEdisonNumberTheory.AxiommathLocalArtinEulerPolynomial.LocalEulerPolynomial

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/LocalEulerPolynomial.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathLocalArtinEulerPolynomial : (by
  classical
  exact ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (W : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
    W.asIdeal.LiesOver p.asIdeal → ∀ x : ℂ,
    letI : CommGroup (L ≃ₐ[K] L) := {
      (inferInstance : Group (L ≃ₐ[K] L)) with
      mul_comm := fun σ τ => mul_comm' σ τ }
    (∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers L),
      (1 - x ^ Q.inertiaDeg (NumberField.RingOfIntegers K))) =
      ∏ ρ : (L ≃ₐ[K] L) →* ℂˣ,
        (1 - (if Ideal.inertia (L ≃ₐ[K] L) W.asIdeal ≤ ρ.ker then
          (ρ (arithFrobAt (NumberField.RingOfIntegers K) (L ≃ₐ[K] L) W.asIdeal) : ℂ) else 0) * x)) := by
  classical
  intro K L _ _ _ _ _ _ p W hw x
  exact DedekindZetaZeroFree.AbelianQuotient.localEulerPolynomial K L p W hw x
