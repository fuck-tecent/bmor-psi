import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathLocalArtinEulerPolynomial.LocalEulerPolynomial
import Conjectures.EmberEdisonNumberTheory.AxiommathArtinPrimeValueOverBase.PrimeArtinValue

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/LocalEulerPolynomial.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathArtinPrimeValueOverBase : (by
  classical
  exact ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L],
    letI : CommGroup (L ≃ₐ[K] L) := {
      (inferInstance : Group (L ≃ₐ[K] L)) with
      mul_comm := fun σ τ => mul_comm' σ τ }
    ∀ (ρ : DedekindZetaZeroFree.AbelianQuotient.ComplexDual (L ≃ₐ[K] L)),
    (∀ (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
      (W W' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
      W.asIdeal.LiesOver p.asIdeal → W'.asIdeal.LiesOver p.asIdeal →
        DedekindZetaZeroFree.AbelianQuotient.primeArtinValue ρ W = DedekindZetaZeroFree.AbelianQuotient.primeArtinValue ρ W') ∧
    (∀ W : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L),
      ‖DedekindZetaZeroFree.AbelianQuotient.primeArtinValue ρ W‖ ≤ 1)) := by
  classical
  intro K L _ _ _ _ _ _ ρ
  exact ⟨fun p W W' hW hW' => DedekindZetaZeroFree.AbelianQuotient.primeArtinValue_eq_of_liesOver K L ρ p W W' hW hW',
    DedekindZetaZeroFree.AbelianQuotient.primeArtinValue_norm_le_one K L ρ⟩
