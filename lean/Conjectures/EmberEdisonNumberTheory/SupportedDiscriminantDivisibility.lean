import Conjectures.EmberEdisonNumberTheory.SupportedDiscriminantBound

/-
SPDX-License-Identifier: Apache-2.0
Derived from the discriminant-support calculation by Naganori Yamaguchi.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/vendor/class-field-theory/Lean4/ClassFieldTheory/AlgebraicNumberTheory/NumberField/SupportedDiscriminantBound.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SupportedDiscriminantDivisibility :
    (∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
      (c : ℕ), 0 < c → Nat.Coprime c (Module.finrank ℚ L) →
      (∀ q : Nat.Primes, (q : ℤ) ∣ NumberField.discr L → (q : ℕ) ∣ c) →
      (NumberField.discr L).natAbs ∣ c ^ Module.finrank ℚ L) := by
  intro L _ _ _ c hc hcop hs
  have hd := AlgebraicNumberTheory.Discriminant.differentIdeal_dvd_span_of_coprime_support
    L c hc hcop hs
  have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
  rw [NumberField.absNorm_differentIdeal L (NumberField.RingOfIntegers L),
    Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hn
  exact hn
