import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/ResidueDegree.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiPrimeIdealResidueDegree : (by
  exact ∀ (K : Type) [Field K] [NumberField K]
      (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
    let p := Ideal.absNorm (Ideal.under ℤ P.asIdeal)
    let f := Ideal.inertiaDeg P.asIdeal ℤ
    p.Prime ∧ Ideal.absNorm P.asIdeal = p ^ f ∧ ((Ideal.absNorm P.asIdeal).Prime ↔ f = 1)) := by
  intro K _ _ P p f
  letI : NeZero P.asIdeal := ⟨P.ne_bot⟩
  have hp : p.Prime := Nat.absNorm_under_prime P.asIdeal
  have hnorm : Ideal.absNorm P.asIdeal = p ^ f :=
    (Ideal.absNorm_pow_inertiaDeg (Ideal.under ℤ P.asIdeal) P.asIdeal).symm
  have hpos : 0 < f := Ideal.inertiaDeg_pos P.asIdeal ℤ
  refine ⟨hp, hnorm, ?_⟩
  rw [hnorm, Nat.prime_iff, prime_pow_iff, ← Nat.prime_iff]
  simpa [hp]
