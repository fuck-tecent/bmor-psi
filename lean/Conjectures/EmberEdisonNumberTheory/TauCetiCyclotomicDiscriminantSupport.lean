import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiCyclotomicDiscriminantSupport.CyclotomicRamification

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/Cyclotomic/Ramification.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiCyclotomicDiscriminantSupport : (∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
      [Algebra K M] (m : ℕ) [IsCyclotomicExtension {m} K M],
      (m : NumberField.RingOfIntegers M) ∈
        differentIdeal (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers M) ∧
      (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr M).natAbs →
        p ∣ (NumberField.discr K).natAbs ∨ p ∣ m)) := by
  intro K M _ _ _ _ _ m _
  exact ⟨IsCyclotomicExtension.natCast_mem_differentIdeal K M m,
    fun p hp hM => IsCyclotomicExtension.prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr K M m hp hM⟩
