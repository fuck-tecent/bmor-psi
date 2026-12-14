import Mathlib

theorem Conjectures.Goldbach.AntOkPidIffIrreduciblePrime : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K],
    IsPrincipalIdealRing (NumberField.RingOfIntegers K) ↔
      (∀ x : NumberField.RingOfIntegers K, Irreducible x → Prime x)) := by
  intro K _ _
  constructor
  · intro h x hx
    exact hx.prime
  · intro h
    haveI : UniqueFactorizationMonoid (NumberField.RingOfIntegers K) :=
      { irreducible_iff_prime := fun {a} => ⟨h a, Prime.irreducible⟩ }
    exact IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid _
