import Conjectures.EmberEdisonNumberTheory.SupportedDiscriminantBound.SupportedDiscriminantBound

theorem Conjectures.EmberEdisonNumberTheory.SupportedDiscriminantBound :
    (∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
        (c : ℕ), 0 < c → Nat.Coprime c (Module.finrank ℚ L) →
      (∀ q : Nat.Primes, (q : ℤ) ∣ NumberField.discr L → (q : ℕ) ∣ c) →
      (NumberField.discr L).natAbs ≤ c ^ Module.finrank ℚ L) := by
  intro L _ _ _ c hc hcoprime hsupport
  exact AlgebraicNumberTheory.Discriminant.natAbs_discr_le_pow_of_coprime_support
    L c hc hcoprime hsupport
