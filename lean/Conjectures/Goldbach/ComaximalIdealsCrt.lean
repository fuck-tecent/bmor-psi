import Mathlib

theorem Conjectures.Goldbach.ComaximalIdealsCrt : (by
    classical
    exact ∀ (K : Type) [Field K] [NumberField K]
      (I J : Ideal (NumberField.RingOfIntegers K)), I ⊔ J = ⊤ →
      Nonempty ((NumberField.RingOfIntegers K ⧸ (I ⊓ J)) ≃+*
        (NumberField.RingOfIntegers K ⧸ I) × (NumberField.RingOfIntegers K ⧸ J))) := by
  intro K _ _ I J h
  exact ⟨Ideal.quotientInfEquivQuotientProd I J (Ideal.isCoprime_iff_sup_eq.mpr h)⟩
