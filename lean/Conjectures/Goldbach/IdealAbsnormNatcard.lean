import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

theorem Conjectures.Goldbach.IdealAbsnormNatcard : (by
    classical
    exact ∀ (K : Type) [Field K] [NumberField K]
      (I : Ideal (NumberField.RingOfIntegers K)), I ≠ ⊥ →
      Nat.card (NumberField.RingOfIntegers K ⧸ I) = I.absNorm) := by
  intro K _ _ I hI
  rw [Ideal.absNorm_of_ne_bot hI, Submodule.cardQuot_apply]
