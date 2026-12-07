import Mathlib

theorem Conjectures.Goldbach.PrincipalIdealAbsnorm : (by
    classical
    exact ∀ (K : Type) [Field K] [NumberField K]
      (x : NumberField.RingOfIntegers K),
      (Ideal.span ({x} : Set (NumberField.RingOfIntegers K))).absNorm =
        (Algebra.norm ℤ x).natAbs ∧
      (IsUnit x ↔ (Algebra.norm ℤ x).natAbs = 1)) := by
  intro K _ _ x
  have hspan : (Ideal.span ({x} : Set (NumberField.RingOfIntegers K))).absNorm
      = (Algebra.norm ℤ x).natAbs := Ideal.absNorm_span_singleton x
  refine ⟨hspan, ?_⟩
  rw [← hspan, Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top]
