import Mathlib

theorem Conjectures.Goldbach.OaiStepFieldRange : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K], ∃ E : IntermediateField ℚ ℂ, Nonempty (K ≃+* E)) := by
  intro K _ _
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  exact ⟨σ.toRatAlgHom.fieldRange, ⟨σ.toRatAlgHom.equivFieldRange.toRingEquiv⟩⟩
