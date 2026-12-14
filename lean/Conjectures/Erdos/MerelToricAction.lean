import Mathlib

theorem Conjectures.Erdos.MerelToricAction : (by
  classical
  exact
    ∀ (D V : Type) [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
      [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    ∀ φ : MulOpposite D →ₐ[ℚ] Module.End ℚ V,
    Module.finrank ℚ D ∣ Module.finrank ℚ V) := by
  classical
  intro D V _ _ _ _ _ _ φ
  letI : Module (MulOpposite D) V := Module.compHom V φ.toRingHom
  letI : IsScalarTower ℚ (MulOpposite D) V := ⟨fun q d v => by
    change φ (q • d) v = q • φ d v
    rw [map_smul]
    rfl⟩
  letI : Module.Finite (MulOpposite D) V := Module.Finite.of_restrictScalars_finite ℚ _ _
  rw [(MulOpposite.opLinearEquiv ℚ (M := D)).finrank_eq]
  exact ⟨Module.finrank (MulOpposite D) V, (Module.finrank_mul_finrank ℚ (MulOpposite D) V).symm⟩
