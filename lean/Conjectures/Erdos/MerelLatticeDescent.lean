import Mathlib
import Conjectures.Erdos.Merel2dMinkowskiMod5AndLocalTorsionBound

theorem Conjectures.Erdos.MerelLatticeDescent : (by
  classical
  exact
    ∀ (Γ M : Type) [Group Γ] [AddCommGroup M] [Module ℤ M]
      [Module.Free ℤ M] [Module.Finite ℤ M] (ρ : Γ →* (M ≃ₗ[ℤ] M)),
    (Set.range ρ).Finite →
    ∀ γ : Γ, (∀ x : M, ∃ y : M, ρ γ x - x = (3 : ℤ) • y) → ρ γ = 1) := by
  classical
  intro Γ M _ _ _ _ _ ρ hρ γ hg
  let a : ρ.range := ⟨ρ γ, γ, rfl⟩
  letI : Finite ρ.range := hρ.to_subtype
  let f : (ρ.range →* M →ₗ[ℤ] M) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ.range.subtype
  have ht : (ρ γ).toLinearMap ^ orderOf a = 1 := by
    change (f a) ^ orderOf a = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  let b := Module.finBasis ℤ M
  have hf : (ρ γ).toLinearMap = 1 := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_one]
    apply (Conjectures.Erdos.Merel2dMinkowskiMod5AndLocalTorsionBound.1 3 (by decide)).2.1
    · refine ⟨orderOf a, orderOf_pos a, ?_⟩
      rw [LinearMap.toMatrix_pow, ht, LinearMap.toMatrix_one]
    · intro i j
      obtain ⟨y,hy⟩ := hg (b j)
      rw [← LinearMap.toMatrix_one b, ← map_sub, LinearMap.toMatrix_apply]
      change (3 : ℤ) ∣ b.repr (ρ γ (b j) - b j) i
      rw [hy, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
  exact LinearEquiv.toLinearMap_injective hf
