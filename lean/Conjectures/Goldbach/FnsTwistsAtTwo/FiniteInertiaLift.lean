import Conjectures.Goldbach.FnsTwistsAtTwo.FiniteInertia

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open scoped NumberField

variable {F M K Γ₀ : Type*} [Field F] [Field M] [Field K] [Algebra F M] [Algebra M K]
  [Algebra F K] [IsScalarTower F M K] [NumberField K] [NumberField M]
  [LinearOrderedCommGroupWithZero Γ₀] [Normal F M]

private def restrictNormalKerEquiv :
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) M).ker ≃* (K ≃ₐ[M] K) where
  toFun g :=
    { g.val.toRingEquiv with
      commutes' := fun x => by
        have h := AlgEquiv.restrictNormal_commutes g.val M x
        change algebraMap M K ((AlgEquiv.restrictNormalHom M g.val) x) = _ at h
        rw [MonoidHom.mem_ker.mp g.property, AlgEquiv.one_apply] at h
        exact h.symm }
  invFun g := ⟨g.restrictScalars F, MonoidHom.mem_ker.mpr (by
    ext x
    apply (algebraMap M K).injective
    exact (AlgEquiv.restrictNormal_commutes (g.restrictScalars F) M x).trans (g.commutes x))⟩
  left_inv g := Subtype.ext (AlgEquiv.ext fun _ => rfl)
  right_inv g := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

/-- Inertia at the selected place surjects onto inertia of a finite normal subextension. -/
theorem valuationPrime_inertia_restrict (v : Valuation K Γ₀) [FiniteDimensional F K]
    [IsGalois F K] :
    ((valuationPrime v).inertia (K ≃ₐ[F] K)).map (AlgEquiv.restrictNormalHom M) =
      (valuationPrime (v.comap (algebraMap M K))).inertia (M ≃ₐ[F] M) := by
  let w := v.comap (algebraMap M K)
  let p := valuationPrime w
  let q := valuationPrime v
  let f := AlgEquiv.restrictNormalHom (F := F) (K₁ := K) M
  let H := f.ker
  have : q.LiesOver p := valuationPrime_liesOver v
  have : IsGalois M K := IsGalois.tower_top_of_isGalois F M K
  have : IsGaloisGroup H M K :=
    IsGaloisGroup.of_mulEquiv_algEquiv (restrictNormalKerEquiv (F := F)) (by intro g x; rfl)
  have hG : IsGaloisGroup H (𝓞 M) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 M) (𝓞 K) M K
  have : Algebra.IsInvariant (𝓞 M) (𝓞 K) H := hG.isInvariant
  have he (g : K ≃ₐ[F] K) (x : 𝓞 M) :
      algebraMap (𝓞 M) (𝓞 K) (f g • x) = g • algebraMap (𝓞 M) (𝓞 K) x := by
    apply NumberField.RingOfIntegers.coe_injective
    have hmap (z : 𝓞 M) : algebraMap (𝓞 K) K (algebraMap (𝓞 M) (𝓞 K) z) =
        algebraMap M K (algebraMap (𝓞 M) M z) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 K) K, IsScalarTower.algebraMap_apply (𝓞 M) M K]
    calc
      _ = algebraMap M K (algebraMap (𝓞 M) M (f g • x)) := hmap _
      _ = algebraMap M K ((f g) (algebraMap (𝓞 M) M x)) := by rw [algebraMap.smul']; rfl
      _ = g (algebraMap M K (algebraMap (𝓞 M) M x)) := AlgEquiv.restrictNormal_commutes g M _
      _ = _ := by rw [algebraMap.smul', hmap]; rfl
  exact Ideal.map_inertia_of_surjective f H p q (AlgEquiv.restrictNormalHom_surjective K) le_rfl he

/-- Lift a given inertia automorphism from a finite normal subextension. -/
theorem exists_valuationPrime_inertia_lift (v : Valuation K Γ₀) [FiniteDimensional F K]
    [IsGalois F K]
    (g : M ≃ₐ[F] M)
    (hg : g ∈ (valuationPrime (v.comap (algebraMap M K))).inertia (M ≃ₐ[F] M)) :
    ∃ h : K ≃ₐ[F] K, h ∈ (valuationPrime v).inertia (K ≃ₐ[F] K) ∧
      AlgEquiv.restrictNormalHom M h = g := by
  rw [← valuationPrime_inertia_restrict v] at hg
  exact hg

end Conjectures.Goldbach.FnsTwistsAtTwoAux
