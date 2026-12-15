import Conjectures.Goldbach.FnsTwistsAtTwo.AbsoluteInertia
import Conjectures.Goldbach.FnsTwistsAtTwo.QuadraticInertia

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open Polynomial
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- A quadratic element with odd square defect gives a sign-changing absolute
inertia element over the field in which the defect is measured. -/
theorem exists_absolute_quadratic_inertia (v : Valuation L Γ₀) (h2 : v 2 < 1)
    (F : IntermediateField ℚ L) [NumberField F] {ρ : Γ₀} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hvalues : ∀ a : F, a ≠ 0 → ∃ j : ℤ, v (algebraMap F L a) = ρ ^ j)
    {w : L} {D a₀ : F} (hw : w ^ 2 = algebraMap F L D)
    {n : ℤ} (hn : Odd n) (hs : v (w - algebraMap F L a₀) ^ 2 = ρ ^ n)
    (hsmall : v (2 * algebraMap F L a₀) < v (w - algebraMap F L a₀)) :
    ∃ g : L ≃ₐ[F] L, g w = -w ∧ ∀ z, v z ≤ 1 → v (g z - z) < 1 := by
  let f : F[X] := X ^ 2 - C D
  let N := IntermediateField.adjoin F ({w} : Set L)
  have hf_ne : f ≠ 0 := (monic_X_pow_sub_C _ two_ne_zero).ne_zero
  have hroot (z : L) : z ∈ f.rootSet L ↔ z ^ 2 = algebraMap F L D := by
    rw [mem_rootSet_of_ne hf_ne]
    simp [f, sub_eq_zero]
  have hwN : w ∈ N := IntermediateField.subset_adjoin F {w} (Set.mem_singleton w)
  have hN : IntermediateField.adjoin F (f.rootSet L) = N := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin.mono _ _ _ ?_)
    · intro z hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (((hroot z).mp hz).trans hw.symm) with rfl | rfl
      · exact hwN
      · exact N.neg_mem hwN
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact (hroot w).mpr hw
  have : f.IsSplittingField F N := by
    rw [← hN]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfin : FiniteDimensional F N := Polynomial.IsSplittingField.finiteDimensional N f
  have hGal : IsGalois F N := isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField f⟩
  let M : FiniteGaloisIntermediateField F L :=
    { toIntermediateField := N, finiteDimensional := hfin, isGalois := hGal }
  have : NumberField N := NumberField.of_module_finite F N
  let wM : N := IntermediateField.AdjoinSimple.gen F w
  let vM := v.comap (algebraMap N L)
  have hgen : IntermediateField.adjoin F ({wM} : Set N) = ⊤ := by
    apply N.lift_injective
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
    rfl
  have hwM : wM ^ 2 = algebraMap F N D := by
    apply (algebraMap N L).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact hw
  have h₂M : vM (2 : N) < 1 := by simpa only [vM, Valuation.comap_apply, map_ofNat] using h2
  have hvaluesM (a : F) (ha : a ≠ 0) : ∃ j : ℤ, vM (algebraMap F N a) = ρ ^ j := by
    change ∃ j : ℤ, v (algebraMap N L (algebraMap F N a)) = _
    rw [← IsScalarTower.algebraMap_apply]
    exact hvalues a ha
  have hsM : vM (wM - algebraMap F N a₀) ^ 2 = ρ ^ n := by
    change v (algebraMap N L (wM - algebraMap F N a₀)) ^ 2 = _
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    exact hs
  have hsmallM : vM (2 * algebraMap F N a₀) < vM (wM - algebraMap F N a₀) := by
    change v (algebraMap N L (2 * algebraMap F N a₀)) < v (algebraMap N L (wM - algebraMap F N a₀))
    rw [map_mul, map_ofNat, map_sub, ← IsScalarTower.algebraMap_apply]
    exact hsmall
  obtain ⟨g₀, hg₀, hgw, -⟩ := exists_quadratic_inertia_of_odd_defect
    vM h₂M hρ₀ hρ₁ hvaluesM hwM hgen hn hsM hsmallM
  obtain ⟨g, hgg₀, hres⟩ := exists_absolute_inertia_lift v h2 M g₀ hg₀
  have hg := AlgEquiv.restrictNormal_commutes g N wM
  change algebraMap N L ((AlgEquiv.restrictNormalHom (F := F) N g) wM) = g w at hg
  change AlgEquiv.restrictNormalHom (F := F) N g = g₀ at hgg₀
  rw [hgg₀, hgw, map_neg] at hg
  exact ⟨g, hg.symm, hres⟩

end Conjectures.Goldbach.FnsTwistsAtTwoAux
