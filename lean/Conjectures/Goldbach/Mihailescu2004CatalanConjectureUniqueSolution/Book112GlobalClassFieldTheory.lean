import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book106GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book107GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book109GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicUnramifiedRestriction
section
open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

noncomputable local instance
    cyclotomicUnramifiedRestriction_abstractFixedFieldNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) := by
  let : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  exact
    NumberField.of_module_finite ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)

@[simp]
theorem
    abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup_of
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (q : L.extensionQuotient) :
    abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H L
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul
        ((L.extensionQuotientMulEquiv.trans
          (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ)
            H.field L.field L.below L.normal)) q) := by
  let : IsMulCommutative L.extensionQuotient :=
    L.commutative
  apply Additive.toMul.injective
  change
    (L.extensionQuotientMulEquiv.trans
      (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field L.field L.below L.normal))
      ((Group.Abelianization.equivOfComm :
          L.extensionQuotient ≃*
            Group.Abelianization L.extensionQuotient).symm
        (Group.Abelianization.of q)) =
      (L.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal)) q
  exact congrArg
    (L.extensionQuotientMulEquiv.trans
      (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field L.field L.below L.normal))
    ((Group.Abelianization.equivOfComm :
      L.extensionQuotient ≃*
        Group.Abelianization L.extensionQuotient).symm_apply_apply q)

noncomputable def abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    let E :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI
    Gal(U / F) →* Gal(E / F) := by
  dsimp only
  let qFinite :
      L.toFiniteGaloisExtension.extensionQuotient ≃*
        Gal(
          LocalClassFieldTheory.abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below /
          LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field) :=
    L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
      (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field L.field L.below L.normal)
  let finiteRestriction :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
  let degreeEquiv :=
    rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
  let galEquiv := abstractFixedFieldCyclotomicGalEquivZHat H
  exact
    @MonoidHom.comp _ _ _ _ _ _ qFinite.toMonoidHom
      (@MonoidHom.comp _ _ _ _ _ _ finiteRestriction
        (@MonoidHom.comp _ _ _ _ _ _
          degreeEquiv.symm.toMonoidHom galEquiv.toMonoidHom))

theorem abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (σ : Gal(
      LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom H L hUnramified σ =
      (L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
          ((rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
            (H.toFiniteResidueAbstractField
              rationalCyclotomicDegreeData)).symm
            (abstractFixedFieldCyclotomicGalEquivZHat H σ))) := by
  rfl

private theorem
    abstractFixedFieldCyclotomicIdeleClassArtin_fixed_coordinate
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field) :
    (rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
        (H.toFiniteResidueAbstractField
          rationalCyclotomicDegreeData)).symm
        (abstractFixedFieldCyclotomicGalEquivZHat H
          (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
            (Additive.toMul
              ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
                (hfinite := H.finite)).symm
                a)))) =
      (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
        rationalCyclotomicIdeleClassValuationData H a).toMul := by
  apply
    (rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField
        rationalCyclotomicDegreeData)).injective
  refine ((rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
    (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)).apply_symm_apply
      (abstractFixedFieldCyclotomicGalEquivZHat H
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
          (Additive.toMul
            ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
              (hfinite := H.finite)).symm a))))).trans ?_
  exact (congrArg (abstractFixedFieldCyclotomicGalEquivZHat H)
    (abstractFixedFieldCyclotomicIdeleClassArtin_eq_maximalUnramifiedNormResidue
      H a)).trans
        (abstractFixedFieldCyclotomicGalEquivZHat_quotientClass H
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul)

theorem
    abstractFixedFieldCyclotomicFiniteRestriction_ideleClassArtin_fixed
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field) :
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
          (Additive.toMul
            ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
              (hfinite := H.finite)).symm
              a))) =
      (L.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField
            rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul) := by
  let qFinite :=
    L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
      (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field L.field L.below L.normal)
  let finiteRestriction :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
  let degreeEquiv :=
    rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
  let galEquiv := abstractFixedFieldCyclotomicGalEquivZHat H
  let c :=
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
      (Additive.toMul
        ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
          (hfinite := H.finite)).symm a))
  calc
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified c =
      qFinite (finiteRestriction (degreeEquiv.symm (galEquiv c))) := rfl
    _ = qFinite
        (finiteRestriction
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul) :=
      congrArg (fun q ↦ qFinite (finiteRestriction q))
        (abstractFixedFieldCyclotomicIdeleClassArtin_fixed_coordinate H a)

theorem
    abstractFixedFieldGlobalNormResidueMonoidHom_fixed_eq_finiteUnramifiedRestriction
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field) :
    abstractFixedFieldGlobalNormResidueMonoidHom H L
        (Additive.toMul
          ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
            (hfinite := H.finite)).symm
            a)) =
      (L.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField
            rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul) := by
  let : Finite
      (H.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H.field L.field L.below) :=
    L.finite
  let : IsMulCommutative L.extensionQuotient :=
    L.commutative
  let q : L.extensionQuotient :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
      (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
        rationalCyclotomicIdeleClassValuationData H a).toMul
  rw [abstractFixedFieldGlobalNormResidueMonoidHom_fixed_apply]
  change
    Additive.toMul
      (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          H L.toFiniteGaloisExtension
          (finiteNormClass rationalIdeleClassRepresentation
            H.field L.field L.below a))) =
      _
  calc
    _ =
        Additive.toMul
          (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H L
            (Additive.ofMul (Group.Abelianization.of q))) :=
      congrArg
        (fun z =>
          Additive.toMul
            (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup
              H L z))
        (ClassFormation.ValuationData.normResidueSymbol_finiteNormClass_eq_maximalUnramifiedRestriction
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          H L.toFiniteGaloisExtension hUnramified a)
    _ = _ := by
      rw [abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup_of]
      exact toMul_ofMul _

theorem
    abstractFixedFieldGlobalNormResidueMonoidHom_eq_cyclotomicFiniteRestriction
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (c :
      IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    abstractFixedFieldGlobalNormResidueMonoidHom H L c =
      abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H c) := by
  let e :=
    rationalAbstractFixedFieldIdeleClassEquivFixed H.field
      (hfinite := H.finite)
  let a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field :=
    e (Additive.ofMul c)
  have hc :
      Additive.toMul (e.symm a) = c := by
    apply Additive.ofMul.injective
    change e.symm (e (Additive.ofMul c)) = Additive.ofMul c
    exact e.symm_apply_apply _
  calc
    abstractFixedFieldGlobalNormResidueMonoidHom H L c =
        abstractFixedFieldGlobalNormResidueMonoidHom H L
          (Additive.toMul (e.symm a)) := by rw [hc]
    _ =
        (L.extensionQuotientMulEquiv.trans
          (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ)
            H.field L.field L.below L.normal))
          (DegreeData.finiteUnramifiedRestriction
            rationalCyclotomicDegreeData
            (H.toFiniteResidueAbstractField
              rationalCyclotomicDegreeData)
            L.toFiniteGaloisExtension hUnramified
            (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
              rationalCyclotomicIdeleClassValuationData H a).toMul) :=
      abstractFixedFieldGlobalNormResidueMonoidHom_fixed_eq_finiteUnramifiedRestriction
        H L hUnramified a
    _ =
        abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
          H L hUnramified
          (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
            (Additive.toMul (e.symm a))) :=
      (abstractFixedFieldCyclotomicFiniteRestriction_ideleClassArtin_fixed
        H L hUnramified a).symm
    _ =
        abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
          H L hUnramified
          (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H c) :=
      congrArg
        (fun z =>
          abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
            H L hUnramified
            (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H z))
        hc

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicUnramifiedGeometricRestriction
section
open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open GlobalClassFields
open KummerTheory
open LocalClassFieldTheory

noncomputable local instance
    cyclotomicUnramifiedGeometricRationalSeparableClosureAlgebra :
    Algebra ℚ (SeparableClosure ℚ) :=
  DivisionRing.toRatAlgebra

local instance cyclotomicUnramifiedGeometricBaseQuotientFinite
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (le_baseField H.field)) :=
  H.finite

local instance cyclotomicUnramifiedGeometricRelativeQuotientFinite
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    Finite
      (H.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          H.field L.field L.below) :=
  L.finite

noncomputable local instance
    cyclotomicUnramifiedGeometricBaseFiniteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) H.field H.finite

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeFiniteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldFiniteDimensional L

local instance
    cyclotomicUnramifiedGeometricRelativeScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeAbsoluteFiniteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    FiniteDimensional ℚ
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below)

noncomputable local instance
    cyclotomicUnramifiedGeometricBaseNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  NumberField.of_module_finite ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) H.field)

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    NumberField
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below)

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeIsAbelianGalois
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    IsAbelianGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois L

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeNormal
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    Normal
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  (cyclotomicUnramifiedGeometricRelativeIsAbelianGalois
    H L).toIsGalois.to_normal

noncomputable local instance
    cyclotomicUnramifiedGeometricMaximalIsAbelianGalois
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    IsAbelianGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)) :=
  abstractFixedFieldCyclotomic_isAbelianGalois H

theorem abstractFixedFieldCyclotomicFiniteUnramifiedField_le
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below ≤
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field) := by
  apply abstractFixedField_le
  exact
    (L.toFiniteGaloisExtension.isUnramified_iff_inertia_le
      rationalCyclotomicDegreeData).1 hUnramified

noncomputable def
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    E →ₐ[F] U := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let j : E →ₐ[ℚ] U :=
    IntermediateField.inclusion
      (abstractFixedFieldCyclotomicFiniteUnramifiedField_le
        H L hUnramified)
  exact
    { j.toRingHom with
      commutes' := fun _ => by
        apply Subtype.ext
        rfl }

noncomputable abbrev
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    Algebra E U :=
  (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
    H L hUnramified).toRingHom.toAlgebra

noncomputable abbrev
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionSMul
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    SMul E U :=
  Algebra.toSMul
    (self :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified)

theorem
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : SMul E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionSMul
        H L hUnramified
    IsScalarTower F E U := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let _ : Algebra E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
      H L hUnramified
  let _ : SMul E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionSMul
      H L hUnramified
  exact IsScalarTower.of_algHom
    (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
      H L hUnramified)

private instance cyclotomicUnramifiedGeometricMaxExtensionNormal
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        (rationalCyclotomicFieldInertia_le H.field)).Normal :=
  (extensionSubgroup_rationalCyclotomicFieldInertia H.field).symm ▸
    DegreeData.fieldInertiaWithin_normal
      rationalCyclotomicDegreeData H.field

private noncomputable abbrev
    cyclotomicUnramifiedGeometricMaxQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            (rationalCyclotomicFieldInertia_le H.field) ≃*
      Gal(
        abstractRelativeFixedField
            ℚ (SeparableClosure ℚ)
            (rationalCyclotomicFieldInertia_le H.field) /
          abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
    ℚ (SeparableClosure ℚ) H.field
    (rationalCyclotomicDegreeData.fieldInertia H.field)
    (rationalCyclotomicFieldInertia_le H.field)
    (cyclotomicUnramifiedGeometricMaxExtensionNormal H)

private noncomputable abbrev
    cyclotomicUnramifiedGeometricInertiaQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            (rationalCyclotomicFieldInertia_le H.field) ≃*
      H.field.toSubgroup ⧸
        rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
  by
    letI maxExtensionNormal :
        (CyclicCohomology.extensionSubgroup H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          (rationalCyclotomicFieldInertia_le H.field)).Normal :=
      cyclotomicUnramifiedGeometricMaxExtensionNormal H
    exact @QuotientGroup.quotientMulEquivOfEq
      _ _ _ _ maxExtensionNormal
      (DegreeData.fieldInertiaWithin_normal
        rationalCyclotomicDegreeData H.field)
      (extensionSubgroup_rationalCyclotomicFieldInertia H.field)

private noncomputable abbrev
    cyclotomicUnramifiedGeometricFiniteQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    L.toFiniteGaloisExtension.extensionQuotient ≃*
      Gal(
        abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below /
          abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
    (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ)
      H.field L.field L.below L.normal)

private theorem cyclotomicUnramifiedGeometricRestriction_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified rationalCyclotomicDegreeData)
    (σ : Gal(
      abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified σ =
      (L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
          ((cyclotomicUnramifiedGeometricInertiaQuotientEquiv H)
            ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H).symm σ))) := by
  let qMax := cyclotomicUnramifiedGeometricMaxQuotientEquiv H
  let qInertia := cyclotomicUnramifiedGeometricInertiaQuotientEquiv H
  let degreeEquiv :=
    rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
  let finiteRestriction :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
  have hCoordinate :=
    abstractFixedFieldCyclotomicGalEquivZHat_quotientClass H
      (qInertia (qMax.symm σ))
  have hCoordinate' :
      abstractFixedFieldCyclotomicGalEquivZHat H σ =
        degreeEquiv (qInertia (qMax.symm σ)) := by
    change
      abstractFixedFieldCyclotomicGalEquivZHat H
          (qMax (qInertia.symm (qInertia (qMax.symm σ)))) =
        degreeEquiv (qInertia (qMax.symm σ)) at hCoordinate
    rw [qInertia.symm_apply_apply] at hCoordinate
    exact (congrArg (abstractFixedFieldCyclotomicGalEquivZHat H)
      (qMax.apply_symm_apply σ)).symm.trans hCoordinate
  have hArg :
      degreeEquiv.symm
          (abstractFixedFieldCyclotomicGalEquivZHat H σ) =
        qInertia (qMax.symm σ) :=
    (congrArg degreeEquiv.symm hCoordinate').trans
      (degreeEquiv.symm_apply_apply _)
  calc
    _ = (L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (finiteRestriction
          (degreeEquiv.symm
            (abstractFixedFieldCyclotomicGalEquivZHat H σ))) :=
      abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_apply
        H L hUnramified σ
    _ = _ :=
      congrArg
        (fun q =>
          (L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
            (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
              ℚ (SeparableClosure ℚ)
              H.field L.field L.below L.normal))
            (finiteRestriction q)) hArg

private theorem cyclotomicUnramifiedGeometricRestriction_mk
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified rationalCyclotomicDegreeData)
    (τ : H.field.toSubgroup) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    (cyclotomicUnramifiedGeometricFiniteQuotientEquiv H L)
      (DegreeData.finiteUnramifiedRestriction
        rationalCyclotomicDegreeData
        (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
        L.toFiniteGaloisExtension hUnramified
        ((cyclotomicUnramifiedGeometricInertiaQuotientEquiv H)
          (QuotientGroup.mk τ))) =
      AlgEquiv.restrictNormalHom E
        ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H)
          (QuotientGroup.mk τ)) := by
  dsimp only
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
  let hI := rationalCyclotomicFieldInertia_le H.field
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hI
  let _ : Algebra E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
      H L hUnramified
  let _ : @IsScalarTower F E U
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algHom
      (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
        H L hUnramified)
  let qMax := cyclotomicUnramifiedGeometricMaxQuotientEquiv H
  let qInertia := cyclotomicUnramifiedGeometricInertiaQuotientEquiv H
  let qFinite := cyclotomicUnramifiedGeometricFiniteQuotientEquiv H L
  let finiteRestriction :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
  have hInertia :
      qInertia (QuotientGroup.mk τ) =
        (QuotientGroup.mk τ :
          H.field.toSubgroup ⧸
            rationalCyclotomicDegreeData.fieldInertiaWithin H.field) :=
    QuotientGroup.quotientMulEquivOfEq_mk
      (extensionSubgroup_rationalCyclotomicFieldInertia H.field) τ
  refine (congrArg (fun z => qFinite (finiteRestriction z)) hInertia).trans ?_
  have hFiniteRestriction :=
    DegreeData.finiteUnramifiedRestriction_mk
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified τ
  refine (congrArg qFinite hFiniteRestriction).trans ?_
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hE :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
      ℚ (SeparableClosure ℚ)
      H.field L.field L.below L.normal τ x
  have hU :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
      ℚ (SeparableClosure ℚ)
      H.field
      (rationalCyclotomicDegreeData.fieldInertia H.field)
      hI (cyclotomicUnramifiedGeometricMaxExtensionNormal H) τ
      (algebraMap E U x)
  change
    τ.1 ((algebraMap E U x : U).1) =
      (qMax (QuotientGroup.mk τ) (algebraMap E U x)).1 at hU
  have hInclusion :
      ((algebraMap E U x : U) : SeparableClosure ℚ) =
        (x : SeparableClosure ℚ) :=
    rfl
  have hτ := congrArg
    (fun y : SeparableClosure ℚ => τ.1 y) hInclusion.symm
  have hRestrict :=
    AlgEquiv.restrictNormal_commutes
      (qMax (QuotientGroup.mk τ)) E x
  have hRestrictVal := congrArg
    (fun y : U => (y : SeparableClosure ℚ)) hRestrict
  exact hE.symm.trans (hτ.trans (hU.trans hRestrictVal.symm))

private theorem cyclotomicUnramifiedGeometricRestriction_quotient
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified rationalCyclotomicDegreeData)
    (q : H.field.toSubgroup ⧸
      CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        (rationalCyclotomicFieldInertia_le H.field)) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified
        ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H) q) =
      AlgEquiv.restrictNormalHom E
        ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H) q) := by
  dsimp only
  induction q using QuotientGroup.induction_on with
  | _ τ =>
      let qMax := cyclotomicUnramifiedGeometricMaxQuotientEquiv H
      let qInertia := cyclotomicUnramifiedGeometricInertiaQuotientEquiv H
      let qFinite := cyclotomicUnramifiedGeometricFiniteQuotientEquiv H L
      let finiteRestriction :=
        DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
      have hProjection :
          qInertia (qMax.symm (qMax (QuotientGroup.mk τ))) =
            qInertia (QuotientGroup.mk τ) :=
        congrArg qInertia (qMax.symm_apply_apply (QuotientGroup.mk τ))
      calc
        _ = qFinite
            (finiteRestriction
              (qInertia (qMax.symm (qMax (QuotientGroup.mk τ))))) :=
          cyclotomicUnramifiedGeometricRestriction_apply
            H L hUnramified (qMax (QuotientGroup.mk τ))
        _ = qFinite
            (finiteRestriction (qInertia (QuotientGroup.mk τ))) :=
          congrArg (fun z => qFinite (finiteRestriction z)) hProjection
        _ = _ :=
          cyclotomicUnramifiedGeometricRestriction_mk H L hUnramified τ

theorem
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_eq_restrictNormalHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified =
      (AlgEquiv.restrictNormalHom E :
        (U ≃ₐ[F] U) →* (E ≃ₐ[F] E)) := by
  dsimp only
  apply MonoidHom.ext
  intro σ
  have hσ :
      (cyclotomicUnramifiedGeometricMaxQuotientEquiv H)
          ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H).symm σ) = σ :=
    (cyclotomicUnramifiedGeometricMaxQuotientEquiv H).apply_symm_apply σ
  exact hσ ▸
    (cyclotomicUnramifiedGeometricRestriction_quotient
      H L hUnramified
      ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H).symm σ))

private theorem
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_tower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  let j : E →ₐ[K] Ω := IsScalarTower.toAlgHom K E Ω
  let G : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := j.fieldRange
      finiteDimensional :=
        j.equivFieldRange.toLinearEquiv.finiteDimensional
      isGalois := IsGalois.of_algEquiv j.equivFieldRange }
  let _ : FiniteDimensional K G := G.finiteDimensional
  let _ : NumberField G :=
    NumberField.of_module_finite K G
  let _ : IsAbelianGalois K G :=
    IsAbelianGalois.of_algHom G.toIntermediateField.val
  let _ : Algebra E G :=
    j.equivFieldRange.toRingHom.toAlgebra
  let _ : SMul E G := Algebra.toSMul
  let _ : IsScalarTower K E G :=
    IsScalarTower.of_algHom j.equivFieldRange.toAlgHom
  let _ : IsScalarTower K G Ω :=
    IntermediateField.isScalarTower_mid G.toIntermediateField
  let _ : IsScalarTower E G Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hProjection :
      AlgEquiv.restrictNormalHom G
          (infiniteGlobalArtinMonoidHom K Ω a) =
        globalArtinMonoidHom (K := K) (L := G) a :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom K Ω a G
  calc
    AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom K Ω a) =
        AlgEquiv.restrictNormalHom E
          (AlgEquiv.restrictNormalHom G
            (infiniteGlobalArtinMonoidHom K Ω a)) :=
      IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E G
        (infiniteGlobalArtinMonoidHom K Ω a)
    _ = AlgEquiv.restrictNormalHom E
          (globalArtinMonoidHom (K := K) (L := G) a) :=
      congrArg (AlgEquiv.restrictNormalHom E) hProjection
    _ = globalArtinMonoidHom (K := K) (L := E) a :=
      DFunLike.congr_fun
        (globalArtinMonoidHom_restrict_tower
          (K := K) (L := G) (E := E)) a

private theorem
    restrictNormalHom_infiniteGlobalArtinMonoidHom_apply_of_tower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (x : E) :
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) x =
      globalArtinMonoidHom (K := K) (L := E) a x := by
  exact DFunLike.congr_fun
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_tower K E Ω a) x

private theorem
    algebraMap_restrictNormalHom_infiniteGlobalArtinMonoidHom_apply_of_tower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (x : E) :
    algebraMap E Ω
        (AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom K Ω a) x) =
      algebraMap E Ω
        (globalArtinMonoidHom (K := K) (L := E) a x) := by
  exact congrArg (algebraMap E Ω)
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_apply_of_tower
      K E Ω a x)

private theorem
    abstractFixedFieldCyclotomicRestrictNormalHom_infiniteGlobalArtinMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (a : IdeleGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : NumberField F :=
      cyclotomicUnramifiedGeometricBaseNumberField H
    letI _ : NumberField E :=
      cyclotomicUnramifiedGeometricRelativeNumberField H L
    letI _ : Algebra F E := E.algebra'
    letI _ : Algebra F U := U.algebra'
    letI _ : IsAbelianGalois F E :=
      cyclotomicUnramifiedGeometricRelativeIsAbelianGalois H L
    letI _ : IsAbelianGalois F U :=
      cyclotomicUnramifiedGeometricMaximalIsAbelianGalois H
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom F U a) =
      globalArtinMonoidHom (K := F) (L := E) a := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let fNumberField : NumberField F :=
    cyclotomicUnramifiedGeometricBaseNumberField H
  let eNumberField : NumberField E :=
    cyclotomicUnramifiedGeometricRelativeNumberField H L
  let fEAlgebra : Algebra F E := E.algebra'
  let fUAlgebra : Algebra F U := U.algebra'
  let fEIsAbelianGalois : IsAbelianGalois F E :=
    cyclotomicUnramifiedGeometricRelativeIsAbelianGalois H L
  let fUIsAbelianGalois : IsAbelianGalois F U :=
    cyclotomicUnramifiedGeometricMaximalIsAbelianGalois H
  let eUAlgebra : Algebra E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
      H L hUnramified
  let fEUTower : @IsScalarTower F E U
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algHom
      (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
        H L hUnramified)
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hAmbient :=
    @algebraMap_restrictNormalHom_infiniteGlobalArtinMonoidHom_apply_of_tower
      F E U
      (inferInstance : Field F) fNumberField
      (inferInstance : Field E) eNumberField fEAlgebra
      fEIsAbelianGalois
      (inferInstance : Field U) fUAlgebra eUAlgebra
      fEUTower fUIsAbelianGalois
      a x
  have hAmbientVal := congrArg
    (fun y : U => (y : SeparableClosure ℚ))
    hAmbient
  have hLeft :
      ((algebraMap E U
          ((AlgEquiv.restrictNormalHom E
            (infiniteGlobalArtinMonoidHom F U a)) x) : U) :
        SeparableClosure ℚ) =
        (((AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom F U a)) x : E) :
          SeparableClosure ℚ) := by
    rfl
  have hRight :
      ((algebraMap E U
          ((globalArtinMonoidHom (K := F) (L := E) a) x) : U) :
        SeparableClosure ℚ) =
        (((globalArtinMonoidHom (K := F) (L := E) a) x : E) :
          SeparableClosure ℚ) := by
    rfl
  rw [← hLeft, hAmbientVal, hRight]

theorem
    abstractFixedFieldCyclotomicFiniteRestriction_infiniteGlobalArtinMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (a : IdeleGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : NumberField F :=
      cyclotomicUnramifiedGeometricBaseNumberField H
    letI _ : NumberField E :=
      cyclotomicUnramifiedGeometricRelativeNumberField H L
    letI _ : Algebra F E := E.algebra'
    letI _ : Algebra F U := U.algebra'
    letI _ : IsAbelianGalois F E :=
      cyclotomicUnramifiedGeometricRelativeIsAbelianGalois H L
    letI _ : IsAbelianGalois F U :=
      cyclotomicUnramifiedGeometricMaximalIsAbelianGalois H
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified
        (infiniteGlobalArtinMonoidHom F U a) =
      globalArtinMonoidHom (K := F) (L := E) a := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let fNumberField : NumberField F :=
    cyclotomicUnramifiedGeometricBaseNumberField H
  let eNumberField : NumberField E :=
    cyclotomicUnramifiedGeometricRelativeNumberField H L
  let fEAlgebra : Algebra F E := E.algebra'
  let fUAlgebra : Algebra F U := U.algebra'
  let fEIsAbelianGalois : IsAbelianGalois F E :=
    cyclotomicUnramifiedGeometricRelativeIsAbelianGalois H L
  let fUIsAbelianGalois : IsAbelianGalois F U :=
    cyclotomicUnramifiedGeometricMaximalIsAbelianGalois H
  let eUAlgebra : Algebra E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
      H L hUnramified
  let fEUTower : @IsScalarTower F E U
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algHom
      (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
        H L hUnramified)
  apply AlgEquiv.ext
  intro x
  have hRestrictionValue := DFunLike.congr_fun
    (DFunLike.congr_fun
      (abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_eq_restrictNormalHom
        H L hUnramified)
      (infiniteGlobalArtinMonoidHom
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field))
        a))
    x
  have hArtinValue := DFunLike.congr_fun
    (abstractFixedFieldCyclotomicRestrictNormalHom_infiniteGlobalArtinMonoidHom
      H L hUnramified a)
    x
  exact hRestrictionValue.trans hArtinValue

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.OverextensionArtin
section
open scoped Classical IsMulCommutative
open NumberField
open IdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

section ComplexConjugationOverextension

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

section



local instance
    ramifiedInfinitePlaceOverextensionIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

public noncomputable def quotientLiftData
    {A B : Type} [CommGroup A] [Group B]
    (N : Subgroup A) (f : A →* B)
    (hN : ∀ x, x ∈ N → f x = 1) :
    {g : A ⧸ N →* B //
      ∀ x, g (QuotientGroup.mk' N x) = f x} := by
  refine ⟨QuotientGroup.lift N f hN, ?_⟩
  intro x
  exact QuotientGroup.lift_mk _ _ _

private theorem globalNormResidueEquiv_mk_one
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E] :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv F E)
        (QuotientGroup.mk (1 : IdeleClassGroup F)) =
      1 := by
  change
    Additive.toMul
        (globalNormResidueEquiv F E
          (Additive.ofMul
            (QuotientGroup.mk'
              (OrdinaryIdeleClass.normToBase F E).range
              (1 : IdeleClassGroup F)))) =
      1
  simpa only [globalNormResidueMonoidHom_apply] using
    map_one (globalNormResidueMonoidHom F E)

private theorem globalNormResidueEquiv_mk
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (c : IdeleClassGroup F) :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv F E)
        (QuotientGroup.mk c) =
      globalNormResidueMonoidHom F E c := by
  change
    Additive.toMul
        (globalNormResidueEquiv F E
          (Additive.ofMul
            (QuotientGroup.mk'
              (OrdinaryIdeleClass.normToBase F E).range c))) =
      globalNormResidueMonoidHom F E c
  exact (globalNormResidueMonoidHom_apply F E c).symm

private theorem globalNormResidueEquiv_ne_one_of_ne_mk_one
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (q :
      IdeleClassGroup F ⧸
        (OrdinaryIdeleClass.normToBase F E).range)
    (hq : q ≠ QuotientGroup.mk (1 : IdeleClassGroup F)) :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv F E) q ≠
      1 := by
  intro h
  apply hq
  apply
    (AddEquiv.toMultiplicative
      (globalNormResidueEquiv F E)).injective
  exact
    h.trans
      (globalNormResidueEquiv_mk_one F E).symm

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem
    ramifiedInfinitePlaceOverextensionGlobalArtin_principalIdele
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (x :
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)ˣ) :
    globalArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        (IdeleGroup.principalIdele
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified) x) =
      1 := by
  let :
      IsAbelianGalois ℚ rationalComplexificationCyclotomicField :=
    rationalComplexificationCyclotomicField_isAbelianGalois
  apply
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction_injective
      (K := K) (L := L) v hRamified
  have hdiamond :=
    DFunLike.congr_fun
      (globalArtinMonoidHom_norm_restriction
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        (K' :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L' :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v))
      (IdeleGroup.principalIdele
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified) x)
  change
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction
        (K := K) (L := L) v hRamified
        (globalArtinMonoidHom
          (K :=
            ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
          (L :=
            infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)
          (IdeleGroup.principalIdele
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified) x)) =
      globalArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        (IdeleGroup.norm ℚ
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (IdeleGroup.principalIdele
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified) x)) at hdiamond
  rw [IdeleGroup.norm_principalIdele,
    rationalComplexificationGlobalArtin_principalIdele] at hdiamond
  simpa only [map_one] using hdiamond

noncomputable def
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified) →*
      Gal(
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) /
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :=
  QuotientGroup.lift
    (IdeleGroup.principalSubgroup
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified))
    (globalArtinMonoidHom
      (K :=
        ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v))
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ramifiedInfinitePlaceOverextensionGlobalArtin_principalIdele
          (K := K) (L := L) v hRamified x)

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (a :
      IdeleGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified))
          a) =
      globalArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        a := by
  rw [ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom]
  exact QuotientGroup.lift_mk _ _ _

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_ideleClassNorm
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (c :
      IdeleClassGroup
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)) :
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified
        (OrdinaryIdeleClass.normToBase
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          c) =
      1 := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified
        (OrdinaryIdeleClass.normToBase
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup
              (infinitePlaceComplexificationOverfield
                (K := K) (L := L) v))
            a)) =
      1
  rw [ideleClassNorm_mk,
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_mk]
  exact
    globalArtinMonoidHom_ideleNorm_eq_one
      (K :=
        ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      a

public noncomputable def
    ramifiedInfinitePlaceOverextensionNormQuotientArtinData
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :=
  quotientLiftData
    (A :=
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified))
    (B :=
      Gal(
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) /
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)))
    (OrdinaryIdeleClass.normToBase
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)).range
    (ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
      (K := K) (L := L) v hRamified)
    (by
      rintro _ ⟨c, rfl⟩
      exact
        ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_ideleClassNorm
          (K := K) (L := L) v hRamified c)

noncomputable def
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :=
  (ramifiedInfinitePlaceOverextensionNormQuotientArtinData
    (K := K) (L := L) v hRamified).1

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ∀ c :
        IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified),
      ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
          (K := K) (L := L) v hRamified
          (QuotientGroup.mk c) =
        ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
          (K := K) (L := L) v hRamified c :=
  (ramifiedInfinitePlaceOverextensionNormQuotientArtinData
    (K := K) (L := L) v hRamified).2

private theorem surjectiveOfMapsToRepresentatives {A B C : Type*}
    {f : A → C} {g : B → C} {π : A → B}
    (hcomm : ∀ a, g (π a) = f a) (hf : Function.Surjective f) :
    Function.Surjective g := by
  intro c
  obtain ⟨a, ha⟩ := hf c
  exact ⟨π a, (hcomm a).trans ha⟩

omit [NumberField K] [FiniteDimensional K L] in

set_option maxHeartbeats 4000000 in
theorem
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_surjective
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Function.Surjective
      (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
        (K := K) (L := L) v hRamified) := by
  apply surjectiveOfMapsToRepresentatives
    (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_mk
      (K := K) (L := L) v hRamified)
  apply surjectiveOfMapsToRepresentatives
    (ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_mk
      (K := K) (L := L) v hRamified)
  exact globalArtinMonoidHom_surjective
    (K := ramifiedInfinitePlaceRealFixedField (K := K) (L := L) v hRamified)
    (L := infinitePlaceComplexificationOverfield (K := K) (L := L) v)

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_bijective
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Function.Bijective
      (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
        (K := K) (L := L) v hRamified) := by
  let K' :=
    ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified
  let L' :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let Q :=
    IdeleClassGroup K' ⧸
      (OrdinaryIdeleClass.normToBase K' L').range
  let e : Q ≃* Gal(L' / K') :=
    AddEquiv.toMultiplicative
      (globalNormResidueEquiv K' L')
  let : Finite Q :=
    Finite.of_injective e e.injective
  exact
    (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_surjective
      (K := K) (L := L) v hRamified).bijective_of_nat_card_le
        (Nat.card_congr e.toEquiv).le

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextension_galois_eq_of_ne_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    {σ τ :
      Gal(
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) /
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified))}
    (hσ : σ ≠ 1)
    (hτ : τ ≠ 1) :
    σ = τ := by
  rcases
      ramifiedInfinitePlaceOverextension_eq_one_or_conjugation
        (K := K) (L := L) v hRamified σ with hσ1 | hσc
  · exact (hσ hσ1).elim
  rcases
      ramifiedInfinitePlaceOverextension_eq_one_or_conjugation
        (K := K) (L := L) v hRamified τ with hτ1 | hτc
  · exact (hτ hτ1).elim
  exact hσc.trans hτc.symm

omit [NumberField K] [FiniteDimensional K L] in
private theorem
    ramifiedInfinitePlaceOverextensionGlobalNormResidue_ne_one_of_ne_mk_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (q :
      IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified) ⧸
        (OrdinaryIdeleClass.normToBase
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)).range)
    (hq :
      q ≠
        QuotientGroup.mk
          (1 :
            IdeleClassGroup
              (ramifiedInfinitePlaceRealFixedField
                (K := K) (L := L) v hRamified))) :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)) q ≠
      1 := by
  exact
    globalNormResidueEquiv_ne_one_of_ne_mk_one
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
      q hq

omit [NumberField K] [FiniteDimensional K L] in
private theorem
    ramifiedInfinitePlaceOverextensionGlobalNormResidue_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v))
        (QuotientGroup.mk c) =
      globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) c := by
  exact
    globalNormResidueEquiv_mk
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
      c

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_eq_globalNormResidue_apply
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (q :
      IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified) ⧸
        (OrdinaryIdeleClass.normToBase
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)).range) :
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
        (K := K) (L := L) v hRamified q =
      AddEquiv.toMultiplicative
        (globalNormResidueEquiv
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)) q := by
  let K' :=
    ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified
  let L' :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let N := (OrdinaryIdeleClass.normToBase K' L').range
  let Q := IdeleClassGroup K' ⧸ N
  let : N.Normal := inferInstance
  change Q at q
  let qOne : Q :=
    QuotientGroup.mk
      (1 :
        IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified))
  have hArtinOne :
      ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
          (K := K) (L := L) v hRamified
          (QuotientGroup.mk
            (1 :
              IdeleClassGroup
                (ramifiedInfinitePlaceRealFixedField
                  (K := K) (L := L) v hRamified))) =
        1 := by
    rw [ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_mk,
      map_one]
  have hResidueOne :
      AddEquiv.toMultiplicative
          (globalNormResidueEquiv
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v))
          (QuotientGroup.mk
            (1 :
              IdeleClassGroup
                (ramifiedInfinitePlaceRealFixedField
                  (K := K) (L := L) v hRamified))) =
        1 := by
    exact
      globalNormResidueEquiv_mk_one
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
  by_cases hq : q = qOne
  · subst q
    dsimp only [qOne]
    exact hArtinOne.trans hResidueOne.symm
  · have hArtinNe :
        ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
            (K := K) (L := L) v hRamified q ≠
          1 := by
      intro h
      apply hq
      apply
        (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_bijective
          (K := K) (L := L) v hRamified).1
      exact
        h.trans
          hArtinOne.symm
    have hqRaw :
        q ≠
          QuotientGroup.mk
            (1 :
              IdeleClassGroup
                (ramifiedInfinitePlaceRealFixedField
                  (K := K) (L := L) v hRamified)) := by
      intro h
      apply hq
      exact h
    have hNormResidueNe :=
      ramifiedInfinitePlaceOverextensionGlobalNormResidue_ne_one_of_ne_mk_one
        (K := K) (L := L) v hRamified q hqRaw
    exact
      ramifiedInfinitePlaceOverextension_galois_eq_of_ne_one
        (K := K) (L := L) v hRamified hArtinNe hNormResidueNe

omit [NumberField K] [FiniteDimensional K L] in
private theorem
    ramifiedInfinitePlaceOverextensionIdeleClassArtin_eq_globalNormResidueEquiv_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified c =
      AddEquiv.toMultiplicative
        (globalNormResidueEquiv
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v))
        (QuotientGroup.mk c) := by
  exact
    (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_mk
      (K := K) (L := L) v hRamified c).symm.trans
      (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_eq_globalNormResidue_apply
        (K := K) (L := L) v hRamified
        (QuotientGroup.mk c))

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_eq_globalNormResidue_apply
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified c =
      globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) c := by
  exact
    (ramifiedInfinitePlaceOverextensionIdeleClassArtin_eq_globalNormResidueEquiv_mk
      (K := K) (L := L) v hRamified
      c).trans
      (ramifiedInfinitePlaceOverextensionGlobalNormResidue_mk
        (K := K) (L := L) v hRamified c)

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem
    globalNormResidueMonoidHom_ramifiedInfinitePlaceOverextension_ideleClass_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (a :
      IdeleGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified))
          a) =
      globalArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        a := by
  exact
    (ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_eq_globalNormResidue_apply
      (K := K) (L := L) v hRamified
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified))
        a)).symm.trans
      (ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_mk
        (K := K) (L := L) v hRamified a)

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem
    globalNormResidueMonoidHom_ramifiedInfinitePlaceOverextension_infinitePlaceIdeleClass
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (w :
      InfinitePlace
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified))
    (x : w.Completionˣ) :
    globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (IdeleGroup.infinitePlaceIdeleClass w x) =
      chosenInfinitePlaceArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        w x := by
  change
    globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified))
          (IdeleGroup.infinitePlaceIdele w x)) =
      chosenInfinitePlaceArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        w x
  rw [
    globalNormResidueMonoidHom_ramifiedInfinitePlaceOverextension_ideleClass_mk,
    globalArtinMonoidHom_infinitePlaceIdele]

end

end ComplexConjugationOverextension

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidueAbelianization
section
open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

local instance
    globalNormResidueAbelianization_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

noncomputable def
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization :
    Additive
        (Group.Abelianization
          (ClassFormation.FiniteGaloisSubextension.extensionQuotient
            (numberFieldTowerFiniteGaloisSubextension K L))) ≃+
      Additive (Group.Abelianization (Gal(L / K))) :=
  MulEquiv.toAdditive
    (MulEquiv.abelianizationCongr
      (numberFieldTowerExtensionQuotientEquivGaloisGroup K L))

private theorem numberFieldTowerAbelianizationCongr_of
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    MulEquiv.abelianizationCongr
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L)
        (Group.Abelianization.of q) =
      Group.Abelianization.of
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q) :=
  abelianizationCongr_of
    (numberFieldTowerExtensionQuotientEquivGaloisGroup K L) q

@[simp]
theorem
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization_of
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
        K L (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul
        (Group.Abelianization.of
          (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q)) := by
  exact
    congrArg Additive.ofMul
      (numberFieldTowerAbelianizationCongr_of K L q)

public noncomputable def
    numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv :
    FiniteNormQuotient rationalIdeleClassRepresentation
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L) ≃+
      Additive (Group.Abelianization (Gal(L / K))) := by
  let _ : Finite _ :=
    (numberFieldTowerReciprocityFiniteAbstractField K L).finite
  let _ :
      (CyclicCohomology.extensionSubgroup
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).Normal :=
    numberFieldTowerExtensionSubgroup_normal K L
  let _ : Finite _ :=
    (numberFieldTowerFiniteGaloisSubextension K L).finite
  letI : AddCommGroup
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
    finiteNormQuotientAddCommGroup rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  exact
    @AddEquiv.trans
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
      (Additive
        (Group.Abelianization
          (ClassFormation.FiniteGaloisSubextension.extensionQuotient
            (numberFieldTowerFiniteGaloisSubextension K L))))
      (Additive (Group.Abelianization (Gal(L / K))))
      inferInstance inferInstance inferInstance
      (rationalCyclotomicDegreeData.normResidueSymbol
        rationalIdeleClassRepresentation
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        (numberFieldTowerReciprocityFiniteAbstractField K L)
        (numberFieldTowerFiniteGaloisSubextension K L))
      (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
        K L)

noncomputable def globalNormResidueAbelianizationEquiv :
    Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃+
      Additive (Group.Abelianization (Gal(L / K))) := by
  exact
    (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
        K L).symm.trans
      (numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv K L)

private theorem
    numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv_apply
    (x :
      FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    letI :=
      (numberFieldTowerReciprocityFiniteAbstractField K L).finite
    letI :=
      numberFieldTowerExtensionSubgroup_normal K L
    letI :=
      (numberFieldTowerFiniteGaloisSubextension K L).finite
    numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv K L x =
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
        K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x) := by
  let hBaseFinite :=
    (numberFieldTowerReciprocityFiniteAbstractField K L).finite
  let hExtensionNormal :=
    numberFieldTowerExtensionSubgroup_normal K L
  let hRelativeFinite :=
    (numberFieldTowerFiniteGaloisSubextension K L).finite
  rfl

private theorem globalNormResidueAbelianizationEquiv_transport_apply
    (x :
      FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    globalNormResidueAbelianizationEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv K L x := by
  simp only [globalNormResidueAbelianizationEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]

theorem globalNormResidueAbelianizationEquiv_finiteNormClass
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    letI := (numberFieldTowerReciprocityFiniteAbstractField K L).finite
    letI := numberFieldTowerExtensionSubgroup_normal K L
    letI := (numberFieldTowerFiniteGaloisSubextension K L).finite
    globalNormResidueAbelianizationEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
        K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x) := by
  exact (globalNormResidueAbelianizationEquiv_transport_apply K L x).trans
    (numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv_apply K L x)

@[simp]
theorem globalNormResidueAbelianizationEquiv_finiteReciprocityHom
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    letI :=
      (numberFieldTowerReciprocityFiniteAbstractField K L).finite
    letI :=
      numberFieldTowerExtensionSubgroup_normal K L
    letI :=
      (numberFieldTowerFiniteGaloisSubextension K L).finite
    globalNormResidueAbelianizationEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L
          (rationalCyclotomicDegreeData.finiteReciprocityHom
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            (rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
                rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerFiniteGaloisSubextension K L).field
            (numberFieldTowerFiniteGaloisSubextension K L).below
            (hLnormal :=
              (numberFieldTowerFiniteGaloisSubextension K L).normal)
            (hLfinite :=
              (numberFieldTowerFiniteGaloisSubextension K L).finite)
            (Additive.ofMul q))) =
      Additive.ofMul
        (Group.Abelianization.of
          (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q)) := by
  let hBaseFinite :=
    (numberFieldTowerReciprocityFiniteAbstractField K L).finite
  let hExtensionNormal :=
    numberFieldTowerExtensionSubgroup_normal K L
  let hRelativeFinite :=
    (numberFieldTowerFiniteGaloisSubextension K L).finite
  let x :=
    rationalCyclotomicDegreeData.finiteReciprocityHom
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      (rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
      (numberFieldTowerReciprocityFiniteAbstractField K L)
      (numberFieldTowerFiniteGaloisSubextension K L).field
      (numberFieldTowerFiniteGaloisSubextension K L).below
      (hLnormal :=
        (numberFieldTowerFiniteGaloisSubextension K L).normal)
      (hLfinite :=
        (numberFieldTowerFiniteGaloisSubextension K L).finite)
      (Additive.ofMul q)
  have hxNorm :
      rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x =
        Additive.ofMul (Group.Abelianization.of q) :=
    rationalCyclotomicDegreeData.normResidueSymbol_finiteReciprocityHom
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      (numberFieldTowerReciprocityFiniteAbstractField K L)
      (numberFieldTowerFiniteGaloisSubextension K L) q
  exact
    (globalNormResidueAbelianizationEquiv_transport_apply K L x).trans
      ((numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv_apply
          K L x).trans
        ((congrArg
            (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
              K L)
            hxNorm).trans
          (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization_of
            K L q)))

noncomputable def globalReciprocityAbelianizationEquiv :
    Additive (Group.Abelianization (Gal(L / K))) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) :=
  (globalNormResidueAbelianizationEquiv K L).symm

noncomputable def globalNormResidueAbelianizationMonoidHom :
    IdeleClassGroup K →*
      Group.Abelianization (Gal(L / K)) := by
  let e :
      (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃*
        Group.Abelianization (Gal(L / K)) :=
    AddEquiv.toMultiplicative
      (globalNormResidueAbelianizationEquiv K L)
  exact
    e.toMonoidHom.comp
      (QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K L).range)

@[simp]
theorem globalNormResidueAbelianizationMonoidHom_apply
    (c : IdeleClassGroup K) :
    globalNormResidueAbelianizationMonoidHom K L c =
      Additive.toMul
        (globalNormResidueAbelianizationEquiv K L
          (Additive.ofMul
            (QuotientGroup.mk'
              (OrdinaryIdeleClass.normToBase K L).range c))) :=
  rfl

theorem globalNormResidueAbelianizationMonoidHom_finiteNormClass
    (c : IdeleClassGroup K) :
    letI := (numberFieldTowerReciprocityFiniteAbstractField K L).finite
    letI := numberFieldTowerExtensionSubgroup_normal K L
    letI := (numberFieldTowerFiniteGaloisSubextension K L).finite
    globalNormResidueAbelianizationMonoidHom K L c =
      Additive.toMul
        (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
          K L
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerFiniteGaloisSubextension K L)
            (finiteNormClass rationalIdeleClassRepresentation
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
              (numberFieldTowerIdeleClassEquivAmbientFixed K L
                (Additive.ofMul c))))) := by
  let x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) :=
    finiteNormClass rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
      (numberFieldTowerIdeleClassEquivAmbientFixed K L (Additive.ofMul c))
  have hclass :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
      K L c
  calc
    _ = Additive.toMul
        (globalNormResidueAbelianizationEquiv K L
          (Additive.ofMul
            (QuotientGroup.mk' (OrdinaryIdeleClass.normToBase K L).range c))) :=
      globalNormResidueAbelianizationMonoidHom_apply K L c
    _ = Additive.toMul
        (globalNormResidueAbelianizationEquiv K L
          (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
            K L x)) :=
      congrArg (fun q => Additive.toMul
        (globalNormResidueAbelianizationEquiv K L q)) hclass.symm
    _ = _ := congrArg Additive.toMul
      (globalNormResidueAbelianizationEquiv_finiteNormClass K L x)

@[simp]
theorem globalNormResidueAbelianizationMonoidHom_eq_one_iff
    (c : IdeleClassGroup K) :
    globalNormResidueAbelianizationMonoidHom K L c = 1 ↔
      c ∈ (OrdinaryIdeleClass.normToBase K L).range := by
  let e :=
    AddEquiv.toMultiplicative
      (globalNormResidueAbelianizationEquiv K L)
  change
    e (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range c) =
        1 ↔
      c ∈ (OrdinaryIdeleClass.normToBase K L).range
  constructor
  · intro h
    have hq :
        QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase K L).range c =
          1 := by
      apply
        e.injective
      exact h.trans (map_one e).symm
    exact (QuotientGroup.eq_one_iff c).1 hq
  · intro hc
    have hq :
        QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase K L).range c =
          1 :=
      (QuotientGroup.eq_one_iff c).2 hc
    exact
      (congrArg e hq).trans
        (map_one e)

theorem globalNormResidueAbelianizationMonoidHom_surjective :
    Function.Surjective
      (globalNormResidueAbelianizationMonoidHom K L) := by
  let e :
      (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃*
        Group.Abelianization (Gal(L / K)) :=
    AddEquiv.toMultiplicative
      (globalNormResidueAbelianizationEquiv K L)
  intro y
  obtain ⟨q, hq⟩ := e.surjective y
  obtain ⟨c, hc⟩ :=
    QuotientGroup.mk'_surjective
      (OrdinaryIdeleClass.normToBase K L).range q
  refine ⟨c, ?_⟩
  calc
    globalNormResidueAbelianizationMonoidHom K L c =
        Additive.toMul
          (globalNormResidueAbelianizationEquiv K L
            (Additive.ofMul
              (QuotientGroup.mk'
                (OrdinaryIdeleClass.normToBase K L).range c))) :=
      globalNormResidueAbelianizationMonoidHom_apply K L c
    _ = e q := congrArg e hc
    _ = y := hq

noncomputable def globalNormResidueAbelianizationIdeleMonoidHom :
    IdeleGroup K →*
      Group.Abelianization (Gal(L / K)) :=
  (globalNormResidueAbelianizationMonoidHom K L).comp
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K))

@[simp]
theorem globalNormResidueAbelianizationIdeleMonoidHom_apply
    (a : IdeleGroup K) :
    globalNormResidueAbelianizationIdeleMonoidHom K L a =
      globalNormResidueAbelianizationMonoidHom K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) :=
  rfl

@[simp]
theorem globalNormResidueAbelianizationIdeleMonoidHom_principalIdele
    (x : Kˣ) :
    globalNormResidueAbelianizationIdeleMonoidHom K L
        (IdeleGroup.principalIdele K x) =
      1 := by
  have hclass :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x) =
        1 :=
    (QuotientGroup.eq_one_iff
      (IdeleGroup.principalIdele K x)).2
      ⟨x, rfl⟩
  calc
    globalNormResidueAbelianizationIdeleMonoidHom K L
          (IdeleGroup.principalIdele K x) =
        globalNormResidueAbelianizationMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (IdeleGroup.principalIdele K x)) :=
      globalNormResidueAbelianizationIdeleMonoidHom_apply K L _
    _ = globalNormResidueAbelianizationMonoidHom K L 1 :=
      congrArg
        (globalNormResidueAbelianizationMonoidHom K L)
        hclass
    _ = 1 := map_one _

theorem globalNormResidueAbelianizationIdeleMonoidHom_surjective :
    Function.Surjective
      (globalNormResidueAbelianizationIdeleMonoidHom K L) :=
  (globalNormResidueAbelianizationMonoidHom_surjective K L).comp
    (QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K))

@[simp]
theorem globalNormResidueAbelianizationIdeleMonoidHom_eq_one_iff
    (a : IdeleGroup K) :
    globalNormResidueAbelianizationIdeleMonoidHom K L a = 1 ↔
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a ∈
        (OrdinaryIdeleClass.normToBase K L).range := by
  simpa only [
    globalNormResidueAbelianizationIdeleMonoidHom_apply] using
      globalNormResidueAbelianizationMonoidHom_eq_one_iff K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)

@[simp]
theorem globalNormResidueAbelianizationIdeleMonoidHom_ker :
    (globalNormResidueAbelianizationIdeleMonoidHom K L).ker =
      (OrdinaryIdeleClass.normToBase K L).range.comap
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)) := by
  ext a
  change
    globalNormResidueAbelianizationIdeleMonoidHom K L a = 1 ↔
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a ∈
        (OrdinaryIdeleClass.normToBase K L).range
  exact
    globalNormResidueAbelianizationIdeleMonoidHom_eq_one_iff
      K L a

@[simp]
theorem globalNormResidueAbelianizationMonoidHom_ker :
    (globalNormResidueAbelianizationMonoidHom K L).ker =
      (OrdinaryIdeleClass.normToBase K L).range := by
  ext c
  change
    globalNormResidueAbelianizationMonoidHom K L c = 1 ↔
      c ∈ (OrdinaryIdeleClass.normToBase K L).range
  exact
    globalNormResidueAbelianizationMonoidHom_eq_one_iff
      K L c

theorem ideleClassNorm_index_eq_galoisAbelianization_card :
    (OrdinaryIdeleClass.normToBase K L).range.index =
      Nat.card (Group.Abelianization (Gal(L / K))) := by
  calc
    (OrdinaryIdeleClass.normToBase K L).range.index =
        Nat.card
          (IdeleClassGroup K ⧸
            (OrdinaryIdeleClass.normToBase K L).range) :=
      Subgroup.index_eq_card
        ((OrdinaryIdeleClass.normToBase K L).range)
    _ =
        Nat.card
          (Additive
            (IdeleClassGroup K ⧸
              (OrdinaryIdeleClass.normToBase K L).range)) :=
      (Nat.card_congr Additive.toMul).symm
    _ =
        Nat.card
          (Additive
            (Group.Abelianization (Gal(L / K)))) :=
      Nat.card_congr
        (globalNormResidueAbelianizationEquiv K L).toEquiv
    _ =
        Nat.card
          (Group.Abelianization (Gal(L / K))) :=
      Nat.card_congr Additive.toMul

section AbelianSpecialization

variable
    (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]

private theorem
    globalNormResidueAbelianizationEquiv_abelianSpecialization_apply
    (q :
      Additive
        (IdeleClassGroup F ⧸
          (OrdinaryIdeleClass.normToBase F E).range)) :
    MulEquiv.toAdditive
          (Group.Abelianization.equivOfComm :
            Gal(E / F) ≃*
              Group.Abelianization (Gal(E / F))).symm
        (globalNormResidueAbelianizationEquiv F E q) =
      globalNormResidueEquiv F E q := by
  let H :=
    numberFieldTowerReciprocityFiniteAbstractField F E
  let T :=
    numberFieldTowerFiniteGaloisSubextension F E
  let hBaseFinite := H.finite
  let hExtensionNormal :=
    numberFieldTowerExtensionSubgroup_normal F E
  let hRelativeFinite := T.finite
  let hUnramified :=
    rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
  let r :=
    rationalCyclotomicDegreeData.finiteReciprocityHom
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      hUnramified H T.field T.below
      (hLnormal := T.normal)
      (hLfinite := T.finite)
  let n :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient F E
  let canonical :
      Gal(E / F) ≃*
        Group.Abelianization (Gal(E / F)) :=
    Group.Abelianization.equivOfComm
  have hr : Function.Surjective r :=
    rationalCyclotomicIdeleClassValuationData.abstractReciprocity_finiteReciprocityHom_surjective
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      hUnramified H T
  obtain ⟨x, rfl⟩ := n.surjective q
  obtain ⟨t, rfl⟩ := hr x
  have hAbelianized :=
    globalNormResidueAbelianizationEquiv_finiteReciprocityHom
      F E (Additive.toMul t)
  have hOrdinary :=
    globalNormResidueEquiv_finiteReciprocityHom
      F E (Additive.toMul t)
  calc
    MulEquiv.toAdditive canonical.symm
          (globalNormResidueAbelianizationEquiv F E (n (r t))) =
        MulEquiv.toAdditive canonical.symm
          (Additive.ofMul
            (Group.Abelianization.of
              (numberFieldTowerExtensionQuotientEquivGaloisGroup
                F E (Additive.toMul t)))) :=
      congrArg (MulEquiv.toAdditive canonical.symm) hAbelianized
    _ =
        Additive.ofMul
          (numberFieldTowerExtensionQuotientEquivGaloisGroup
            F E (Additive.toMul t)) :=
      congrArg Additive.ofMul
        (canonical.symm_apply_apply
          (numberFieldTowerExtensionQuotientEquivGaloisGroup
            F E (Additive.toMul t)))
    _ = globalNormResidueEquiv F E (n (r t)) :=
      hOrdinary.symm

theorem globalNormResidueAbelianizationEquiv_abelianSpecialization :
    (globalNormResidueAbelianizationEquiv F E).trans
        (MulEquiv.toAdditive
          (Group.Abelianization.equivOfComm :
            Gal(E / F) ≃*
              Group.Abelianization (Gal(E / F))).symm) =
      globalNormResidueEquiv F E := by
  apply AddEquiv.ext
  intro q
  exact
    globalNormResidueAbelianizationEquiv_abelianSpecialization_apply
      F E q

theorem globalReciprocityAbelianizationEquiv_abelianSpecialization :
    (MulEquiv.toAdditive
        (Group.Abelianization.equivOfComm :
          Gal(E / F) ≃*
            Group.Abelianization (Gal(E / F)))).trans
      (globalReciprocityAbelianizationEquiv F E) =
        globalReciprocityEquiv F E := by
  change
    ((globalNormResidueAbelianizationEquiv F E).trans
      (MulEquiv.toAdditive
        (Group.Abelianization.equivOfComm :
          Gal(E / F) ≃*
            Group.Abelianization (Gal(E / F))).symm)).symm =
      (globalNormResidueEquiv F E).symm
  exact
    congrArg AddEquiv.symm
      (globalNormResidueAbelianizationEquiv_abelianSpecialization F E)

private theorem
    globalNormResidueAbelianizationMonoidHom_abelianSpecialization_apply
    (c : IdeleClassGroup F) :
    (Group.Abelianization.equivOfComm :
        Gal(E / F) ≃*
          Group.Abelianization (Gal(E / F))).symm
        (globalNormResidueAbelianizationMonoidHom F E c) =
      globalNormResidueMonoidHom F E c := by
  simpa only [
    globalNormResidueAbelianizationMonoidHom_apply,
    globalNormResidueMonoidHom_apply,
    MulEquiv.toAdditive_apply_apply,
    MonoidHom.toAdditive_apply_apply,
    MulEquiv.coe_toMonoidHom,
    toMul_ofMul] using
      congrArg Additive.toMul
        (globalNormResidueAbelianizationEquiv_abelianSpecialization_apply
          F E
          (Additive.ofMul
            (QuotientGroup.mk'
              (OrdinaryIdeleClass.normToBase F E).range c)))

theorem
    globalNormResidueAbelianizationMonoidHom_abelianSpecialization :
    (Group.Abelianization.equivOfComm :
        Gal(E / F) ≃*
          Group.Abelianization (Gal(E / F))).symm.toMonoidHom.comp
        (globalNormResidueAbelianizationMonoidHom F E) =
      globalNormResidueMonoidHom F E := by
  apply MonoidHom.ext
  intro c
  exact
    globalNormResidueAbelianizationMonoidHom_abelianSpecialization_apply
      F E c

theorem
    globalNormResidueAbelianizationIdeleMonoidHom_abelianSpecialization :
    (Group.Abelianization.equivOfComm :
        Gal(E / F) ≃*
          Group.Abelianization (Gal(E / F))).symm.toMonoidHom.comp
        (globalNormResidueAbelianizationIdeleMonoidHom F E) =
      (globalNormResidueMonoidHom F E).comp
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup F)) := by
  apply MonoidHom.ext
  intro a
  simpa only [
    MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom,
    globalNormResidueAbelianizationIdeleMonoidHom_apply] using
      globalNormResidueAbelianizationMonoidHom_abelianSpecialization_apply
        F E
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup F) a)

end AbelianSpecialization

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.TopologicalGlobalNormResidueAbelianization
section
open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

local instance
    topologicalGlobalNormResidueAbelianization_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    topologicalGlobalNormResidueAbelianization_galoisAbelianizationTopology :
    TopologicalSpace (Group.Abelianization (Gal(L / K))) := by
  change
    TopologicalSpace
      (Gal(L / K) ⧸ commutator (Gal(L / K)))
  infer_instance

theorem ideleClassNormAbelianizationQuotient_discreteTopology :
    DiscreteTopology
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) := by
  apply QuotientGroup.discreteTopology
  exact
    GlobalClassFields.ideleClassNorm_range_isOpen
      (K := K) (L := L)

omit [NumberField K] [NumberField L] [IsGalois K L] in

theorem finiteGaloisAbelianization_discreteTopology :
    DiscreteTopology
      (Group.Abelianization (Gal(L / K))) := by
  change
    DiscreteTopology
      (Gal(L / K) ⧸
        commutator (Gal(L / K)))
  apply QuotientGroup.discreteTopology
  exact isOpen_discrete _

local instance
    topologicalGlobalNormResidueAbelianization_normQuotientDiscreteTopology :
    DiscreteTopology
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  ideleClassNormAbelianizationQuotient_discreteTopology K L

local instance
    topologicalGlobalNormResidueAbelianization_galoisAbelianizationDiscreteTopology :
    DiscreteTopology (Group.Abelianization (Gal(L / K))) :=
  finiteGaloisAbelianization_discreteTopology K L

noncomputable def globalNormResidueAbelianizationContinuousMulEquiv :
    (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) ≃ₜ*
      Group.Abelianization (Gal(L / K)) := by
  let e :
      (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃*
        Group.Abelianization (Gal(L / K)) :=
    AddEquiv.toMultiplicative
      (globalNormResidueAbelianizationEquiv K L)
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem globalNormResidueAbelianizationContinuousMulEquiv_apply
    (c :
      IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :
    globalNormResidueAbelianizationContinuousMulEquiv K L c =
      Additive.toMul
        (globalNormResidueAbelianizationEquiv K L
          (Additive.ofMul c)) := by
  rfl

noncomputable def globalReciprocityAbelianizationContinuousMulEquiv :
    Group.Abelianization (Gal(L / K)) ≃ₜ*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  (globalNormResidueAbelianizationContinuousMulEquiv K L).symm

@[simp]
theorem globalReciprocityAbelianizationContinuousMulEquiv_apply
    (σ : Group.Abelianization (Gal(L / K))) :
    globalReciprocityAbelianizationContinuousMulEquiv K L σ =
      Additive.toMul
        ((globalNormResidueAbelianizationEquiv K L).symm
          (Additive.ofMul σ)) := by
  rfl

noncomputable def
    ideleClassNormAbelianizationQuotientContinuousMonoidHom :
    IdeleClassGroup K →ₜ*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  { QuotientGroup.mk'
      (OrdinaryIdeleClass.normToBase K L).range with
    continuous_toFun := QuotientGroup.continuous_mk }

noncomputable def
    globalNormResidueAbelianizationContinuousMonoidHom :
    IdeleClassGroup K →ₜ*
      Group.Abelianization (Gal(L / K)) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
      (globalNormResidueAbelianizationContinuousMulEquiv K L)).comp
    (ideleClassNormAbelianizationQuotientContinuousMonoidHom K L)

@[simp]
theorem globalNormResidueAbelianizationContinuousMonoidHom_apply
    (c : IdeleClassGroup K) :
    globalNormResidueAbelianizationContinuousMonoidHom K L c =
      globalNormResidueAbelianizationMonoidHom K L c := by
  rfl

theorem globalNormResidueAbelianizationMonoidHom_continuous :
    Continuous
      (globalNormResidueAbelianizationMonoidHom K L) :=
  (globalNormResidueAbelianizationContinuousMonoidHom K L).continuous.congr
    (fun c =>
      globalNormResidueAbelianizationContinuousMonoidHom_apply
        K L c)

end Reciprocity
end GlobalClassFieldTheory
end
end

