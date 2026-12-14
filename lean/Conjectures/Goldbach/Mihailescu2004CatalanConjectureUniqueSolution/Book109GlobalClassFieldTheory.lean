import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book102GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book103GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book104GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book105Classical
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicAbstractFixedFieldArtin
section
open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

noncomputable local instance
    cyclotomicAbstractFixedFieldArtin_separableClosureAlgebra :
    Algebra ℚ (SeparableClosure ℚ) :=
  DivisionRing.toRatAlgebra

noncomputable local instance
    cyclotomicAbstractFixedFieldArtin_cyclotomicZHatFieldAlgebra :
    Algebra ℚ rationalCyclotomicZHatField :=
  DivisionRing.toRatAlgebra

theorem rationalCyclotomicFieldInertia_le
    (H : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    (rationalCyclotomicDegreeData.fieldInertia H).toSubgroup ≤
      H.toSubgroup := by
  intro σ hσ
  exact hσ.1

theorem extensionSubgroup_rationalCyclotomicFieldInertia
    (H : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    CyclicCohomology.extensionSubgroup H
        (rationalCyclotomicDegreeData.fieldInertia H)
        (rationalCyclotomicFieldInertia_le H) =
      rationalCyclotomicDegreeData.fieldInertiaWithin H := by
  ext σ
  rw [
    mem_extensionSubgroup_iff,
    rationalCyclotomicDegreeData.mem_fieldInertiaWithin_iff,
    rationalCyclotomicDegreeData.mem_fieldInertia_iff]
  exact and_iff_right σ.2

noncomputable def abstractFixedFieldCyclotomicGalEquivZHat
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hI /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) ≃*
      Multiplicative ZHat := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let hnormal :
      (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI).Normal := by
    rw [extensionSubgroup_rationalCyclotomicFieldInertia]
    infer_instance
  let qField :
      H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            hI ≃*
        Gal(
          LocalClassFieldTheory.abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) hI /
          LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field) :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) H.field
      (rationalCyclotomicDegreeData.fieldInertia H.field)
      hI hnormal
  let qInertia :
      H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            hI ≃*
        H.field.toSubgroup ⧸
          rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
    QuotientGroup.quotientMulEquivOfEq
      (extensionSubgroup_rationalCyclotomicFieldInertia H.field)
  exact
    qField.symm.trans
      (qInertia.trans
        (rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
          (H.toFiniteResidueAbstractField
            rationalCyclotomicDegreeData)))

@[simp]
theorem abstractFixedFieldCyclotomicGalEquivZHat_extensionClass
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (σ : H.field.toSubgroup) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let hnormal :
        (CyclicCohomology.extensionSubgroup H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          hI).Normal := by
      rw [extensionSubgroup_rationalCyclotomicFieldInertia]
      infer_instance
    abstractFixedFieldCyclotomicGalEquivZHat H
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ) H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          hI hnormal
          (QuotientGroup.mk σ)) =
      rationalCyclotomicDegreeData.normalizedDegree
        (H.toFiniteResidueAbstractField
          rationalCyclotomicDegreeData) σ := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let hnormal :
      (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI).Normal := by
    rw [extensionSubgroup_rationalCyclotomicFieldInertia]
    infer_instance
  let qField :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) H.field
      (rationalCyclotomicDegreeData.fieldInertia H.field)
      hI hnormal
  change
    (rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField
        rationalCyclotomicDegreeData))
      (QuotientGroup.quotientMulEquivOfEq
        (extensionSubgroup_rationalCyclotomicFieldInertia H.field)
        (qField.symm (qField (QuotientGroup.mk σ)))) =
      rationalCyclotomicDegreeData.normalizedDegree
        (H.toFiniteResidueAbstractField
          rationalCyclotomicDegreeData) σ
  rw [qField.symm_apply_apply]
  rfl

@[simp]
theorem abstractFixedFieldCyclotomicGalEquivZHat_quotientClass
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (q :
      H.field.toSubgroup ⧸
        rationalCyclotomicDegreeData.fieldInertiaWithin H.field) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let hnormal :
        (CyclicCohomology.extensionSubgroup H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          hI).Normal := by
      rw [extensionSubgroup_rationalCyclotomicFieldInertia]
      infer_instance
    let qInertia :
        H.field.toSubgroup ⧸
            CyclicCohomology.extensionSubgroup H.field
              (rationalCyclotomicDegreeData.fieldInertia H.field)
              hI ≃*
          H.field.toSubgroup ⧸
            rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
      QuotientGroup.quotientMulEquivOfEq
        (extensionSubgroup_rationalCyclotomicFieldInertia H.field)
    abstractFixedFieldCyclotomicGalEquivZHat H
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ) H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          hI hnormal
          (qInertia.symm q)) =
      rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
        (H.toFiniteResidueAbstractField
          rationalCyclotomicDegreeData) q := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let hnormal :
      (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI).Normal := by
    rw [extensionSubgroup_rationalCyclotomicFieldInertia]
    infer_instance
  let qField :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) H.field
      (rationalCyclotomicDegreeData.fieldInertia H.field)
      hI hnormal
  let qInertia :
      H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            hI ≃*
        H.field.toSubgroup ⧸
          rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
    QuotientGroup.quotientMulEquivOfEq
      (extensionSubgroup_rationalCyclotomicFieldInertia H.field)
  change
    (rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField
        rationalCyclotomicDegreeData))
      (qInertia
        (qField.symm
          (qField (qInertia.symm q)))) =
      rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
        (H.toFiniteResidueAbstractField
          rationalCyclotomicDegreeData) q
  rw [qField.symm_apply_apply, qInertia.apply_symm_apply]

theorem abstractFixedFieldCyclotomic_isAbelianGalois
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    IsAbelianGalois
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let hnormal :
      (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI).Normal := by
    rw [extensionSubgroup_rationalCyclotomicFieldInertia]
    infer_instance
  let : IsGalois
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) :=
    LocalClassFieldTheory.abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) H.field
      (rationalCyclotomicDegreeData.fieldInertia H.field)
      hI hnormal
  let e :=
    abstractFixedFieldCyclotomicGalEquivZHat H
  exact
    { is_comm.comm := by
        intro σ τ
        apply e.injective
        simpa only [map_mul] using mul_comm (e σ) (e τ) }

noncomputable def
    rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    rationalCyclotomicZHatField →ₐ[ℚ]
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let J :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicDegreeData.fieldInertia H.field)
  have hTJ :
      rationalCyclotomicZHatField ≤ J := by
    change
      rationalCyclotomicZHatField ≤
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicDegreeData.fieldInertia H.field)
    rw [
      rationalCyclotomicDegreeData_fixedField_fieldInertia]
    exact le_sup_right
  exact IntermediateField.inclusion hTJ

noncomputable instance
    abstractFixedFieldCyclotomicCompositum_algebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    Algebra rationalCyclotomicZHatField
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) :=
  ((rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
    H).toRingHom).toAlgebra

noncomputable local instance cyclotomicCompositumExplicitSMul
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    SMul rationalCyclotomicZHatField
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) (rationalCyclotomicFieldInertia_le H.field)) :=
  (abstractFixedFieldCyclotomicCompositum_algebra H).toSMul

noncomputable local instance cyclotomicCompositumExplicitModule
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Module rationalCyclotomicZHatField
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) (rationalCyclotomicFieldInertia_le H.field)) :=
  by
  let : Algebra rationalCyclotomicZHatField _ := abstractFixedFieldCyclotomicCompositum_algebra H
  exact Algebra.toModule

instance abstractFixedFieldCyclotomicCompositum_scalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    IsScalarTower ℚ rationalCyclotomicZHatField
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) :=
  IsScalarTower.of_algebraMap_eq'
    ((rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
      H).comp_algebraMap).symm

instance abstractFixedFieldCyclotomicCompositum_baseScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    IsScalarTower ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  apply IsScalarTower.of_algebraMap_eq
  intro x
  apply Subtype.ext
  rfl

noncomputable def abstractFixedFieldCyclotomicRestriction
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hI /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) →*
      Gal(rationalCyclotomicZHatField / ℚ) := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  exact
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ rationalCyclotomicZHatField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI)

noncomputable local instance
    cyclotomicAbstractFixedFieldArtin_cyclotomicZHatFieldNormal :
    Normal ℚ rationalCyclotomicZHatField :=
  rationalCyclotomicZHatField_isNormal

@[simp]
theorem abstractFixedFieldCyclotomicRestriction_extensionClass
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (σ : H.field.toSubgroup) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let hnormal :
        (CyclicCohomology.extensionSubgroup H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          hI).Normal := by
      rw [extensionSubgroup_rationalCyclotomicFieldInertia]
      infer_instance
    abstractFixedFieldCyclotomicRestriction H
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ) H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          hI hnormal
          (QuotientGroup.mk σ)) =
      AlgEquiv.restrictNormalHom
        rationalCyclotomicZHatField σ.1 := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let hnormal :
      (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI).Normal := by
    rw [extensionSubgroup_rationalCyclotomicFieldInertia]
    infer_instance
  let τ :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) H.field
      (rationalCyclotomicDegreeData.fieldInertia H.field)
      hI hnormal
      (QuotientGroup.mk'
        (CyclicCohomology.extensionSubgroup H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field) hI)
        σ)
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hI
  have hrestrict :
      algebraMap rationalCyclotomicZHatField U
          ((abstractFixedFieldCyclotomicRestriction H τ) x) =
        τ (algebraMap rationalCyclotomicZHatField U x) := by
    change
      algebraMap rationalCyclotomicZHatField U
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ U τ)
            rationalCyclotomicZHatField) x) =
        (MulSemiringAction.toAlgEquiv ℚ U τ)
          (algebraMap rationalCyclotomicZHatField U x)
    exact
      AlgEquiv.restrictNormal_commutes
        (MulSemiringAction.toAlgEquiv ℚ U τ)
        rationalCyclotomicZHatField x
  have halgebraMap_eq_embedding
      (z : rationalCyclotomicZHatField) :
      algebraMap rationalCyclotomicZHatField U z =
        (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
          H z : U) := by
    rfl
  have hembedding_coe
      (z : rationalCyclotomicZHatField) :
      (((rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
          H z : U) : SeparableClosure ℚ)) =
        (z : SeparableClosure ℚ) := by
    rfl
  have halgebraMap_coe
      (z : rationalCyclotomicZHatField) :
      ((algebraMap rationalCyclotomicZHatField U z : U) :
          SeparableClosure ℚ) =
        (z : SeparableClosure ℚ) := by
    rw [halgebraMap_eq_embedding]
    exact hembedding_coe z
  have hambient :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
        ℚ (SeparableClosure ℚ) H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI hnormal σ
        (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
          H x)
  calc
    (((abstractFixedFieldCyclotomicRestriction H τ) x :
        rationalCyclotomicZHatField) :
        SeparableClosure ℚ) =
        ((τ
          (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
            H x) :
          LocalClassFieldTheory.abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) hI) :
          SeparableClosure ℚ) := by
      calc
        (((abstractFixedFieldCyclotomicRestriction H τ) x :
            rationalCyclotomicZHatField) : SeparableClosure ℚ) =
            ((algebraMap rationalCyclotomicZHatField U
              ((abstractFixedFieldCyclotomicRestriction H τ) x) : U) :
              SeparableClosure ℚ) :=
          (halgebraMap_coe
            ((abstractFixedFieldCyclotomicRestriction H τ) x)).symm
        _ = ((τ (algebraMap rationalCyclotomicZHatField U x) : U) :
            SeparableClosure ℚ) :=
          congrArg (fun y : U => (y : SeparableClosure ℚ)) hrestrict
        _ = ((τ
            (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
              H x) : U) : SeparableClosure ℚ) := by
          rw [halgebraMap_eq_embedding]
    _ = σ.1 (x : SeparableClosure ℚ) := by
      calc
        ((τ
            (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
              H x) : U) : SeparableClosure ℚ) =
            σ.1
              ((rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
                H x : U) : SeparableClosure ℚ) := by
          simpa only [τ, U] using hambient.symm
        _ = σ.1 (x : SeparableClosure ℚ) := by
          rw [hembedding_coe]
    _ =
        (((AlgEquiv.restrictNormalHom
          rationalCyclotomicZHatField σ.1) x :
          rationalCyclotomicZHatField) :
          SeparableClosure ℚ) := by
      exact
        (AlgEquiv.restrictNormal_commutes
          σ.1 rationalCyclotomicZHatField x).symm

theorem
    abstractFixedFieldCyclotomicRestriction_coordinate
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (τ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    Multiplicative.toAdd
        (rationalCyclotomicZHatFieldGalEquivZHat
          (abstractFixedFieldCyclotomicRestriction H τ)) =
      (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
        Multiplicative.toAdd
          (abstractFixedFieldCyclotomicGalEquivZHat H τ) := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let hnormal :
      (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI).Normal := by
    rw [extensionSubgroup_rationalCyclotomicFieldInertia]
    infer_instance
  let qField :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) H.field
      (rationalCyclotomicDegreeData.fieldInertia H.field)
      hI hnormal
  obtain ⟨q, rfl⟩ := qField.surjective τ
  refine Quotient.inductionOn' q ?_
  intro σ
  rw [
    abstractFixedFieldCyclotomicRestriction_extensionClass,
    abstractFixedFieldCyclotomicGalEquivZHat_extensionClass]
  exact
    (rationalCyclotomicDegreeData.residueDegree_nsmul_normalizedDegree
        (H.toFiniteResidueAbstractField
          rationalCyclotomicDegreeData) σ).symm

def abstractFixedFieldCyclotomicFiniteCompositum
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field ⊔
    IntermediateField.lift E.toIntermediateField

noncomputable instance
    abstractFixedFieldCyclotomicFiniteCompositum_finiteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    FiniteDimensional ℚ
      (abstractFixedFieldCyclotomicFiniteCompositum H E) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : FiniteDimensional ℚ
      (IntermediateField.lift E.toIntermediateField) :=
    ((IntermediateField.liftAlgEquiv
      E.toIntermediateField).toLinearEquiv).finiteDimensional
  exact IntermediateField.finiteDimensional_sup
    F (IntermediateField.lift E.toIntermediateField)

noncomputable instance
    abstractFixedFieldCyclotomicFiniteCompositum_numberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField
      (abstractFixedFieldCyclotomicFiniteCompositum H E) :=
  NumberField.of_module_finite ℚ
    (abstractFixedFieldCyclotomicFiniteCompositum H E)

noncomputable def
    abstractFixedFieldCyclotomicFiniteCompositumBaseEmbedding
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field →ₐ[ℚ]
      abstractFixedFieldCyclotomicFiniteCompositum H E :=
  IntermediateField.inclusion
    (show
      LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field ≤
        abstractFixedFieldCyclotomicFiniteCompositum H E from
      le_sup_left)

noncomputable local instance
    abstractFixedFieldCyclotomic_numberField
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

noncomputable def
    abstractFixedFieldCyclotomicFiniteCompositumLayerEmbedding
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    E →ₐ[ℚ]
      abstractFixedFieldCyclotomicFiniteCompositum H E :=
  (IntermediateField.inclusion
      (show
        IntermediateField.lift E.toIntermediateField ≤
          abstractFixedFieldCyclotomicFiniteCompositum H E from
        le_sup_right)).comp
    (IntermediateField.liftAlgEquiv E.toIntermediateField).toAlgHom

noncomputable instance
    abstractFixedFieldCyclotomicFiniteCompositum_baseAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteCompositum H E) :=
  RingHom.toAlgebra
    (AlgHom.toRingHom
      (abstractFixedFieldCyclotomicFiniteCompositumBaseEmbedding H E))

noncomputable instance
    abstractFixedFieldCyclotomicFiniteCompositum_layerAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra E
      (abstractFixedFieldCyclotomicFiniteCompositum H E) :=
  RingHom.toAlgebra
    (AlgHom.toRingHom
      (abstractFixedFieldCyclotomicFiniteCompositumLayerEmbedding H E))

noncomputable instance
    abstractFixedFieldCyclotomicFiniteCompositum_layerSMul
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    SMul E
      (abstractFixedFieldCyclotomicFiniteCompositum H E) :=
  Algebra.toSMul
    (self :=
      abstractFixedFieldCyclotomicFiniteCompositum_layerAlgebra H E)

instance
    abstractFixedFieldCyclotomicFiniteCompositum_baseScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteCompositum H E) :=
  IsScalarTower.of_algebraMap_eq'
    (AlgHom.comp_algebraMap
      (abstractFixedFieldCyclotomicFiniteCompositumBaseEmbedding H E)).symm

instance
    abstractFixedFieldCyclotomicFiniteCompositum_layerScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ E
      (abstractFixedFieldCyclotomicFiniteCompositum H E) :=
  IsScalarTower.of_algebraMap_eq'
    (AlgHom.comp_algebraMap
      (abstractFixedFieldCyclotomicFiniteCompositumLayerEmbedding H E)).symm

noncomputable def
    abstractFixedFieldCyclotomicFiniteCompositumInclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    abstractFixedFieldCyclotomicFiniteCompositum H E →ₐ[ℚ]
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let J :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicDegreeData.fieldInertia H.field)
  have hle :
      abstractFixedFieldCyclotomicFiniteCompositum H E ≤ J := by
    dsimp only [J]
    rw [
      rationalCyclotomicDegreeData_fixedField_fieldInertia H.field]
    exact
      sup_le_sup le_rfl
        (IntermediateField.lift_le E.toIntermediateField)
  exact IntermediateField.inclusion hle

noncomputable def
    abstractFixedFieldCyclotomicFiniteCompositumInclusionOverBase
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    abstractFixedFieldCyclotomicFiniteCompositum H E →ₐ[
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field]
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI := by
  let f :=
    abstractFixedFieldCyclotomicFiniteCompositumInclusion H E
  exact
    { f.toRingHom with
      commutes' := by
        intro x
        rfl }

noncomputable def abstractFixedFieldCyclotomicFiniteLayer
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    IntermediateField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) :=
  (abstractFixedFieldCyclotomicFiniteCompositumInclusionOverBase H E).fieldRange

noncomputable instance
    abstractFixedFieldCyclotomicFiniteLayer_baseAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E) :=
  (abstractFixedFieldCyclotomicFiniteLayer H E).algebra'

noncomputable instance
    abstractFixedFieldCyclotomicFiniteLayer_baseSMul
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    SMul
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E) :=
  Algebra.toSMul
    (self := abstractFixedFieldCyclotomicFiniteLayer_baseAlgebra H E)

noncomputable instance
    abstractFixedFieldCyclotomicFiniteLayer_baseModule
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Module
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E) :=
  @Algebra.toModule
    (LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field)
    (abstractFixedFieldCyclotomicFiniteLayer H E)
    _ _
    (abstractFixedFieldCyclotomicFiniteLayer_baseAlgebra H E)

noncomputable def
    abstractFixedFieldCyclotomicFiniteCompositumEquivFiniteLayer
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    abstractFixedFieldCyclotomicFiniteCompositum H E ≃ₐ[
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field]
      abstractFixedFieldCyclotomicFiniteLayer H E :=
  AlgHom.equivFieldRange
    (abstractFixedFieldCyclotomicFiniteCompositumInclusionOverBase H E)

noncomputable instance
    abstractFixedFieldCyclotomicFiniteLayer_finiteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    FiniteDimensional
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E) :=
  (abstractFixedFieldCyclotomicFiniteCompositumEquivFiniteLayer
    H E).toLinearEquiv.finiteDimensional

noncomputable instance
    abstractFixedFieldCyclotomicFiniteLayer_numberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField
      (abstractFixedFieldCyclotomicFiniteLayer H E) :=
  NumberField.of_module_finite
    (LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field)
    (abstractFixedFieldCyclotomicFiniteLayer H E)

noncomputable instance
    abstractFixedFieldCyclotomicFiniteLayer_isAbelianGalois
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsAbelianGalois
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E) := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let : IsAbelianGalois
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) :=
    abstractFixedFieldCyclotomic_isAbelianGalois H
  exact
    IsAbelianGalois.of_algHom
      ((abstractFixedFieldCyclotomicFiniteCompositumInclusionOverBase
          H E).comp
        (AlgEquiv.toAlgHom
          (AlgEquiv.symm
            (abstractFixedFieldCyclotomicFiniteCompositumEquivFiniteLayer
              H E))))

instance
    abstractFixedFieldCyclotomicFiniteLayer_baseScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E) := by
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  apply IsScalarTower.of_algebraMap_eq
  intro x
  apply Subtype.ext
  change
    algebraMap ℚ
        (LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hI) x =
      algebraMap
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)
        (LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hI)
        (algebraMap ℚ
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field) x)
  exact
    IsScalarTower.algebraMap_apply
      ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) x

noncomputable def
    abstractFixedFieldCyclotomicFiniteLayerEmbedding
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    E →ₐ[ℚ]
      abstractFixedFieldCyclotomicFiniteLayer H E := by
  exact
    (AlgEquiv.toAlgHom
      (AlgEquiv.restrictScalars ℚ
        (abstractFixedFieldCyclotomicFiniteCompositumEquivFiniteLayer
          H E))).comp
      (abstractFixedFieldCyclotomicFiniteCompositumLayerEmbedding H E)

noncomputable instance
    abstractFixedFieldCyclotomicFiniteLayer_layerAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra E
      (abstractFixedFieldCyclotomicFiniteLayer H E) :=
  RingHom.toAlgebra
    (AlgHom.toRingHom
      (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E))

noncomputable instance
    abstractFixedFieldCyclotomicFiniteLayer_layerSMul
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    SMul E
      (abstractFixedFieldCyclotomicFiniteLayer H E) :=
  Algebra.toSMul
    (self := abstractFixedFieldCyclotomicFiniteLayer_layerAlgebra H E)

instance
    abstractFixedFieldCyclotomicFiniteLayer_layerScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ E
      (abstractFixedFieldCyclotomicFiniteLayer H E) :=
  IsScalarTower.of_algebraMap_eq'
    (AlgHom.comp_algebraMap
      (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E)).symm

noncomputable abbrev
    abstractFixedFieldCyclotomicFiniteGaloisLayer
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    FiniteGaloisIntermediateField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)) where
  toIntermediateField :=
    abstractFixedFieldCyclotomicFiniteLayer H E
  finiteDimensional :=
    abstractFixedFieldCyclotomicFiniteLayer_finiteDimensional H E
  isGalois :=
    (abstractFixedFieldCyclotomicFiniteLayer_isAbelianGalois H E).toIsGalois

theorem abstractFixedFieldCyclotomicFiniteLayer_baseAlgebra_eq_algebra'
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    abstractFixedFieldCyclotomicFiniteLayer_baseAlgebra H E =
      (abstractFixedFieldCyclotomicFiniteGaloisLayer H E).algebra' := by
  apply Algebra.algebra_ext
  intro x
  apply Subtype.ext
  rfl

instance
    abstractFixedFieldCyclotomicFiniteGaloisLayer_scalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteGaloisLayer H E).toIntermediateField
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)) := by
  let i :
      (abstractFixedFieldCyclotomicFiniteGaloisLayer
          H E).toIntermediateField →ₐ[
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field]
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) :=
    { (abstractFixedFieldCyclotomicFiniteGaloisLayer
          H E).toIntermediateField.val.toRingHom with
      commutes' := by
        intro x
        rfl }
  exact
    IsScalarTower.of_algebraMap_eq'
      (AlgHom.comp_algebraMap i).symm

public noncomputable def
    abstractFixedFieldCyclotomicFiniteLayerInclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    abstractFixedFieldCyclotomicFiniteLayer H E →ₐ[
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field]
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field) :=
  IntermediateField.val
    (abstractFixedFieldCyclotomicFiniteLayer H E)

public theorem
    abstractFixedFieldCyclotomicFiniteLayerEmbedding_inclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (z : E) :
    abstractFixedFieldCyclotomicFiniteLayerInclusion H E
        (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E z) =
      rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum H
        (z : rationalCyclotomicZHatField) := by
  exact Subtype.ext rfl

public theorem
    restrictNormalHom_abstractFixedFieldCyclotomicRestriction_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    [Normal ℚ E]
    (σ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))
    (z : E) :
    ((AlgEquiv.restrictNormalHom E
      (abstractFixedFieldCyclotomicRestriction H σ)) z :
        rationalCyclotomicZHatField) =
      (abstractFixedFieldCyclotomicRestriction H σ)
        (z : rationalCyclotomicZHatField) := by
  exact
    AlgEquiv.restrictNormal_commutes
      (abstractFixedFieldCyclotomicRestriction H σ) E z

public theorem
    abstractFixedFieldCyclotomicRestriction_embedding_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (σ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))
    (z : rationalCyclotomicZHatField) :
    rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum H
        (abstractFixedFieldCyclotomicRestriction H σ z) =
      σ
        (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
          H z) := by
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  exact
    AlgEquiv.restrictNormal_commutes
      (MulSemiringAction.toAlgEquiv ℚ U σ)
      rationalCyclotomicZHatField z

public theorem
    restrictNormalHom_abstractFixedFieldCyclotomicFiniteLayer_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    [Normal
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E)]
    (σ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))
    (z : abstractFixedFieldCyclotomicFiniteLayer H E) :
    abstractFixedFieldCyclotomicFiniteLayerInclusion H E
        (AlgEquiv.restrictNormalHom
          (abstractFixedFieldCyclotomicFiniteLayer H E) σ z) =
      σ (abstractFixedFieldCyclotomicFiniteLayerInclusion H E z) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let P : IntermediateField F U :=
    abstractFixedFieldCyclotomicFiniteLayer H E
  exact
    AlgEquiv.restrictNormal_commutes
      (MulSemiringAction.toAlgEquiv F U σ) P z

public theorem
    abstractFixedFieldCyclotomicFiniteLayerEmbedding_restrict_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    [Normal ℚ E]
    [Normal
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E)]
    (σ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))
    (z : E) :
    abstractFixedFieldCyclotomicFiniteLayerEmbedding H E
        (IntermediateField.restrictRestrictAlgEquivMapHom
          ℚ E
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field)
          (abstractFixedFieldCyclotomicFiniteLayer H E)
          (AlgEquiv.restrictNormalHom
            (abstractFixedFieldCyclotomicFiniteLayer H E) σ) z) =
      (AlgEquiv.restrictNormalHom
        (abstractFixedFieldCyclotomicFiniteLayer H E) σ)
        (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E z) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let P : IntermediateField F U :=
    abstractFixedFieldCyclotomicFiniteLayer H E
  exact
    AlgEquiv.restrictNormal_commutes
      (MulSemiringAction.toAlgEquiv ℚ P
        (AlgEquiv.restrictNormalHom P σ)) E z

public theorem
    restrictNormalHom_abstractFixedFieldCyclotomicRestriction_left_embedded
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    [Normal ℚ E]
    (σ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))
    (x : E) :
    abstractFixedFieldCyclotomicFiniteLayerInclusion H E
        (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E
          (AlgEquiv.restrictNormalHom E
            (abstractFixedFieldCyclotomicRestriction H σ) x)) =
      σ
        (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum H
          (x : rationalCyclotomicZHatField)) := by
  calc
    abstractFixedFieldCyclotomicFiniteLayerInclusion H E
          (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E
            (AlgEquiv.restrictNormalHom E
              (abstractFixedFieldCyclotomicRestriction H σ) x)) =
        rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum H
          (((AlgEquiv.restrictNormalHom E
            (abstractFixedFieldCyclotomicRestriction H σ) x) :
              rationalCyclotomicZHatField)) :=
      abstractFixedFieldCyclotomicFiniteLayerEmbedding_inclusion H E _
    _ = rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum H
          (abstractFixedFieldCyclotomicRestriction H σ
            (x : rationalCyclotomicZHatField)) :=
      congrArg
        (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum H)
        (restrictNormalHom_abstractFixedFieldCyclotomicRestriction_apply
          H E σ x)
    _ = σ
          (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
            H (x : rationalCyclotomicZHatField)) :=
      abstractFixedFieldCyclotomicRestriction_embedding_apply
        H σ (x : rationalCyclotomicZHatField)

public theorem
    restrictNormalHom_abstractFixedFieldCyclotomicRestriction_right_embedded
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    [Normal ℚ E]
    [Normal
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E)]
    (σ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))
    (x : E) :
    abstractFixedFieldCyclotomicFiniteLayerInclusion H E
        (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E
          (IntermediateField.restrictRestrictAlgEquivMapHom
            ℚ E
            (LocalClassFieldTheory.abstractFixedField
              ℚ (SeparableClosure ℚ) H.field)
            (abstractFixedFieldCyclotomicFiniteLayer H E)
            (AlgEquiv.restrictNormalHom
              (abstractFixedFieldCyclotomicFiniteLayer H E) σ) x)) =
      σ
        (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum H
          (x : rationalCyclotomicZHatField)) := by
  calc
    abstractFixedFieldCyclotomicFiniteLayerInclusion H E
          (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E
            (IntermediateField.restrictRestrictAlgEquivMapHom
              ℚ E
              (LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H.field)
              (abstractFixedFieldCyclotomicFiniteLayer H E)
              (AlgEquiv.restrictNormalHom
                (abstractFixedFieldCyclotomicFiniteLayer H E) σ) x)) =
        abstractFixedFieldCyclotomicFiniteLayerInclusion H E
          ((AlgEquiv.restrictNormalHom
            (abstractFixedFieldCyclotomicFiniteLayer H E) σ)
            (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E x)) :=
      congrArg
        (abstractFixedFieldCyclotomicFiniteLayerInclusion H E)
        (abstractFixedFieldCyclotomicFiniteLayerEmbedding_restrict_apply
          H E σ x)
    _ = σ
          (abstractFixedFieldCyclotomicFiniteLayerInclusion H E
            (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E x)) :=
      restrictNormalHom_abstractFixedFieldCyclotomicFiniteLayer_apply
        H E σ (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E x)
    _ = σ
          (rationalCyclotomicZHatFieldEmbeddingInAbstractFixedFieldCompositum
            H (x : rationalCyclotomicZHatField)) :=
      congrArg σ
        (abstractFixedFieldCyclotomicFiniteLayerEmbedding_inclusion H E x)

public theorem
    restrictNormalHom_abstractFixedFieldCyclotomicRestriction_pointwise
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    [Normal ℚ E]
    [Normal
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (abstractFixedFieldCyclotomicFiniteLayer H E)]
    (σ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))
    (x : E) :
    AlgEquiv.restrictNormalHom E
        (abstractFixedFieldCyclotomicRestriction H σ) x =
      IntermediateField.restrictRestrictAlgEquivMapHom
          ℚ E
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field)
          (abstractFixedFieldCyclotomicFiniteLayer H E)
        (AlgEquiv.restrictNormalHom
          (abstractFixedFieldCyclotomicFiniteLayer H E) σ) x := by
  apply
    (abstractFixedFieldCyclotomicFiniteLayerEmbedding H E).injective
  apply
    (abstractFixedFieldCyclotomicFiniteLayerInclusion H E).injective
  exact
    (restrictNormalHom_abstractFixedFieldCyclotomicRestriction_left_embedded
      H E σ x).trans
      (restrictNormalHom_abstractFixedFieldCyclotomicRestriction_right_embedded
        H E σ x).symm

theorem
    restrictNormalHom_abstractFixedFieldCyclotomicRestriction
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (σ :
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    letI : Normal ℚ E := E.isGalois.to_normal
    AlgEquiv.restrictNormalHom E
        (abstractFixedFieldCyclotomicRestriction H σ) =
      IntermediateField.restrictRestrictAlgEquivMapHom
          ℚ E
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field)
          (abstractFixedFieldCyclotomicFiniteLayer H E)
        (AlgEquiv.restrictNormalHom
          (abstractFixedFieldCyclotomicFiniteGaloisLayer H E)
          σ) := by
  let : Normal ℚ E := E.isGalois.to_normal
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let T := rationalCyclotomicZHatField
  let P : IntermediateField F U :=
    abstractFixedFieldCyclotomicFiniteLayer H E
  let : Algebra T U :=
    abstractFixedFieldCyclotomicCompositum_algebra H
  let : IsScalarTower ℚ T U :=
    abstractFixedFieldCyclotomicCompositum_scalarTower H
  let : Algebra E P :=
    abstractFixedFieldCyclotomicFiniteLayer_layerAlgebra H E
  let : IsScalarTower ℚ E P :=
    abstractFixedFieldCyclotomicFiniteLayer_layerScalarTower H E
  let : IsAbelianGalois F P := by
    change IsAbelianGalois F
      (abstractFixedFieldCyclotomicFiniteLayer H E)
    exact
      abstractFixedFieldCyclotomicFiniteLayer_isAbelianGalois H E
  let : Normal F P := IsGalois.to_normal
  apply AlgEquiv.ext
  intro x
  exact
    restrictNormalHom_abstractFixedFieldCyclotomicRestriction_pointwise
      H E σ x

section FiniteCoordinateHelpers

public theorem cyclotomicAbstractFixedFieldArtin_eqTransThree
    {α : Type} {a b c d : α}
    (hab : a = b) (hbc : b = c) (hcd : c = d) :
    a = d :=
  hab.trans (hbc.trans hcd)

public abbrev cyclotomicAbstractFixedFieldArtinCoordinateBase
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :=
  LocalClassFieldTheory.abstractFixedField
    ℚ (SeparableClosure ℚ) H.field

public abbrev cyclotomicAbstractFixedFieldArtinCoordinateRelative
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :=
  LocalClassFieldTheory.abstractRelativeFixedField
    ℚ (SeparableClosure ℚ)
    (rationalCyclotomicFieldInertia_le H.field)

public abbrev cyclotomicAbstractFixedFieldArtinCoordinateLayer
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IntermediateField
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) :=
  abstractFixedFieldCyclotomicFiniteLayer H E

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateBaseAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Algebra ℚ
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H) :=
  (cyclotomicAbstractFixedFieldArtinCoordinateBase H).algebra'

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateBaseFiniteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    FiniteDimensional ℚ
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H) :=
  LocalClassFieldTheory.abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) H.field H.finite

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateBaseNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H) :=
  NumberField.of_module_finite ℚ
    (cyclotomicAbstractFixedFieldArtinCoordinateBase H)

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateBaseSeparableAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Algebra
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (SeparableClosure ℚ) :=
  IntermediateField.toAlgebra
    (cyclotomicAbstractFixedFieldArtinCoordinateBase H)

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateRelativeAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Algebra
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) :=
  (cyclotomicAbstractFixedFieldArtinCoordinateRelative H).algebra'

local instance
    cyclotomicAbstractFixedFieldArtinCoordinateRelativeScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    IsScalarTower ℚ
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) :=
  abstractFixedFieldCyclotomicCompositum_baseScalarTower H

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateRelativeIsAbelianGalois
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    IsAbelianGalois
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) :=
  abstractFixedFieldCyclotomic_isAbelianGalois H

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateAlgebra
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra ℚ E :=
  E.toIntermediateField.algebra'

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateNumberField
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField E :=
  NumberField.of_module_finite ℚ E

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateIsAbelianGalois
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsAbelianGalois ℚ E :=
  IsAbelianGalois.of_algHom E.toIntermediateField.val

local instance
    cyclotomicAbstractFixedFieldArtinCoordinateNormal
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Normal ℚ E :=
  E.isGalois.to_normal

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E) :=
  (abstractFixedFieldCyclotomicFiniteGaloisLayer H E).algebra'

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerRatAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra ℚ
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E) :=
  DivisionRing.toRatAlgebra

local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E) := by
  let hI := rationalCyclotomicFieldInertia_le H.field
  apply IsScalarTower.of_algebraMap_eq
  intro x
  apply Subtype.ext
  change
    algebraMap ℚ
        (LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hI) x =
      algebraMap
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)
        (LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hI)
        (algebraMap ℚ
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field) x)
  exact
    IsScalarTower.algebraMap_apply
      ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI) x

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField
      (abstractFixedFieldCyclotomicFiniteGaloisLayer H E) :=
  abstractFixedFieldCyclotomicFiniteLayer_numberField H E

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra E
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E) :=
  abstractFixedFieldCyclotomicFiniteLayer_layerAlgebra H E

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerSMul
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    SMul E
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E) :=
  abstractFixedFieldCyclotomicFiniteLayer_layerSMul H E

local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ E
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E) :=
  abstractFixedFieldCyclotomicFiniteLayer_layerScalarTower H E

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerRelativeAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) :=
  IntermediateField.toAlgebra
    (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E)

local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerRelativeScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) :=
  abstractFixedFieldCyclotomicFiniteGaloisLayer_scalarTower H E

noncomputable local instance
    cyclotomicAbstractFixedFieldArtinCoordinateLayerIsAbelianGalois
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsAbelianGalois
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayer H E) :=
  abstractFixedFieldCyclotomicFiniteLayer_isAbelianGalois H E

public noncomputable def
    cyclotomicAbstractFixedFieldArtinAbstractEndpoint
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)) :
    Gal(rationalCyclotomicZHatField / ℚ) :=
  abstractFixedFieldCyclotomicRestriction H
    (infiniteGlobalArtinMonoidHom
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) a)

public noncomputable def
    cyclotomicAbstractFixedFieldArtinRationalEndpoint
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)) :
    Gal(rationalCyclotomicZHatField / ℚ) :=
  rationalCyclotomicZHatGlobalArtin
    (IdeleGroup.norm ℚ
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H) a)

public noncomputable def cyclotomicAbstractFixedFieldArtinCoordinateMapData
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    {f : Gal(abstractFixedFieldCyclotomicFiniteGaloisLayer H E /
        cyclotomicAbstractFixedFieldArtinCoordinateBase H) →*
        Gal(E / ℚ) //
      f.comp
          (@globalArtinMonoidHomOfNumberField
            (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
            (abstractFixedFieldCyclotomicFiniteGaloisLayer H E)
            (inferInstance : Field
              (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
            (cyclotomicAbstractFixedFieldArtinCoordinateBaseNumberField H)
            (inferInstance : Field
              (abstractFixedFieldCyclotomicFiniteGaloisLayer H E))
            (cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseAlgebra H E)
            (cyclotomicAbstractFixedFieldArtinCoordinateLayerIsAbelianGalois H E)
            (cyclotomicAbstractFixedFieldArtinCoordinateLayerNumberField H E)) =
        (globalArtinMonoidHom (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ
            (cyclotomicAbstractFixedFieldArtinCoordinateBase H))} := by
  have hnat :=
    @globalArtinMonoidHomOfNumberField_norm_restriction
      ℚ E
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (abstractFixedFieldCyclotomicFiniteGaloisLayer H E)
      inferInstance inferInstance
      inferInstance
      (cyclotomicAbstractFixedFieldArtinCoordinateNumberField E)
      (cyclotomicAbstractFixedFieldArtinCoordinateAlgebra E)
      (cyclotomicAbstractFixedFieldArtinCoordinateIsAbelianGalois E)
      inferInstance
      (cyclotomicAbstractFixedFieldArtinCoordinateBaseNumberField H)
      inferInstance
      (cyclotomicAbstractFixedFieldArtinCoordinateBaseAlgebra H)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseAlgebra H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerRatAlgebra H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseScalarTower H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerAlgebra H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerScalarTower H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerIsAbelianGalois H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerNumberField H E)
  exact
    ⟨(@AlgEquiv.restrictNormalHom
          ℚ inferInstance
          (abstractFixedFieldCyclotomicFiniteGaloisLayer H E)
          inferInstance
          (cyclotomicAbstractFixedFieldArtinCoordinateLayerRatAlgebra H E)
          E inferInstance
          (cyclotomicAbstractFixedFieldArtinCoordinateAlgebra E)
          (cyclotomicAbstractFixedFieldArtinCoordinateLayerAlgebra H E)
          (cyclotomicAbstractFixedFieldArtinCoordinateLayerScalarTower H E)
          (cyclotomicAbstractFixedFieldArtinCoordinateNormal E)).comp
        (@AlgEquiv.restrictScalarsHom
          ℚ
          (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
          (abstractFixedFieldCyclotomicFiniteGaloisLayer H E)
          inferInstance inferInstance inferInstance
          (cyclotomicAbstractFixedFieldArtinCoordinateBaseAlgebra H)
          (cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseAlgebra H E)
          (cyclotomicAbstractFixedFieldArtinCoordinateLayerRatAlgebra H E)
          (cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseScalarTower H E)),
      hnat⟩

public noncomputable def cyclotomicAbstractFixedFieldArtinCoordinateMap
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Gal(abstractFixedFieldCyclotomicFiniteGaloisLayer H E /
        cyclotomicAbstractFixedFieldArtinCoordinateBase H) →*
      Gal(E / ℚ) :=
  (cyclotomicAbstractFixedFieldArtinCoordinateMapData H E).1

public theorem cyclotomicAbstractFixedFieldArtinCoordinateMap_naturality
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    (cyclotomicAbstractFixedFieldArtinCoordinateMap H E).comp
        (globalArtinMonoidHom
          (K := cyclotomicAbstractFixedFieldArtinCoordinateBase H)
          (L := abstractFixedFieldCyclotomicFiniteGaloisLayer H E)) =
      (globalArtinMonoidHom (K := ℚ) (L := E)).comp
        (IdeleGroup.norm ℚ
          (cyclotomicAbstractFixedFieldArtinCoordinateBase H)) :=
  (cyclotomicAbstractFixedFieldArtinCoordinateMapData H E).2

public theorem cyclotomicAbstractFixedFieldArtinCoordinateMap_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (σ : Gal(abstractFixedFieldCyclotomicFiniteGaloisLayer H E /
      cyclotomicAbstractFixedFieldArtinCoordinateBase H)) :
    cyclotomicAbstractFixedFieldArtinCoordinateMap H E σ =
      @IntermediateField.restrictRestrictAlgEquivMapHom
        ℚ E
        (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
        (abstractFixedFieldCyclotomicFiniteGaloisLayer H E)
        inferInstance inferInstance inferInstance inferInstance
        (cyclotomicAbstractFixedFieldArtinCoordinateAlgebra E)
        (cyclotomicAbstractFixedFieldArtinCoordinateBaseAlgebra H)
        (cyclotomicAbstractFixedFieldArtinCoordinateLayerRatAlgebra H E)
        (cyclotomicAbstractFixedFieldArtinCoordinateLayerAlgebra H E)
        (cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseAlgebra H E)
        (cyclotomicAbstractFixedFieldArtinCoordinateLayerScalarTower H E)
        (cyclotomicAbstractFixedFieldArtinCoordinateLayerBaseScalarTower H E)
        (cyclotomicAbstractFixedFieldArtinCoordinateNormal E) σ :=
  rfl

public noncomputable def
    cyclotomicAbstractFixedFieldArtinCoordinateBridgeData
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :=
    @compRestrictNormalHomInfiniteGlobalArtinRationalCyclotomicDataOfNumberField
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelative H)
      (inferInstance : Field
        (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
      (cyclotomicAbstractFixedFieldArtinCoordinateBaseNumberField H)
      (inferInstance : Field
        (cyclotomicAbstractFixedFieldArtinCoordinateRelative H))
      (cyclotomicAbstractFixedFieldArtinCoordinateRelativeAlgebra H)
      (cyclotomicAbstractFixedFieldArtinCoordinateRelativeIsAbelianGalois H)
      a
      (abstractFixedFieldCyclotomicFiniteGaloisLayer H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerNumberField H E)
      E
      (cyclotomicAbstractFixedFieldArtinCoordinateNumberField E)
      (cyclotomicAbstractFixedFieldArtinCoordinateIsAbelianGalois E)
      (cyclotomicAbstractFixedFieldArtinCoordinateMap H E)
      (cyclotomicAbstractFixedFieldArtinCoordinateMap_naturality H E)

public noncomputable def
    cyclotomicAbstractFixedFieldArtinAbstractCoordinate
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Gal(E / ℚ) :=
  AlgEquiv.restrictNormalHom E
    (cyclotomicAbstractFixedFieldArtinAbstractEndpoint H a)

public noncomputable def
    cyclotomicAbstractFixedFieldArtinRestrictedLayerCoordinate
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Gal(E / ℚ) :=
  (cyclotomicAbstractFixedFieldArtinCoordinateBridgeData H a E).1.1

public noncomputable def
    cyclotomicAbstractFixedFieldArtinFiniteCoordinate
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Gal(E / ℚ) :=
  (cyclotomicAbstractFixedFieldArtinCoordinateBridgeData H a E).1.2.1

public noncomputable def
    cyclotomicAbstractFixedFieldArtinRationalCoordinate
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Gal(E / ℚ) :=
  (cyclotomicAbstractFixedFieldArtinCoordinateBridgeData H a E).1.2.1

public theorem
    cyclotomicAbstractFixedFieldArtinCoordinateNaturality
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    cyclotomicAbstractFixedFieldArtinFiniteCoordinate H a E =
      cyclotomicAbstractFixedFieldArtinRationalCoordinate H a E := by
  rfl

public noncomputable def
    cyclotomicAbstractFixedFieldArtinRationalEndpointCoordinate
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Gal(E / ℚ) :=
  (cyclotomicAbstractFixedFieldArtinCoordinateBridgeData H a E).1.2.2

public theorem
    cyclotomicAbstractFixedFieldArtinCoordinateRestriction
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    cyclotomicAbstractFixedFieldArtinAbstractCoordinate H a E =
      cyclotomicAbstractFixedFieldArtinRestrictedLayerCoordinate H a E := by
  calc
    cyclotomicAbstractFixedFieldArtinAbstractCoordinate H a E =
        AlgEquiv.restrictNormalHom E
          (cyclotomicAbstractFixedFieldArtinAbstractEndpoint H a) := rfl
    _ = cyclotomicAbstractFixedFieldArtinCoordinateMap H E
          (AlgEquiv.restrictNormalHom
            (abstractFixedFieldCyclotomicFiniteGaloisLayer H E)
            (infiniteGlobalArtinMonoidHom
              (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
              (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) a)) :=
      (restrictNormalHom_abstractFixedFieldCyclotomicRestriction
          H E
            (infiniteGlobalArtinMonoidHom
              (cyclotomicAbstractFixedFieldArtinCoordinateBase H)
              (cyclotomicAbstractFixedFieldArtinCoordinateRelative H) a)).trans
        (cyclotomicAbstractFixedFieldArtinCoordinateMap_apply H E _).symm
    _ = cyclotomicAbstractFixedFieldArtinRestrictedLayerCoordinate H a E := rfl

public theorem
    cyclotomicAbstractFixedFieldArtinCoordinateLayerProjection
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    cyclotomicAbstractFixedFieldArtinRestrictedLayerCoordinate H a E =
      cyclotomicAbstractFixedFieldArtinFiniteCoordinate H a E :=
  (cyclotomicAbstractFixedFieldArtinCoordinateBridgeData H a E).2.1

public theorem
    cyclotomicAbstractFixedFieldArtinCoordinateRationalProjection
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    cyclotomicAbstractFixedFieldArtinRationalEndpointCoordinate H a E =
      cyclotomicAbstractFixedFieldArtinFiniteCoordinate H a E := by
  exact
    (cyclotomicAbstractFixedFieldArtinCoordinateBridgeData H a E).2.2.symm

public theorem
    cyclotomicAbstractFixedFieldArtinFiniteCoordinateComparison
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a : IdeleGroup
      (cyclotomicAbstractFixedFieldArtinCoordinateBase H))
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    AlgEquiv.restrictNormalHom E
        (cyclotomicAbstractFixedFieldArtinAbstractEndpoint H a) =
      AlgEquiv.restrictNormalHom E
        (cyclotomicAbstractFixedFieldArtinRationalEndpoint H a) := by
  change
    cyclotomicAbstractFixedFieldArtinAbstractCoordinate H a E =
      cyclotomicAbstractFixedFieldArtinRationalEndpointCoordinate H a E
  exact
    cyclotomicAbstractFixedFieldArtin_eqTransThree
      (cyclotomicAbstractFixedFieldArtinCoordinateRestriction H a E)
      (cyclotomicAbstractFixedFieldArtinCoordinateLayerProjection H a E)
      (cyclotomicAbstractFixedFieldArtinCoordinateRationalProjection
        H a E).symm

public theorem
    abstractFixedFieldCyclotomicRestriction_infiniteGlobalArtin_inverseLimit
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a :
      IdeleGroup
        (cyclotomicAbstractFixedFieldArtinCoordinateBase H)) :
    cyclotomicAbstractFixedFieldArtinAbstractEndpoint H a =
      cyclotomicAbstractFixedFieldArtinRationalEndpoint H a := by
  apply
    (InfiniteGalois.continuousMulEquivToLimit
      ℚ rationalCyclotomicZHatField).injective
  apply Subtype.ext
  funext Eop
  exact
    cyclotomicAbstractFixedFieldArtinFiniteCoordinateComparison
      H a Eop.unop

end FiniteCoordinateHelpers

@[simp]
theorem
    abstractFixedFieldCyclotomicRestriction_infiniteGlobalArtinMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a :
      IdeleGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H.field H.finite
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI
    letI : IsAbelianGalois F U :=
      abstractFixedFieldCyclotomic_isAbelianGalois H
    abstractFixedFieldCyclotomicRestriction H
        (infiniteGlobalArtinMonoidHom F U a) =
      rationalCyclotomicZHatGlobalArtin
        (IdeleGroup.norm ℚ F a) := by
  exact
    abstractFixedFieldCyclotomicRestriction_infiniteGlobalArtin_inverseLimit
      H a

theorem
    abstractFixedFieldCyclotomicGalEquivZHat_infiniteGlobalArtinMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a :
      IdeleGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H.field H.finite
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI
    letI : IsAbelianGalois F U :=
      abstractFixedFieldCyclotomic_isAbelianGalois H
    Multiplicative.toAdd
        (abstractFixedFieldCyclotomicGalEquivZHat H
          (infiniteGlobalArtinMonoidHom F U a)) =
      normalizedCyclotomicZHatIdeleValue F
        (Additive.ofMul a) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hI
  let : IsAbelianGalois F U :=
    abstractFixedFieldCyclotomic_isAbelianGalois H
  apply
    zHatMulNat_injective
      (H.residueDegree rationalCyclotomicDegreeData).pos
  calc
    (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
          Multiplicative.toAdd
            (abstractFixedFieldCyclotomicGalEquivZHat H
              (infiniteGlobalArtinMonoidHom F U a)) =
        Multiplicative.toAdd
          (rationalCyclotomicZHatFieldGalEquivZHat
            (abstractFixedFieldCyclotomicRestriction H
              (infiniteGlobalArtinMonoidHom F U a))) := by
      exact
        (abstractFixedFieldCyclotomicRestriction_coordinate H
          (infiniteGlobalArtinMonoidHom F U a)).symm
    _ =
        Multiplicative.toAdd
          (rationalCyclotomicZHatFieldGalEquivZHat
            (rationalCyclotomicZHatGlobalArtin
              (IdeleGroup.norm ℚ F a))) := by
      rw [
        abstractFixedFieldCyclotomicRestriction_infiniteGlobalArtinMonoidHom]
    _ =
        cyclotomicZHatNormComposite F
          (Additive.ofMul a) := by
      rfl
    _ =
        cyclotomicZHatIntersectionDegree F •
          normalizedCyclotomicZHatIdeleValue F
            (Additive.ofMul a) := by
      exact
        (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
          F (Additive.ofMul a)).symm
    _ =
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
          normalizedCyclotomicZHatIdeleValue F
            (Additive.ofMul a) := by
      rw [
        cyclotomicZHatIntersectionDegree_abstractFixedField_eq_residueDegree
          H]

theorem
    abstractFixedFieldCyclotomicGalEquivZHat_infiniteGlobalArtinMonoidHom_mk
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a :
      IdeleGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H.field H.finite
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI
    letI : IsAbelianGalois F U :=
      abstractFixedFieldCyclotomic_isAbelianGalois H
    Multiplicative.toAdd
        (abstractFixedFieldCyclotomicGalEquivZHat H
          (infiniteGlobalArtinMonoidHom F U a)) =
      normalizedCyclotomicZHatIdeleClassValueContinuous F
        (Additive.ofMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup F) a)) := by
  have hSeparableClosureAlgebra :
      cyclotomicAbstractFixedFieldArtin_separableClosureAlgebra =
        rationalSeparableClosureAlgebra :=
    Subsingleton.elim _ _
  cases hSeparableClosureAlgebra
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hI
  let : IsAbelianGalois F U :=
    abstractFixedFieldCyclotomic_isAbelianGalois H
  calc
    Multiplicative.toAdd
        (abstractFixedFieldCyclotomicGalEquivZHat H
          (infiniteGlobalArtinMonoidHom F U a)) =
        normalizedCyclotomicZHatIdeleValue F
          (Additive.ofMul a) :=
      abstractFixedFieldCyclotomicGalEquivZHat_infiniteGlobalArtinMonoidHom
        H a
    _ =
        normalizedCyclotomicZHatIdeleClassValueContinuous F
          (Additive.ofMul
            (QuotientGroup.mk'
              (IdeleGroup.principalSubgroup F) a)) :=
      (normalizedCyclotomicZHatIdeleClassValueContinuous_mk
        (K := F) a).symm

@[simp]
theorem
    infiniteGlobalArtinMonoidHom_abstractFixedFieldCyclotomic_principalIdele
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (x :
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)ˣ) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H.field H.finite
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI
    letI : IsAbelianGalois F U :=
      abstractFixedFieldCyclotomic_isAbelianGalois H
    infiniteGlobalArtinMonoidHom F U
        (IdeleGroup.principalIdele F x) =
      1 := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hI
  let : IsAbelianGalois F U :=
    abstractFixedFieldCyclotomic_isAbelianGalois H
  have hcoord :
      Multiplicative.toAdd
        (abstractFixedFieldCyclotomicGalEquivZHat H
          (infiniteGlobalArtinMonoidHom F U
            (IdeleGroup.principalIdele F x))) = 0 :=
    (abstractFixedFieldCyclotomicGalEquivZHat_infiniteGlobalArtinMonoidHom
      H (IdeleGroup.principalIdele F x)).trans
      (normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero F x)
  apply (abstractFixedFieldCyclotomicGalEquivZHat H).injective
  rw [map_one]
  apply Multiplicative.ext
  exact hcoord.trans toAdd_one.symm

noncomputable def abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) →*
      Gal(
        LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  letI : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  letI : NumberField F :=
    NumberField.of_module_finite ℚ F
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hI
  letI : IsAbelianGalois F U :=
    abstractFixedFieldCyclotomic_isAbelianGalois H
  exact
    QuotientGroup.lift
      (IdeleGroup.principalSubgroup F)
      (infiniteGlobalArtinMonoidHom F U).toMonoidHom
      (by
        rintro _ ⟨x, rfl⟩
        exact
          infiniteGlobalArtinMonoidHom_abstractFixedFieldCyclotomic_principalIdele
            H x)

@[simp]
theorem abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom_mk
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a :
      IdeleGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H.field H.finite
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI
    letI : IsAbelianGalois F U :=
      abstractFixedFieldCyclotomic_isAbelianGalois H
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup F) a) =
      infiniteGlobalArtinMonoidHom F U a := by
  rw [abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom]
  exact QuotientGroup.lift_mk _ _ _

theorem
    abstractFixedFieldCyclotomicGalEquivZHat_ideleClassArtinMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (c :
      IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H.field H.finite
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    abstractFixedFieldCyclotomicGalEquivZHat H
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H c) =
      normalizedCyclotomicZHatIdeleClassValueContinuousMul F c := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  have hSeparableClosureAlgebra :
      cyclotomicAbstractFixedFieldArtin_separableClosureAlgebra =
        rationalSeparableClosureAlgebra :=
    Subsingleton.elim _ _
  cases hSeparableClosureAlgebra
  refine Quotient.inductionOn' c ?_
  intro a
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hI
  let : IsAbelianGalois F U :=
    abstractFixedFieldCyclotomic_isAbelianGalois H
  calc
    abstractFixedFieldCyclotomicGalEquivZHat H
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup F) a)) =
        abstractFixedFieldCyclotomicGalEquivZHat H
          (infiniteGlobalArtinMonoidHom F U a) :=
      congrArg (abstractFixedFieldCyclotomicGalEquivZHat H)
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom_mk H a)
    _ =
        normalizedCyclotomicZHatIdeleClassValueContinuousMul F
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup F) a) := by
      apply Multiplicative.ext
      exact
        abstractFixedFieldCyclotomicGalEquivZHat_infiniteGlobalArtinMonoidHom_mk
          H a

theorem
    abstractFixedFieldCyclotomicIdeleClassArtin_eq_maximalUnramifiedNormResidue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let hnormal :
        (CyclicCohomology.extensionSubgroup H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          hI).Normal := by
      rw [extensionSubgroup_rationalCyclotomicFieldInertia]
      infer_instance
    let qInertia :
        H.field.toSubgroup ⧸
            CyclicCohomology.extensionSubgroup H.field
              (rationalCyclotomicDegreeData.fieldInertia H.field)
              hI ≃*
          H.field.toSubgroup ⧸
            rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
      QuotientGroup.quotientMulEquivOfEq
        (extensionSubgroup_rationalCyclotomicFieldInertia H.field)
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
        (Additive.toMul
          ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
              (hfinite := H.finite)).symm
            a)) =
      LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ) H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI hnormal
        (qInertia.symm
          (ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let hnormal :
      (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI).Normal := by
    rw [extensionSubgroup_rationalCyclotomicFieldInertia]
    infer_instance
  let qInertia :
      H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            hI ≃*
        H.field.toSubgroup ⧸
          rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
    QuotientGroup.quotientMulEquivOfEq
      (extensionSubgroup_rationalCyclotomicFieldInertia H.field)
  let c : IdeleClassGroup F :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
          (hfinite := H.finite)).symm a)
  have hvaluation :
      ((rationalCyclotomicIdeleClassValuationData.valuationAt H a :
          rationalCyclotomicIdeleClassValuationData.valueGroup) : ZHat) =
        normalizedCyclotomicZHatIdeleClassValueContinuous F
          (Additive.ofMul c) := by
    simpa only [c, ofMul_toMul,
      (rationalAbstractFixedFieldIdeleClassEquivFixed H.field
        (hfinite := H.finite)).apply_symm_apply] using
      (rationalCyclotomicIdeleClassValuationData_valuationAt_fixed_apply
        H
        ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
          (hfinite := H.finite)).symm a))
  have hleft :
      Multiplicative.toAdd
        (abstractFixedFieldCyclotomicGalEquivZHat H
          (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H c)) =
        normalizedCyclotomicZHatIdeleClassValueContinuous F
          (Additive.ofMul c) :=
    congrArg Multiplicative.toAdd
      (abstractFixedFieldCyclotomicGalEquivZHat_ideleClassArtinMonoidHom H c)
  have hright :
      ((rationalCyclotomicIdeleClassValuationData.valuationAt H a :
          rationalCyclotomicIdeleClassValuationData.valueGroup) : ZHat) =
        Multiplicative.toAdd
          (abstractFixedFieldCyclotomicGalEquivZHat H
            (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
              ℚ (SeparableClosure ℚ) H.field
              (rationalCyclotomicDegreeData.fieldInertia H.field)
              hI hnormal
              (qInertia.symm
                (ValuationData.maximalUnramifiedNormResidueSymbol
                  rationalCyclotomicIdeleClassValuationData H a).toMul))) := by
    rw [abstractFixedFieldCyclotomicGalEquivZHat_quotientClass]
    exact
      (ValuationData.maximalUnramifiedNormResidue_degree
        rationalCyclotomicIdeleClassValuationData H a).symm
  apply (abstractFixedFieldCyclotomicGalEquivZHat H).injective
  apply Multiplicative.ext
  exact hleft.trans (hvaluation.symm.trans hright)

theorem
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom_prime
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (π :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field)
    (hπ :
      rationalCyclotomicIdeleClassValuationData.IsPrimeElement H π) :
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let hnormal :
        (CyclicCohomology.extensionSubgroup H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          hI).Normal := by
      rw [extensionSubgroup_rationalCyclotomicFieldInertia]
      infer_instance
    let qInertia :
        H.field.toSubgroup ⧸
            CyclicCohomology.extensionSubgroup H.field
              (rationalCyclotomicDegreeData.fieldInertia H.field)
              hI ≃*
          H.field.toSubgroup ⧸
            rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
      QuotientGroup.quotientMulEquivOfEq
        (extensionSubgroup_rationalCyclotomicFieldInertia H.field)
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
        (Additive.toMul
          ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
              (hfinite := H.finite)).symm
            π)) =
      LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ) H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI hnormal
        (qInertia.symm
          (rationalCyclotomicDegreeData.frobenius
            (H.toFiniteResidueAbstractField
              rationalCyclotomicDegreeData))) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  let hI :=
    rationalCyclotomicFieldInertia_le H.field
  let hnormal :
      (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        hI).Normal := by
    rw [extensionSubgroup_rationalCyclotomicFieldInertia]
    infer_instance
  let qInertia :
      H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            hI ≃*
        H.field.toSubgroup ⧸
          rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
    QuotientGroup.quotientMulEquivOfEq
      (extensionSubgroup_rationalCyclotomicFieldInertia H.field)
  let c :
      IdeleClassGroup F :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
          (hfinite := H.finite)).symm π)
  have hvalue :
      normalizedCyclotomicZHatIdeleClassValueContinuous F
          ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
              (hfinite := H.finite)).symm
            π) =
        1 := by
    calc
      normalizedCyclotomicZHatIdeleClassValueContinuous F
          ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
              (hfinite := H.finite)).symm
            π) =
          ((rationalCyclotomicIdeleClassValuationData.valuationAt H
              (rationalAbstractFixedFieldIdeleClassEquivFixed H.field
                (hfinite := H.finite)
                ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
                    (hfinite := H.finite)).symm
                  π)) :
              rationalCyclotomicIdeleClassValuationData.valueGroup) :
            ZHat) := by
        exact
          (rationalCyclotomicIdeleClassValuationData_valuationAt_fixed_apply
            H
            ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
                (hfinite := H.finite)).symm
              π)).symm
      _ =
          ((rationalCyclotomicIdeleClassValuationData.oneValue :
              rationalCyclotomicIdeleClassValuationData.valueGroup) :
            ZHat) := by
        rw [(rationalAbstractFixedFieldIdeleClassEquivFixed H.field
          (hfinite := H.finite)).apply_symm_apply]
        exact congrArg Subtype.val hπ
      _ = 1 :=
        rationalCyclotomicIdeleClassValuationData.oneValue_coe
  apply (abstractFixedFieldCyclotomicGalEquivZHat H).injective
  calc
    abstractFixedFieldCyclotomicGalEquivZHat H
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H c) =
        normalizedCyclotomicZHatIdeleClassValueContinuousMul F c :=
      abstractFixedFieldCyclotomicGalEquivZHat_ideleClassArtinMonoidHom
        H c
    _ = Multiplicative.ofAdd (1 : ZHat) := by
      apply Multiplicative.ext
      exact hvalue
    _ =
        abstractFixedFieldCyclotomicGalEquivZHat H
          (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ) H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            hI hnormal
            (qInertia.symm
              (rationalCyclotomicDegreeData.frobenius
                (H.toFiniteResidueAbstractField
                  rationalCyclotomicDegreeData)))) := by
      rw [
        abstractFixedFieldCyclotomicGalEquivZHat_quotientClass,
        rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv_frobenius]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.RamifiedOverextension
section
open scoped Classical IsMulCommutative
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

noncomputable local instance instanceRamifiedOverextension1InfinitePlaceComplexificationOverfieldRationalAlgebra :
    CatalanProofSupport.instanceType (@infinitePlaceComplexificationOverfieldRationalAlgebra) := @infinitePlaceComplexificationOverfieldRationalAlgebra


section ComplexConjugationOverextension

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

def ramifiedInfinitePlaceRealFixedField
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IntermediateField ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IntermediateField.fixedField
    (Subgroup.zpowers
      (ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified))

omit [FiniteDimensional K L] in

theorem ramifiedInfinitePlaceOverfieldConjugation_fixes_base
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (x : K) :
    ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified
        (algebraMap K
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v) x) =
      algebraMap K
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) x := by
  apply Subtype.ext
  let w := chosenInfinitePlaceAbove (L := L) v
  let σ :=
    chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) v
      (-1 : v.Completionˣ)
  have hσ :
      NumberField.ComplexEmbedding.IsConj
        (InfinitePlace.embedding w) σ :=
    chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
      (K := K) (L := L) v hRamified
  change
    star
        (InfinitePlace.embedding w
          (algebraMap K L x)) =
      InfinitePlace.embedding w
        (algebraMap K L x)
  calc
    star
        (InfinitePlace.embedding w
          (algebraMap K L x)) =
        InfinitePlace.embedding w
          (σ (algebraMap K L x)) :=
      (hσ.eq (algebraMap K L x)).symm
    _ =
        InfinitePlace.embedding w
          (algebraMap K L x) := by
      exact
        congrArg (InfinitePlace.embedding w)
          (σ.commutes x)

noncomputable def ramifiedInfinitePlaceRealFixedFieldEmbedding
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    K →ₐ[ℚ]
      ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified :=
  (IsScalarTower.toAlgHom ℚ K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)).codRestrict
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified).toSubalgebra
    (fun x => by
      apply
        (IntermediateField.mem_fixedField_iff _ _).2
      intro g hg
      have hc :
          ramifiedInfinitePlaceOverfieldConjugation
                (K := K) (L := L) v hRamified ∈
            MulAction.stabilizer
              ((infinitePlaceComplexificationOverfield
                  (K := K) (L := L) v) ≃ₐ[ℚ]
                infinitePlaceComplexificationOverfield
                  (K := K) (L := L) v)
              (algebraMap K
                (infinitePlaceComplexificationOverfield
                  (K := K) (L := L) v) x) := by
        exact
          MulAction.mem_stabilizer_iff.mpr
            (ramifiedInfinitePlaceOverfieldConjugation_fixes_base
              (K := K) (L := L) v hRamified x)
      exact
        MulAction.mem_stabilizer_iff.mp
          ((Subgroup.zpowers_le).2 hc hg))

omit [FiniteDimensional K L] in

@[simp]
theorem ramifiedInfinitePlaceRealFixedFieldEmbedding_coe
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (x : K) :
    ((ramifiedInfinitePlaceRealFixedFieldEmbedding
        (K := K) (L := L) v hRamified x :
      ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) =
      algebraMap K
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) x := by
  calc
    ((ramifiedInfinitePlaceRealFixedFieldEmbedding
        (K := K) (L := L) v hRamified x :
      ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) =
        (IsScalarTower.toAlgHom ℚ K
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)) x := by
      exact
        AlgHom.coe_codRestrict
          (IsScalarTower.toAlgHom ℚ K
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v))
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified).toSubalgebra _ x
    _ = algebraMap K
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) x :=
      IsScalarTower.toAlgHom_apply ℚ K
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) x

noncomputable instance
    ramifiedInfinitePlaceRealFixedField_algebra
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Algebra K
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  (ramifiedInfinitePlaceRealFixedFieldEmbedding
    (K := K) (L := L) v hRamified).toRingHom.toAlgebra

local instance ramifiedInfinitePlaceRealFixedField_ratScalarTower
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IsScalarTower ℚ K
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  IsScalarTower.of_algHom
    (ramifiedInfinitePlaceRealFixedFieldEmbedding
      (K := K) (L := L) v hRamified)

instance ramifiedInfinitePlaceRealFixedField_scalarTower
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IsScalarTower K
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algHom
    { (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified).val.toRingHom with
      commutes' := fun x =>
        ramifiedInfinitePlaceRealFixedFieldEmbedding_coe
          (K := K) (L := L) v hRamified x }

omit [NumberField K] [FiniteDimensional K L] in
theorem
    ramifiedInfinitePlaceRealFixedField_finiteDimensional
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    FiniteDimensional ℚ
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  FiniteDimensional.left ℚ
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified)
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

noncomputable instance ramifiedInfinitePlaceRealFixedField_numberField
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    NumberField
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  by
    let : FiniteDimensional ℚ
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified) :=
      ramifiedInfinitePlaceRealFixedField_finiteDimensional
        (K := K) (L := L) v hRamified
    exact
      NumberField.of_module_finite ℚ
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)

omit [FiniteDimensional K L] in
theorem
    ramifiedInfinitePlaceRealFixedField_finiteDimensional_over_base
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    FiniteDimensional K
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  FiniteDimensional.right ℚ K
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified)

noncomputable instance
    ramifiedInfinitePlaceRealFixedField_isAbelianGalois_over_base
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IsAbelianGalois K
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  IsAbelianGalois.tower_bot K
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified)
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

omit [NumberField K] [FiniteDimensional K L] in
theorem
    ramifiedInfinitePlaceOverfield_finiteDimensional_over_fixed
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    FiniteDimensional
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  FiniteDimensional.right ℚ
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified)
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

omit [NumberField K] [FiniteDimensional K L] in
theorem ramifiedInfinitePlaceOverextension_isGalois
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IsGalois
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) := by
  unfold ramifiedInfinitePlaceRealFixedField
  exact
    IsGalois.of_fixed_field
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
      (Subgroup.zpowers
        (ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified))

noncomputable instance
    ramifiedInfinitePlaceOverextension_isAbelianGalois
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IsAbelianGalois
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) := by
  let : IsGalois
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
    ramifiedInfinitePlaceOverextension_isGalois
      (K := K) (L := L) v hRamified
  let H :=
    Subgroup.zpowers
      (ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified)
  let e :=
    IntermediateField.subgroupEquivAlgEquiv H
  let :
      IsCyclic
        Gal(
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v) /
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)) :=
    e.isCyclic.mp
      (Subgroup.isCyclic_zpowers
        (ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified))
  exact IsAbelianGalois.of_isCyclic _ _

noncomputable def ramifiedInfinitePlaceOverextensionConjugation
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) /
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)) :=
  IntermediateField.subgroupEquivAlgEquiv
    (Subgroup.zpowers
      (ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified))
    ⟨ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified,
      Subgroup.mem_zpowers
        (ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified)⟩

omit [NumberField K] [FiniteDimensional K L] in

@[simp]
theorem ramifiedInfinitePlaceOverextensionConjugation_apply
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (z :
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :
    ramifiedInfinitePlaceOverextensionConjugation
        (K := K) (L := L) v hRamified z =
      ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified z := by
  rfl

omit [NumberField K] [FiniteDimensional K L] in

theorem ramifiedInfinitePlaceOverextension_eq_one_or_conjugation
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (σ :
      Gal(
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) /
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified))) :
    σ = 1 ∨
      σ =
        ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified := by
  let c :=
    ramifiedInfinitePlaceOverfieldConjugation
      (K := K) (L := L) v hRamified
  let H := Subgroup.zpowers c
  let e :=
    IntermediateField.subgroupEquivAlgEquiv H
  let cH : H :=
    ⟨c, Subgroup.mem_zpowers c⟩
  have hcSq : c ^ 2 = 1 :=
    (pow_two c).trans
      (ramifiedInfinitePlaceOverfieldConjugation_sq
        (K := K) (L := L) v hRamified)
  have hσCases :
      (e.symm σ).1 = 1 ∨
        (e.symm σ).1 = c := by
    obtain ⟨n, hσ⟩ :=
      Subgroup.mem_zpowers_iff.mp (e.symm σ).property
    have hσPower :
        (e.symm σ).1 = c ^ (n % (2 : ℤ)) :=
      hσ.symm.trans
        (zpow_eq_zpow_emod' n hcSq)
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · left
      exact
        hσPower.trans
          ((congrArg (fun m : ℤ => c ^ m) hn).trans
            (zpow_zero c))
    · right
      exact
        hσPower.trans
          ((congrArg (fun m : ℤ => c ^ m) hn).trans
            (zpow_one c))
  rcases hσCases with hσ | hσ
  · left
    have hσSub : e.symm σ = 1 :=
      Subtype.ext hσ
    exact
      e.symm.injective
        (hσSub.trans
          (map_one e.symm).symm)
  · right
    have hσSub : e.symm σ = cH :=
      Subtype.ext hσ
    change σ = e cH
    exact
      (e.apply_symm_apply σ).symm.trans
        (congrArg e hσSub)

noncomputable local instance instanceRamifiedOverextension2RationalComplexificationCyclotomicField_isAbelianGalois :
    CatalanProofSupport.instanceType (@rationalComplexificationCyclotomicField_isAbelianGalois) := @rationalComplexificationCyclotomicField_isAbelianGalois


noncomputable def
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) /
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)) →*
      Gal(rationalComplexificationCyclotomicField / ℚ) :=
  (AlgEquiv.restrictNormalHom
    rationalComplexificationCyclotomicField).comp
      (AlgEquiv.restrictScalarsHom ℚ)

omit [NumberField K] [FiniteDimensional K L] in

theorem ramifiedInfinitePlaceOverfieldConjugation_map_zeta_ne
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified
        (algebraMap rationalComplexificationCyclotomicField
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          (IsCyclotomicExtension.zeta
            4 ℚ rationalComplexificationCyclotomicField)) ≠
      algebraMap rationalComplexificationCyclotomicField
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (IsCyclotomicExtension.zeta
          4 ℚ rationalComplexificationCyclotomicField) := by
  let ζ :=
    IsCyclotomicExtension.zeta
      4 ℚ rationalComplexificationCyclotomicField
  let j :
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v :=
    algebraMap rationalComplexificationCyclotomicField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) ζ
  have hζ :
      IsPrimitiveRoot ζ 4 :=
    IsCyclotomicExtension.zeta_spec
      4 ℚ rationalComplexificationCyclotomicField
  have hj :
      IsPrimitiveRoot j 4 :=
    hζ.map_of_injective
      (algebraMap rationalComplexificationCyclotomicField
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)).injective
  have hj2 : j ^ 2 = -1 :=
    (hj.pow (by norm_num : 0 < 4)
      (show 4 = 2 * 2 by norm_num)).eq_neg_one_of_two_right
  intro hfixed
  have hfixedComplex :
      star (j : ℂ) = (j : ℂ) := by
    simpa only [j,
      ramifiedInfinitePlaceOverfieldConjugation_apply] using
      congrArg Subtype.val hfixed
  have hj2Complex : (j : ℂ) ^ 2 = -1 :=
    congrArg Subtype.val hj2
  have hjIm : (j : ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp hfixedComplex
  have hjRe := congrArg Complex.re hj2Complex
  simp only [pow_two, Complex.mul_re,
    Complex.neg_re, Complex.one_re] at hjRe
  nlinarith [hjIm, sq_nonneg (j : ℂ).re]

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction_conjugation_ne_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction
        (K := K) (L := L) v hRamified
        (ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified) ≠
      1 := by
  intro h
  apply
    ramifiedInfinitePlaceOverfieldConjugation_map_zeta_ne
      (K := K) (L := L) v hRamified
  have hz :=
    DFunLike.congr_fun h
      (IsCyclotomicExtension.zeta
        4 ℚ rationalComplexificationCyclotomicField)
  change
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction
        (K := K) (L := L) v hRamified
        (ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified)
        (IsCyclotomicExtension.zeta
          4 ℚ rationalComplexificationCyclotomicField) =
      IsCyclotomicExtension.zeta
        4 ℚ rationalComplexificationCyclotomicField at hz
  have hz' :=
    congrArg
      (algebraMap rationalComplexificationCyclotomicField
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v))
      hz
  change
    (algebraMap rationalComplexificationCyclotomicField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v))
        (((AlgEquiv.restrictNormalHom
          rationalComplexificationCyclotomicField)
            ((ramifiedInfinitePlaceOverextensionConjugation
              (K := K) (L := L) v hRamified).restrictScalars ℚ))
          (IsCyclotomicExtension.zeta
            4 ℚ rationalComplexificationCyclotomicField)) =
      (algebraMap rationalComplexificationCyclotomicField
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v))
        (IsCyclotomicExtension.zeta
          4 ℚ rationalComplexificationCyclotomicField) at hz'
  calc
    ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified
        (algebraMap rationalComplexificationCyclotomicField
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          (IsCyclotomicExtension.zeta
            4 ℚ rationalComplexificationCyclotomicField)) =
      (ramifiedInfinitePlaceOverextensionConjugation
        (K := K) (L := L) v hRamified).restrictScalars ℚ
        (algebraMap rationalComplexificationCyclotomicField
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          (IsCyclotomicExtension.zeta
            4 ℚ rationalComplexificationCyclotomicField)) := by
      exact
        (ramifiedInfinitePlaceOverextensionConjugation_apply
          (K := K) (L := L) v hRamified _).symm
    _ =
        (algebraMap rationalComplexificationCyclotomicField
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v))
          (((AlgEquiv.restrictNormalHom
            rationalComplexificationCyclotomicField)
              ((ramifiedInfinitePlaceOverextensionConjugation
                (K := K) (L := L) v hRamified).restrictScalars ℚ))
            (IsCyclotomicExtension.zeta
              4 ℚ rationalComplexificationCyclotomicField)) := by
      exact
        (AlgEquiv.restrictNormal_commutes
          ((ramifiedInfinitePlaceOverextensionConjugation
            (K := K) (L := L) v hRamified).restrictScalars ℚ)
          rationalComplexificationCyclotomicField
          (IsCyclotomicExtension.zeta
            4 ℚ rationalComplexificationCyclotomicField)).symm
    _ =
        (algebraMap rationalComplexificationCyclotomicField
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v))
          (IsCyclotomicExtension.zeta
            4 ℚ rationalComplexificationCyclotomicField) := hz'

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction_injective
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Function.Injective
      (ramifiedInfinitePlaceOverextensionCyclotomicRestriction
        (K := K) (L := L) v hRamified) := by
  apply
    (injective_iff_map_eq_one
      (ramifiedInfinitePlaceOverextensionCyclotomicRestriction
        (K := K) (L := L) v hRamified)).2
  intro σ hσ
  rcases
      ramifiedInfinitePlaceOverextension_eq_one_or_conjugation
        (K := K) (L := L) v hRamified σ with hσOne | hσConj
  · exact hσOne
  · subst σ
    exact
      (ramifiedInfinitePlaceOverextensionCyclotomicRestriction_conjugation_ne_one
        (K := K) (L := L) v hRamified hσ).elim

end ComplexConjugationOverextension

end Reciprocity
end GlobalClassFieldTheory
end
end


-- Catalan.Thaine.AuxiliaryRamification
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma auxiliary_unramified_away
    (p ell : ℕ) [Fact ell.Prime]
    (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell)))
    (haway : (ell : 𝓞 (A3.Bsub p ell)) ∉ P.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 (A3.F p)) P.asIdeal := by
  have actualAwayCyclotomic : IsCyclotomicExtension {ell} (A3.F p) (A3.Bsub p ell) :=
    A3.isCyclotomicExtension_Bsub p ell (Fact.out : ell.Prime).pos
  exact cyclotomic_isUnramifiedAt_away (A3.F p) (A3.Bsub p ell) ell P haway

lemma auxiliary_prime_ramification
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (v : HeightOneSpectrum (𝓞 (A3.F p)))
    (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell))) [P.asIdeal.LiesOver v.asIdeal]
    (hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal) :
    P.asIdeal.ramificationIdx (𝓞 (A3.F p)) = ell - 1 ∧
      emultiplicity P.asIdeal (Ideal.span {auxiliaryUniformizer p ell}) = 1 := by
  have actualRamificationGalois : IsGalois (A3.F p) (A3.Bsub p ell) :=
    A3.isGalois_Bsub p ell (Fact.out : ell.Prime).pos
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := (ZMod ell)ˣ)
  have hdegree := (auxiliary_cyclic_generator p ell hpe s hs).1
  have hw : IsPrimitiveRoot (auxiliaryRoot p ell) ell := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos
  simpa only [auxiliaryUniformizer, auxiliaryIntegerRoot] using
    prime_root_ramification_uniformizer (A3.F p) (A3.Bsub p ell) ell hdegree v P hellv
      (real_prime_ramification_one p ell hpe v hellv) (auxiliaryRoot p ell) hw

lemma auxiliary_prime_fiber
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (v : HeightOneSpectrum (𝓞 (A3.F p)))
    (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell))) [P.asIdeal.LiesOver v.asIdeal]
    (hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal) :
    P.asIdeal.inertiaDeg (𝓞 (A3.F p)) = 1 ∧
      (Nat.card (𝓞 (A3.Bsub p ell) ⧸ P.asIdeal) = Nat.card (𝓞 (A3.F p) ⧸ v.asIdeal)) ∧
      (∀ Q : HeightOneSpectrum (𝓞 (A3.Bsub p ell)), Q.asIdeal.LiesOver v.asIdeal → Q = P) ∧
      ∀ sigma : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
        A3.PreservesPrime sigma P.asIdeal ∧
          ∀ x : 𝓞 (A3.Bsub p ell), A3.integralAut sigma x - x ∈ P.asIdeal := by
  have actualFiberGalois : IsGalois (A3.F p) (A3.Bsub p ell) :=
    A3.isGalois_Bsub p ell (Fact.out : ell.Prime).pos
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := (ZMod ell)ˣ)
  have hdegree := (auxiliary_cyclic_generator p ell hpe s hs).1
  have he := (auxiliary_prime_ramification p ell hpe v P hellv).1
  have hedegree : P.asIdeal.ramificationIdx (𝓞 (A3.F p)) =
      Module.finrank (A3.F p) (A3.Bsub p ell) := he.trans hdegree.symm
  obtain ⟨hf, huniq⟩ := inertia_and_unique_prime_of_ramification_degree
    (A3.F p) (A3.Bsub p ell) v P hedegree
  exact ⟨hf, residue_card_eq_of_inertia_one (A3.F p) (A3.Bsub p ell) v P hf, huniq,
    all_integral_automorphisms_trivial_mod_prime (A3.F p) (A3.Bsub p ell) P hedegree⟩

lemma exists_auxiliary_prime_of_norm_eq
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (v : HeightOneSpectrum (𝓞 (A3.F p)))
    (hcard : Nat.card (𝓞 (A3.F p) ⧸ v.asIdeal) = ell) :
    ∃ P : HeightOneSpectrum (𝓞 (A3.Bsub p ell)), P.asIdeal.LiesOver v.asIdeal ∧
      P.asIdeal.ramificationIdx (𝓞 (A3.F p)) = ell - 1 ∧
      P.asIdeal.inertiaDeg (𝓞 (A3.F p)) = 1 ∧
      Nat.card (𝓞 (A3.Bsub p ell) ⧸ P.asIdeal) = ell ∧
      emultiplicity P.asIdeal (Ideal.span {auxiliaryUniformizer p ell}) = 1 ∧
      ∀ Q : HeightOneSpectrum (𝓞 (A3.Bsub p ell)), Q.asIdeal.LiesOver v.asIdeal → Q = P := by
  have hell : ell.Prime := Fact.out
  have hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal := by
    have h := v.asIdeal.absNorm_mem
    rwa [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply, hcard] at h
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (A3.Bsub p ell)) v.asIdeal
  have actualChosenPrimeMax : Q.IsMaximal := hQ
  have actualChosenPrimeOver : Q.LiesOver v.asIdeal := hQv
  have hellQ : (ell : 𝓞 (A3.Bsub p ell)) ∈ Q := by
    simpa only [map_natCast] using (Ideal.mem_of_liesOver Q v.asIdeal _).mp hellv
  have hQne : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hellQ
    exact (Nat.cast_ne_zero.mpr hell.ne_zero) hellQ
  let P : HeightOneSpectrum (𝓞 (A3.Bsub p ell)) := ⟨Q, inferInstance, hQne⟩
  have actualChosenHeightOver : P.asIdeal.LiesOver v.asIdeal := hQv
  obtain ⟨he, hpi⟩ := auxiliary_prime_ramification p ell hpe v P hellv
  obtain ⟨hf, hc, huniq, _⟩ := auxiliary_prime_fiber p ell hpe v P hellv
  exact ⟨P, hQv, he, hf, hc.trans hcard, hpi, huniq⟩

end Catalan.Thaine
end
end

