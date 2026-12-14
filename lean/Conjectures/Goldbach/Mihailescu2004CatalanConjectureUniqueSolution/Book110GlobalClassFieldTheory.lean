import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book106GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book107GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book108GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book109GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteAbelianClassFieldCorrespondenceTopology
section
open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open Reciprocity

noncomputable local instance
    finiteAbelianClassFieldCorrespondenceTopology_separableClosureAlgebra :
    Algebra ℚ (SeparableClosure ℚ) :=
  rationalSeparableClosureAlgebra

abbrev ordinaryIdeleClassNormBase
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) : Type :=
  abstractFixedField ℚ (SeparableClosure ℚ) K.field

abbrev ordinaryIdeleClassNormExtension
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) : Type :=
  abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below

noncomputable instance ordinaryIdeleClassNormBaseFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    FiniteDimensional ℚ (ordinaryIdeleClassNormBase K) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K.field K.finite

noncomputable instance ordinaryIdeleClassNormExtensionFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    FiniteDimensional
      (ordinaryIdeleClassNormBase K)
      (ordinaryIdeleClassNormExtension K L) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    K.field L.field L.below K.finite L.finite

noncomputable instance ordinaryIdeleClassNormScalarTower
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsScalarTower ℚ
      (ordinaryIdeleClassNormBase K)
      (ordinaryIdeleClassNormExtension K L) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance ordinaryIdeleClassNormExtensionAbsoluteFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    FiniteDimensional ℚ
      (ordinaryIdeleClassNormExtension K L) :=
  FiniteDimensional.trans ℚ
    (ordinaryIdeleClassNormBase K)
    (ordinaryIdeleClassNormExtension K L)

noncomputable instance ordinaryIdeleClassNormBaseNumberField
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField (ordinaryIdeleClassNormBase K) :=
  NumberField.of_module_finite ℚ (ordinaryIdeleClassNormBase K)

noncomputable instance ordinaryIdeleClassNormExtensionNumberField
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    NumberField (ordinaryIdeleClassNormExtension K L) :=
  NumberField.of_module_finite ℚ
    (ordinaryIdeleClassNormExtension K L)

noncomputable instance ordinaryIdeleClassNormExtensionIsAbelianGalois
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsAbelianGalois
      (ordinaryIdeleClassNormBase K)
      (ordinaryIdeleClassNormExtension K L) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois L

theorem ordinaryIdeleClassNormSubgroup_eq_namedNormRange
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    ordinaryIdeleClassNormSubgroup K L =
      (OrdinaryIdeleClass.normToBase
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L)).range.toAddSubgroup := by
  simpa only [ordinaryIdeleClassNormBase,
    ordinaryIdeleClassNormExtension] using
    (ordinaryIdeleClassNormSubgroup_eq_actualNormRange K L)

theorem ordinaryIdeleClassNormSubgroup_isOpen
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsOpen
      (ordinaryIdeleClassNormSubgroup K L :
        Set
          (Additive
            (IdeleClassGroup
              (ordinaryIdeleClassNormBase K)))) := by
  rw [ordinaryIdeleClassNormSubgroup_eq_namedNormRange K L]
  exact ideleClassNorm_range_isOpen
    (K := ordinaryIdeleClassNormBase K)
    (L := ordinaryIdeleClassNormExtension K L)

theorem ordinaryIdeleClassNormSubgroup_isClosed
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsClosed
      (ordinaryIdeleClassNormSubgroup K L :
        Set
          (Additive
            (IdeleClassGroup
              (ordinaryIdeleClassNormBase K)))) := by
  rw [ordinaryIdeleClassNormSubgroup_eq_namedNormRange K L]
  exact ideleClassNorm_range_isClosed
    (K := ordinaryIdeleClassNormBase K)
    (L := ordinaryIdeleClassNormExtension K L)

theorem ordinaryIdeleClassNormSubgroup_finiteIndex
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    (ordinaryIdeleClassNormSubgroup K L).FiniteIndex := by
  rw [ordinaryIdeleClassNormSubgroup_eq_namedNormRange K L]
  exact
    (Subgroup.finiteIndex_toAddSubgroup_iff
      (H := (OrdinaryIdeleClass.normToBase
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L)).range)).2
      (ideleClassNorm_rangeFiniteIndex
        (K := ordinaryIdeleClassNormBase K)
        (L := ordinaryIdeleClassNormExtension K L))

theorem ordinaryIdeleClassNormSubgroup_index_eq_finrank
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    (ordinaryIdeleClassNormSubgroup K L).index =
      Module.finrank
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L) := by
  rw [ordinaryIdeleClassNormSubgroup_eq_namedNormRange K L]
  exact
    (Subgroup.index_toAddSubgroup
      (H := (OrdinaryIdeleClass.normToBase
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L)).range)).trans
      (ideleClassNorm_index_eq_finrank_abelian
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L))

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldConstruction
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

noncomputable abbrev closedFiniteIndexClassFieldNormAmbient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  closedFiniteIndexNormAmbient (K := K) H hclosed

theorem closedFiniteIndexClassFieldNormAmbient_normRange_le
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (OrdinaryIdeleClass.normToBase K
      (closedFiniteIndexClassFieldNormAmbient
        (K := K) H hclosed)).range ≤ H := by
  simpa only [closedFiniteIndexClassFieldNormAmbient] using
    (closedFiniteIndexSubgroup_has_finiteGaloisNormNeighborhood
      (K := K) H hclosed)

noncomputable abbrev closedFiniteIndexClassFieldBaseSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :=
  numberFieldTowerBaseSubgroup K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)

noncomputable abbrev
    closedFiniteIndexClassFieldReciprocityFiniteAbstractField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ClassFormation.FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  numberFieldTowerReciprocityFiniteAbstractField K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)

noncomputable abbrev closedFiniteIndexClassFieldSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ClassFormation.FiniteAbelianSubextension
      (closedFiniteIndexClassFieldBaseSubgroup
        (K := K) H hclosed) :=
  ordinaryNormClassFieldSubextension K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed) H
    (closedFiniteIndexClassFieldNormAmbient_normRange_le
      (K := K) H hclosed)

noncomputable abbrev closedFiniteIndexClassFieldBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  ordinaryNormClassFieldBase K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)

noncomputable abbrev closedFiniteIndexClassField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  ordinaryNormClassFieldExtension K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed) H
    (closedFiniteIndexClassFieldNormAmbient_normRange_le
      (K := K) H hclosed)

noncomputable abbrev closedFiniteIndexClassFieldBaseEquiv
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    K ≃ₐ[ℚ]
      closedFiniteIndexClassFieldBase
        (K := K) H hclosed :=
  ordinaryNormClassFieldBaseEquiv K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)
end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldNormRange
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

private theorem subgroup_map_toAddSubgroup_mulEquiv
    {G G₂ : Type*} [Group G] [Group G₂]
    (S : Subgroup G) (e : G ≃* G₂) :
    (S.map e.toMonoidHom).toAddSubgroup =
      S.toAddSubgroup.map
        (MulEquiv.toAdditive e).toAddMonoidHom := by
  exact (MonoidHom.coe_toAdditive_map e.toMonoidHom S).symm

private noncomputable def closedFiniteIndexClassFieldIdeleClassEquiv
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IdeleClassGroup K ≃*
      IdeleClassGroup
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed) :=
  ideleClassCongr
    (closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed)

private theorem closedFiniteIndexClassField_ideleClassNorm_range_toAddSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (OrdinaryIdeleClass.normToBase
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range.toAddSubgroup =
      H.toAddSubgroup.map
        (MulEquiv.toAdditive
          (closedFiniteIndexClassFieldIdeleClassEquiv
            (K := K) H hclosed)).toAddMonoidHom := by
  simpa only [closedFiniteIndexClassFieldIdeleClassEquiv,
    closedFiniteIndexClassField,
    closedFiniteIndexClassFieldBase,
    closedFiniteIndexClassFieldBaseEquiv] using
    (ordinaryNormClassField_ideleClassNorm_range K
      (closedFiniteIndexClassFieldNormAmbient
        (K := K) H hclosed) H
      (closedFiniteIndexClassFieldNormAmbient_normRange_le
        (K := K) H hclosed))

private theorem
    ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassField_eq_range
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
      (OrdinaryIdeleClass.normToBase
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)).range.toAddSubgroup := by
  simpa only [closedFiniteIndexClassFieldBaseSubgroup,
    closedFiniteIndexClassFieldBase,
    closedFiniteIndexClassField] using
    (ordinaryIdeleClassNormSubgroup_eq_namedNormRange
      (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
        (K := K) H hclosed)
      (closedFiniteIndexClassFieldSubextension
        (K := K) H hclosed))

theorem closedFiniteIndexClassField_ideleClassNorm_range_over_base
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (OrdinaryIdeleClass.normToBase
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range =
      H.map
        (ideleClassCongr
          (closedFiniteIndexClassFieldBaseEquiv
            (K := K) H hclosed)).toMonoidHom := by
  change
    (OrdinaryIdeleClass.normToBase
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range =
      H.map
        (closedFiniteIndexClassFieldIdeleClassEquiv
          (K := K) H hclosed).toMonoidHom
  apply
    (Subgroup.toAddSubgroup :
      Subgroup
          (IdeleClassGroup
            (closedFiniteIndexClassFieldBase
              (K := K) H hclosed)) ≃o
        AddSubgroup
          (Additive
            (IdeleClassGroup
            (closedFiniteIndexClassFieldBase
                (K := K) H hclosed)))).injective
  calc
    (OrdinaryIdeleClass.normToBase
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)).range.toAddSubgroup =
        H.toAddSubgroup.map
          (MulEquiv.toAdditive
            (closedFiniteIndexClassFieldIdeleClassEquiv
              (K := K) H hclosed)).toAddMonoidHom :=
      closedFiniteIndexClassField_ideleClassNorm_range_toAddSubgroup
        (K := K) H hclosed
    _ =
        (H.map
          (closedFiniteIndexClassFieldIdeleClassEquiv
            (K := K) H hclosed).toMonoidHom).toAddSubgroup :=
      (subgroup_map_toAddSubgroup_mulEquiv H
        (closedFiniteIndexClassFieldIdeleClassEquiv
          (K := K) H hclosed)).symm

theorem
    ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassFieldSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
      H.toAddSubgroup.map
        (MulEquiv.toAdditive
          (ideleClassCongr
            (closedFiniteIndexClassFieldBaseEquiv
              (K := K) H hclosed))).toAddMonoidHom := by
  change
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
      H.toAddSubgroup.map
        (MulEquiv.toAdditive
          (closedFiniteIndexClassFieldIdeleClassEquiv
            (K := K) H hclosed)).toAddMonoidHom
  calc
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
        (OrdinaryIdeleClass.normToBase
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range.toAddSubgroup :=
      ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassField_eq_range
        (K := K) H hclosed
    _ =
        H.toAddSubgroup.map
          (MulEquiv.toAdditive
            (closedFiniteIndexClassFieldIdeleClassEquiv
              (K := K) H hclosed)).toAddMonoidHom :=
      closedFiniteIndexClassField_ideleClassNorm_range_toAddSubgroup
        (K := K) H hclosed
end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldOriginalField
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

noncomputable instance closedFiniteIndexClassFieldBaseAlgebraOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Algebra K
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed) :=
  (closedFiniteIndexClassFieldBaseEquiv
    (K := K) H hclosed).toRingHom.toAlgebra

noncomputable def closedFiniteIndexClassFieldBaseEquivOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    K ≃ₐ[K]
      closedFiniteIndexClassFieldBase
        (K := K) H hclosed :=
  AlgEquiv.ofRingEquiv
    (f := (closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed).toRingEquiv)
    (fun _ => rfl)

noncomputable instance closedFiniteIndexClassFieldAlgebraOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Algebra K
      (closedFiniteIndexClassField
        (K := K) H hclosed) :=
  ((algebraMap
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed)).comp
    (algebraMap K
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed))).toAlgebra

@[simp]
theorem closedFiniteIndexClassField_algebraMap_original
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (x : K) :
    algebraMap K
        (closedFiniteIndexClassField
          (K := K) H hclosed) x =
      algebraMap
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldBaseEquiv
          (K := K) H hclosed x) :=
  rfl

noncomputable instance
    closedFiniteIndexClassFieldBaseFiniteDimensionalOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed) :=
  (closedFiniteIndexClassFieldBaseEquivOverOriginal
    (K := K) H hclosed).toLinearEquiv.finiteDimensional

noncomputable instance closedFiniteIndexClassFieldScalarTowerOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsScalarTower K
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    closedFiniteIndexClassFieldFiniteDimensionalOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexClassField
        (K := K) H hclosed) :=
  FiniteDimensional.trans K
    (closedFiniteIndexClassFieldBase
      (K := K) H hclosed)
    (closedFiniteIndexClassField
      (K := K) H hclosed)

noncomputable instance closedFiniteIndexClassFieldIsGaloisOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsGalois K
      (closedFiniteIndexClassField
        (K := K) H hclosed) := by
  let e :=
    closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed
  apply IsGalois.of_equiv_equiv
    (F := closedFiniteIndexClassFieldBase
      (K := K) H hclosed)
    (E := closedFiniteIndexClassField
      (K := K) H hclosed)
    (f := e.symm.toRingEquiv)
    (g := RingEquiv.refl
      (closedFiniteIndexClassField
        (K := K) H hclosed))
  apply RingHom.ext
  intro x
  calc
    ((algebraMap K
        (closedFiniteIndexClassField
          (K := K) H hclosed)).comp e.symm.toRingEquiv) x =
        algebraMap K
          (closedFiniteIndexClassField
            (K := K) H hclosed) (e.symm x) := rfl
    _ = algebraMap
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed)
          (closedFiniteIndexClassFieldBaseEquiv
            (K := K) H hclosed (e.symm x)) :=
      closedFiniteIndexClassField_algebraMap_original
        (K := K) H hclosed (e.symm x)
    _ = algebraMap
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed) x := by
      simpa only [e] using
        congrArg
          (algebraMap
            (closedFiniteIndexClassFieldBase
              (K := K) H hclosed)
            (closedFiniteIndexClassField
              (K := K) H hclosed))
          ((closedFiniteIndexClassFieldBaseEquiv
            (K := K) H hclosed).apply_symm_apply x)
    _ = ((RingEquiv.refl
          (closedFiniteIndexClassField
            (K := K) H hclosed)).toRingHom.comp
        (algebraMap
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed))) x := rfl

noncomputable instance
    closedFiniteIndexClassFieldIsAbelianGaloisOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsAbelianGalois K
      (closedFiniteIndexClassField
        (K := K) H hclosed) :=
  IsAbelianGalois.of_base_equiv
    (closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed).toRingEquiv
    (closedFiniteIndexClassField_algebraMap_original
      (K := K) H hclosed)

theorem closedFiniteIndexClassField_ideleClassNorm_range
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (OrdinaryIdeleClass.normToBase K
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range = H := by
  let e :=
    closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed
  let g := (ideleClassCongr e).toMonoidHom
  have hCanonical :
      (OrdinaryIdeleClass.normToBase
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)).range =
        H.map g := by
    simpa only [e, g] using
      (closedFiniteIndexClassField_ideleClassNorm_range_over_base
        (K := K) H hclosed)
  apply
    Subgroup.map_injective
      (f := g) (ideleClassCongr e).injective
  calc
    ((OrdinaryIdeleClass.normToBase K
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range).map g =
        (OrdinaryIdeleClass.normToBase
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range := by
      exact
        ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
          e
          (AlgEquiv.refl
            (R := ℚ)
            (A₁ := closedFiniteIndexClassField
              (K := K) H hclosed))
          (fun x => by
            exact closedFiniteIndexClassField_algebraMap_original
              (K := K) H hclosed x)
    _ = H.map g := hCanonical
end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- Catalan.Thaine.AuxiliaryNormMultiplicities
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma auxiliary_norm_multiplicity_dvd_away
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (I : Ideal (𝓞 (A3.Bsub p ell))) (hI : I ≠ ⊥)
    (hIinv : ∀ sigma : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
      Ideal.map (A3.integralAut sigma).toRingHom I = I)
    (v : HeightOneSpectrum (𝓞 (A3.F p)))
    (haway : (ell : 𝓞 (A3.F p)) ∉ v.asIdeal) :
    ell - 1 ∣ multiplicity v.asIdeal (Ideal.relNorm (𝓞 (A3.F p)) I) := by
  have auxiliaryNormAwayGalois : IsGalois (A3.F p) (A3.Bsub p ell) :=
    A3.isGalois_Bsub p ell (Fact.out : ell.Prime).pos
  obtain ⟨J, hJmax, hJover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (A3.Bsub p ell)) v.asIdeal
  have auxiliaryNormAwayMax : J.IsMaximal := hJmax
  have auxiliaryNormAwayOver : J.LiesOver v.asIdeal := hJover
  let P : HeightOneSpectrum (𝓞 (A3.Bsub p ell)) :=
    ⟨J, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot J⟩
  have auxiliaryNormAwayHeightOver : P.asIdeal.LiesOver v.asIdeal := hJover
  have hram (Q : v.asIdeal.primesOver (𝓞 (A3.Bsub p ell))) :
      Q.1.ramificationIdx (𝓞 (A3.F p)) = 1 := by
    let Qh : HeightOneSpectrum (𝓞 (A3.Bsub p ell)) :=
      ⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.2⟩
    have hawayQ : (ell : 𝓞 (A3.Bsub p ell)) ∉ Qh.asIdeal := by
      intro h
      apply haway
      apply (Ideal.mem_of_liesOver Q.1 v.asIdeal _).mpr
      simpa only [map_natCast] using h
    have auxiliaryNormAwayUnramified : Algebra.IsUnramifiedAt (𝓞 (A3.F p)) Q.1 :=
      auxiliary_unramified_away p ell Qh hawayQ
    exact Ideal.ramificationIdx_eq_one (R := 𝓞 (A3.F p)) (q := Q.1)
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := (ZMod ell)ˣ)
  have hdegree := (auxiliary_cyclic_generator p ell hpe s hs).1
  have hmult := multiplicity_relNorm_eq_degree_mul_of_unramified
    (A3.F p) (A3.Bsub p ell) I hI hIinv v P hram
  rw [hdegree] at hmult
  exact ⟨multiplicity P.asIdeal I, hmult⟩

lemma auxiliary_norm_multiplicity_at
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (I : Ideal (𝓞 (A3.Bsub p ell))) (hI : I ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 (A3.F p)))
    (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell))) [P.asIdeal.LiesOver v.asIdeal]
    (hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal) :
    multiplicity v.asIdeal (Ideal.relNorm (𝓞 (A3.F p)) I) = multiplicity P.asIdeal I := by
  obtain ⟨hf, _, huniq, _⟩ := auxiliary_prime_fiber p ell hpe v P hellv
  exact multiplicity_relNorm_eq_of_unique_inertia_one
    (A3.F p) (A3.Bsub p ell) I hI v P hf huniq

end Catalan.Thaine
end
end


-- Catalan.Classical.Lebesgue
section
namespace Catalan.Lebesgue

lemma exists_gaussian_root_of_solution
    (p : ℕ) (hp : Odd p) (x y : ℤ) (hy : Even y)
    (h : x ^ p = y ^ 2 + 1) :
    ∃ z : GaussianInt, z ^ p = (⟨1, y⟩ : GaussianInt) := by
  have hprod : (⟨1, y⟩ : GaussianInt) * (⟨1, -y⟩ : GaussianInt) = (x : GaussianInt) ^ p := by
    rw [← Int.cast_pow, h]
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (gaussian_conjugate_coprime_of_even y hy) hprod
  obtain ⟨w, hw⟩ := gaussian_unit_pow_surjective p hp u
  refine ⟨z * (w : GaussianInt), ?_⟩
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hw, hu]

end Catalan.Lebesgue

namespace Catalan

theorem lebesgue_q_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ p ≠ y ^ 2 + 1 := by
  intro h
  obtain ⟨hyeven, _⟩ := Lebesgue.lebesgue_solution_parity p hp hp2 x y h
  obtain ⟨z, hz⟩ := Lebesgue.exists_gaussian_root_of_solution p (hp.odd_of_ne_two hp2) x y hyeven h
  obtain ⟨v, hv, hv0, hshape⟩ := Lebesgue.gaussian_root_normalization p hp hp2 y hyeven hy z hz
  apply Lebesgue.gaussian_even_imag_real_ne_one p hp hp2 v hv hv0
  have hre := congrArg Zsqrtd.re hz
  simpa only [hshape] using hre

end Catalan
end


-- Catalan.Thaine.PrimeAssemblyReduction
section
namespace Catalan.Thaine

lemma odd_primes_no_solution_of_large
    (hlarge : ∀ (p q : ℕ), p.Prime → q.Prime → 7 ≤ p → 7 ≤ q → q < p →
      ∀ (x y : ℤ), x ≠ 0 → y ≠ 0 → x ^ p ≠ y ^ q + 1)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ p ≠ y ^ q + 1 := by
  intro h
  by_cases hpq : p = q
  · subst q
    exact cassels_equal_exponents_false p hp hp2 x y hx hy h
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hswap := solution_symm p q hpodd hqodd x y h
  rcases lt_or_gt_of_ne hpq with hpq | hqp
  · by_cases hp7 : 7 ≤ p
    · exact hlarge q p hq hp (by omega) hp7 hpq (-y) (-x)
        (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hswap
    · have hsmall : p = 3 ∨ p = 5 := by
        have hpmin := hp.two_le
        have hpmod := Nat.odd_iff.mp hpodd
        omega
      apply small_odd_prime_no_solution p q hp hq hp2 hq2 hpq _ x y hx hy h
      exact hsmall.imp_right Or.inl
  · by_cases hq7 : 7 ≤ q
    · exact hlarge p q hp hq (by omega) hq7 hqp x y hx hy h
    · have hsmall : q = 3 ∨ q = 5 := by
        have hqmin := hq.two_le
        have hqmod := Nat.odd_iff.mp hqodd
        omega
      apply small_odd_prime_no_solution q p hq hp hq2 hp2 hqp _ (-y) (-x)
        (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hswap
      exact hsmall.imp_right Or.inl

lemma prime_classification_of_odd_impossible
    (hodd : ∀ (p q : ℕ), p.Prime → q.Prime → p ≠ 2 → q ≠ 2 →
      ∀ (x y : ℤ), x ≠ 0 → y ≠ 0 → x ^ p ≠ y ^ q + 1)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (x y : ℤ) (hx : 1 < x) (hy : 1 < y) (h : x ^ p = y ^ q + 1) :
    p = 2 ∧ q = 3 ∧ x = 3 ∧ y = 2 := by
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  by_cases hp2 : p = 2
  · subst p
    by_cases hq2 : q = 2
    · subst q
      have hyzero := (Euler.sq_sub_sq_eq_one x y (by omega)).2
      omega
    · obtain ⟨hxs, hy2, hq3⟩ := koChao_p_two q hq hq2 x y hx0 hy0 h
      rcases hxs with hx3 | hxm3
      · exact ⟨rfl, hq3, hx3, hy2⟩
      · omega
  · by_cases hq2 : q = 2
    · subst q
      exact False.elim (lebesgue_q_two p hp hp2 x y hx0 hy0 h)
    · exact False.elim (hodd p q hp hq hp2 hq2 x y hx0 hy0 h)

end Catalan.Thaine
end

