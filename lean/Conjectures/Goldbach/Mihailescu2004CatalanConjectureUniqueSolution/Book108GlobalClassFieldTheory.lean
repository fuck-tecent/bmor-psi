import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book102GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book103GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book104GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book105Classical
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteAbelianClassFieldCorrespondence
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open KummerTheory
open LocalClassFieldTheory
open Reciprocity

noncomputable local instance
    finiteAbelianClassFieldCorrespondence_separableClosureAlgebra :
    Algebra ℚ (SeparableClosure ℚ) :=
  rationalSeparableClosureAlgebra

variable
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))

local instance ordinaryFixedFieldBaseQuotientFinite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K.field (le_baseField K.field)) :=
  K.finite

noncomputable local instance ordinaryFixedFieldFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K.field K.finite

noncomputable local instance ordinaryFixedFieldNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field) :=
  NumberField.of_module_finite ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) K.field)

noncomputable def ordinaryIdeleClassNormSubgroup
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    AddSubgroup
      (Additive
        (IdeleClassGroup
          (abstractFixedField
            ℚ (SeparableClosure ℚ) K.field))) := by
  exact
    (L.normSubgroup rationalIdeleClassRepresentation).map
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        K.field).symm.toAddMonoidHom

private theorem ordinaryIdeleClassNormSubgroup_eq_map
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    ordinaryIdeleClassNormSubgroup K L =
      (L.normSubgroup rationalIdeleClassRepresentation).map
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          K.field).symm.toAddMonoidHom :=
  rfl

theorem ordinaryIdeleClassNormSubgroup_eq_actualNormRange
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) K.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    letI hKfinite : Finite
        ((baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            (baseField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
            K.field (le_baseField K.field)) :=
      K.finite
    letI hLfinite : Finite
        (K.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K.field L.field L.below) :=
      L.finite
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K.field hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ)
        K.field L.field L.below hKfinite hLfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' rfl
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    letI : IsAbelianGalois F E :=
      finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois L
    ordinaryIdeleClassNormSubgroup K L =
      (OrdinaryIdeleClass.normToBase F E).range.toAddSubgroup := by
  exact
    (ordinaryIdeleClassNormSubgroup_eq_map K L).trans
      (map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
        (hKfinite := K.finite) (hfinite := L.finite)
        K.field L.field L.below L.normal)

theorem le_iff_ordinaryIdeleClassNormSubgroup_le
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    L₁ ≤ L₂ ↔
      ordinaryIdeleClassNormSubgroup K L₂ ≤
        ordinaryIdeleClassNormSubgroup K L₁ := by
  let e :
      KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field ≃+
        Additive (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) :=
    (rationalAbstractFixedFieldIdeleClassEquivFixed
      (hfinite := K.finite) K.field).symm
  let f :
      KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field →+
        Additive (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) :=
    e.toAddMonoidHom
  have hf : Function.Injective f := e.injective
  let S₂ := L₂.normSubgroup rationalIdeleClassRepresentation
  let S₁ := L₁.normSubgroup rationalIdeleClassRepresentation
  have h₂ : ordinaryIdeleClassNormSubgroup K L₂ = S₂.map f :=
    ordinaryIdeleClassNormSubgroup_eq_map K L₂
  have h₁ : ordinaryIdeleClassNormSubgroup K L₁ = S₁.map f :=
    ordinaryIdeleClassNormSubgroup_eq_map K L₁
  have htransport :
      (S₂.map f ≤ S₁.map f) ↔
        (ordinaryIdeleClassNormSubgroup K L₂ ≤
          ordinaryIdeleClassNormSubgroup K L₁) :=
    Iff.of_eq (congrArg₂
      (fun A B : AddSubgroup (Additive (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) K.field))) => A ≤ B)
      h₂.symm h₁.symm)
  exact
    (FiniteAbelianSubextension.le_iff_normSubgroup_le
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      K L₁ L₂).trans
        ((AddSubgroup.map_le_map_iff_of_injective hf).symm.trans htransport)

theorem ordinaryIdeleClassNormSubgroup_injective
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Function.Injective
      (ordinaryIdeleClassNormSubgroup K) := by
  intro L₁ L₂ h
  apply le_antisymm
  · exact
      (le_iff_ordinaryIdeleClassNormSubgroup_le
        K L₁ L₂).2 h.ge
  · exact
      (le_iff_ordinaryIdeleClassNormSubgroup_le
        K L₂ L₁).2 h.le

theorem ordinaryIdeleClassNormSubgroup_compositum
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    ordinaryIdeleClassNormSubgroup K (L₁.compositum L₂) =
      ordinaryIdeleClassNormSubgroup K L₁ ⊓
        ordinaryIdeleClassNormSubgroup K L₂ := by
  let e :
      Additive (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K.field
  let f :
      KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field →+
        Additive (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) :=
    e.symm.toAddMonoidHom
  have hf : Function.Injective f := e.symm.injective
  calc
    ordinaryIdeleClassNormSubgroup K (L₁.compositum L₂) =
        ((L₁.compositum L₂).normSubgroup
          rationalIdeleClassRepresentation).map
            f :=
      ordinaryIdeleClassNormSubgroup_eq_map K (L₁.compositum L₂)
    _ = ((L₁.normSubgroup rationalIdeleClassRepresentation) ⊓
          (L₂.normSubgroup rationalIdeleClassRepresentation)).map
            f :=
      congrArg
        (fun H : AddSubgroup
            (KummerTheory.ambientFixedAddSubgroup
              rationalIdeleClassRepresentation K.field) =>
          AddSubgroup.map
            (N := Additive (IdeleClassGroup
              (abstractFixedField ℚ (SeparableClosure ℚ) K.field))) f H)
        (FiniteAbelianSubextension.normSubgroup_compositum
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          K L₁ L₂)
    _ = (L₁.normSubgroup rationalIdeleClassRepresentation).map
          f ⊓
        (L₂.normSubgroup rationalIdeleClassRepresentation).map
          f :=
      AddSubgroup.map_inf
        (G := KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field)
        (N := Additive (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field)))
        (H := L₁.normSubgroup rationalIdeleClassRepresentation)
        (K := L₂.normSubgroup rationalIdeleClassRepresentation)
        (f := f) (hf := hf)
    _ = ordinaryIdeleClassNormSubgroup K L₁ ⊓
        ordinaryIdeleClassNormSubgroup K L₂ :=
      congrArg₂ (fun A B => A ⊓ B)
        (ordinaryIdeleClassNormSubgroup_eq_map K L₁).symm
        (ordinaryIdeleClassNormSubgroup_eq_map K L₂).symm

theorem ordinaryIdeleClassNormSubgroup_intersection
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    ordinaryIdeleClassNormSubgroup K (L₁.intersection L₂) =
      ordinaryIdeleClassNormSubgroup K L₁ ⊔
        ordinaryIdeleClassNormSubgroup K L₂ := by
  let e :
      Additive (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K.field
  let f :
      KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field →+
        Additive (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) :=
    e.symm.toAddMonoidHom
  calc
    ordinaryIdeleClassNormSubgroup K (L₁.intersection L₂) =
        ((L₁.intersection L₂).normSubgroup
          rationalIdeleClassRepresentation).map
            f :=
      ordinaryIdeleClassNormSubgroup_eq_map K (L₁.intersection L₂)
    _ = ((L₁.normSubgroup rationalIdeleClassRepresentation) ⊔
          (L₂.normSubgroup rationalIdeleClassRepresentation)).map
            f :=
      congrArg
        (fun H : AddSubgroup
            (KummerTheory.ambientFixedAddSubgroup
              rationalIdeleClassRepresentation K.field) =>
          AddSubgroup.map
            (N := Additive (IdeleClassGroup
              (abstractFixedField ℚ (SeparableClosure ℚ) K.field))) f H)
        (FiniteAbelianSubextension.normSubgroup_intersection
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          K L₁ L₂)
    _ = (L₁.normSubgroup rationalIdeleClassRepresentation).map
          f ⊔
        (L₂.normSubgroup rationalIdeleClassRepresentation).map
          f :=
      AddSubgroup.map_sup
        (G := KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field)
        (N := Additive (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field)))
        (H := L₁.normSubgroup rationalIdeleClassRepresentation)
        (K := L₂.normSubgroup rationalIdeleClassRepresentation)
        (f := f)
    _ = ordinaryIdeleClassNormSubgroup K L₁ ⊔
        ordinaryIdeleClassNormSubgroup K L₂ :=
      congrArg₂ (fun A B => A ⊔ B)
        (ordinaryIdeleClassNormSubgroup_eq_map K L₁).symm
        (ordinaryIdeleClassNormSubgroup_eq_map K L₂).symm

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceCyclotomicFrobeniusLift
section
open AlgebraicNumberTheory.Valuations
open AlgebraicNumberTheory
open HilbertRamification
open ClassFormation
open NumberField IsDedekindDomain
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

local instance rationalCyclotomicFrobeniusLiftPrimePowerNumberField
    (p : Nat.Primes) (k : ℕ) :
    NumberField (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicFrobeniusLiftPrimePowerFiniteDimensional
    (p : Nat.Primes) (k : ℕ) :
    FiniteDimensional ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicFrobeniusLiftPrimePowerIsAbelianGalois
    (p : Nat.Primes) (k : ℕ) :
    IsAbelianGalois ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicLevelIsAbelianGalois
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

noncomputable local instance
    rationalCyclotomicFrobeniusLiftLevelFiniteDimensional
    (m : ℕ+) :
    FiniteDimensional ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional m

noncomputable local instance
    rationalCyclotomicFrobeniusLiftLevelIsAbelianGalois
    (m : ℕ+) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicLevelIsAbelianGalois m

variable
    {K L Ω : Type}
    [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω]
    [IsScalarTower K L Ω] [Normal K L]

noncomputable def absoluteValueDecompositionGroupRestrictionHom
    (wΩ : AbsoluteValue Ω ℝ) :
    absoluteValueDecompositionGroup K wΩ →*
      absoluteValueDecompositionGroup K
        (wΩ.comp (f := algebraMap L Ω)
          (algebraMap L Ω).injective) where
  toFun τ :=
    ⟨AlgEquiv.restrictNormalHom
        (F := K) (K₁ := Ω) L τ.1,
      by
        intro x
        change
          wΩ
              (algebraMap L Ω
                ((AlgEquiv.restrictNormalHom
                  (F := K) (K₁ := Ω) L τ.1) x)) < 1 ↔
            wΩ (algebraMap L Ω x) < 1
        change
          wΩ
              (algebraMap L Ω
                ((AlgEquiv.restrictNormal τ.1 L) x)) < 1 ↔
            wΩ (algebraMap L Ω x) < 1
        rw [AlgEquiv.restrictNormal_commutes]
        exact τ.2 (algebraMap L Ω x)⟩
  map_one' := by
    apply Subtype.ext
    exact
      map_one
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := Ω) L)
  map_mul' τ η := by
    apply Subtype.ext
    exact
      map_mul
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := Ω) L) τ.1 η.1

theorem absoluteValueDecompositionGroupRestrictionHom_surjective
    [IsGalois K Ω]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (wΩ : AbsoluteValueExtension vK Ω) :
    Function.Surjective
      (absoluteValueDecompositionGroupRestrictionHom
        (K := K) (L := L) (Ω := Ω) wΩ.1) := by
  intro σ
  have hσ :
      σ.1 ∈
        (absoluteValueDecompositionGroup K wΩ.1).map
          (AlgEquiv.restrictNormalHom
            (F := K) (K₁ := Ω) L) := by
    rw [
      absoluteValueDecompositionGroup_map_restrictNormalHom
        (F := K) (E := Ω) (M := L) vK hvK wΩ]
    exact σ.2
  obtain ⟨τ, hτ, hτσ⟩ := hσ
  refine ⟨⟨τ, hτ⟩, ?_⟩
  apply Subtype.ext
  exact hτσ

theorem
    infiniteGlobalArtinMonoidHom_finitePlaceIdele_mem_absoluteValueDecompositionGroup
    {F A : Type}
    [Field F] [NumberField F]
    [Field A] [Algebra F A] [IsAbelianGalois F A]
    (v : HeightOneSpectrum (𝓞 F))
    (wA : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) A)
    (x : (v.adicCompletion F)ˣ) :
    infiniteGlobalArtinMonoidHom F A
        (IdeleGroup.finitePlaceIdele v x) ∈
      absoluteValueDecompositionGroup F wA.1 := by
  rw [mem_absoluteValueDecompositionGroup_iff]
  intro y
  let M : IntermediateField F A :=
    IntermediateField.adjoin F {y}
  let : FiniteDimensional F M :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral y)
  let E :
      FiniteGaloisIntermediateField F A :=
    { toIntermediateField :=
        IntermediateField.normalClosure F M A
      finiteDimensional :=
        normalClosure.is_finiteDimensional F M A
      isGalois :=
        IsGalois.normalClosure F M A }
  let : NumberField E :=
    NumberField.of_module_finite F E
  let : IsAbelianGalois F E :=
    IsAbelianGalois.of_algHom
      (E : IntermediateField F A).val
  let vF :=
    NumberField.HeightOneSpectrum.adicAbv F v
  let wE : AbsoluteValueExtension vF E :=
    restrictAbsoluteValueExtensionToIntermediate
      vF wA E
  have hyM : y ∈ M :=
    IntermediateField.subset_adjoin
      (F := F) (S := {y}) (by rfl)
  have hyE : y ∈ E.toIntermediateField :=
    IntermediateField.le_normalClosure M hyM
  have hrestriction :
      AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom F A
            (IdeleGroup.finitePlaceIdele v x)) =
        chosenFinitePlaceArtinMonoidHom
          (K := F) (L := E) v x := by
    rw [
      restrictNormalHom_infiniteGlobalArtinMonoidHom,
      globalArtinMonoidHom_finitePlaceIdele]
  have hchosen :
      AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom F A
            (IdeleGroup.finitePlaceIdele v x)) ∈
        finitePlaceDecompositionGroup
          (K := F) (L := E) v := by
    rw [←
      chosenFinitePlaceArtinMonoidHom_range
        (K := F) (L := E) v]
    exact ⟨x, hrestriction.symm⟩
  have hrestricted :
      AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom F A
            (IdeleGroup.finitePlaceIdele v x)) ∈
        absoluteValueDecompositionGroup F wE.1 := by
    rw [←
      absoluteValueDecompositionGroup_eq_of_exactExtensions_of_isMulCommutative
        vF
        (RayClass.adicAbv_isNontrivial v)
        (chosenFinitePlaceExtension (L := E) v)
        wE]
    exact hchosen
  have hvalue :=
    (mem_absoluteValueDecompositionGroup_iff F wE.1 _).1
      hrestricted ⟨y, hyE⟩
  have hcommutes :
      (((AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom F A
            (IdeleGroup.finitePlaceIdele v x))) ⟨y, hyE⟩ : E) : A) =
        infiniteGlobalArtinMonoidHom F A
          (IdeleGroup.finitePlaceIdele v x) y :=
    AlgEquiv.restrictNormal_commutes
      (infiniteGlobalArtinMonoidHom F A
        (IdeleGroup.finitePlaceIdele v x)) E ⟨y, hyE⟩
  simpa only [wE, restrictAbsoluteValueExtensionToIntermediate_apply,
    hcommutes] using hvalue

section FiniteCyclotomicBaseChange

variable
    {F : Type*} [Field F] [NumberField F]

noncomputable def
    numberFieldCyclotomicZHatFiniteCompositumRestriction
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Gal(numberFieldCyclotomicZHatFiniteCompositum F E / F) →*
      Gal(E / ℚ) := by
  letI : Normal ℚ E := E.isGalois.to_normal
  exact
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ E F
        (numberFieldCyclotomicZHatFiniteCompositum F E)

theorem
    numberFieldCyclotomicZHatFiniteCompositumRestriction_injective
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Function.Injective
      (numberFieldCyclotomicZHatFiniteCompositumRestriction
        (F := F) E) := by
  let : Normal ℚ E := E.isGalois.to_normal
  let C :=
    numberFieldCyclotomicZHatFiniteCompositum F E
  let : Algebra ℚ C := C.algebra'
  let : Algebra F C :=
    numberFieldCyclotomicZHatFiniteCompositum_algebra F E
  let : IsScalarTower ℚ F C :=
    numberFieldCyclotomicZHatFiniteCompositum_scalarTower F E
  let : Algebra E C :=
    rationalCyclotomicZHatFiniteLayerCompositum_algebra F E
  let : IsScalarTower ℚ E C :=
    rationalCyclotomicZHatFiniteLayerCompositum_scalarTower F E
  let A : IntermediateField ℚ C :=
    (numberFieldInRationalSeparableClosure F).restrict
      (show
        numberFieldInRationalSeparableClosure F ≤ C from
        le_sup_left)
  let B : IntermediateField ℚ C :=
    (IntermediateField.lift E.toIntermediateField).restrict
      (show
        IntermediateField.lift E.toIntermediateField ≤ C from
        le_sup_right)
  let : Algebra ℚ B := B.algebra'
  let eF : F ≃ₐ[ℚ] A :=
    (numberFieldSeparableClosureEmbedding F).equivFieldRange.trans
      (IntermediateField.restrictAlgEquiv le_sup_left)
  let eE : E ≃ₐ[ℚ] B :=
    (IntermediateField.liftAlgEquiv E.toIntermediateField).trans
      (IntermediateField.restrictAlgEquiv le_sup_right)
  let : Normal ℚ B := Normal.of_algEquiv eE
  have hsup : B ⊔ A = ⊤ := by
    apply IntermediateField.lift_injective C
    rw [IntermediateField.lift_sup,
      IntermediateField.lift_restrict,
      IntermediateField.lift_restrict,
      IntermediateField.lift_top]
    exact sup_comm _ _
  let rB :
      (C ≃ₐ[A] C) →* (B ≃ₐ[ℚ] B) :=
    IntermediateField.restrictRestrictAlgEquivMapHom ℚ B A C
  have hrB : Function.Injective rB :=
    IntermediateField.restrictRestrictAlgEquivMapHom_injective
      B A hsup
  have heF (x : F) :
      algebraMap F C x = algebraMap A C (eF x) := by
    apply Subtype.ext
    rfl
  let changeBase :
      (C ≃ₐ[F] C) →* (C ≃ₐ[A] C) :=
    { toFun := fun σ =>
        { σ.toRingEquiv with
          commutes' := by
            intro y
            have hy :
                algebraMap F C (eF.symm y) =
                  algebraMap A C y := by
              simpa using heF (eF.symm y)
            rw [← hy]
            change σ (algebraMap F C (eF.symm y)) =
              algebraMap F C (eF.symm y)
            exact σ.commutes _ }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hchangeBase : Function.Injective changeBase := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun f : C ≃ₐ[A] C => f x) hστ
  let transportE : Gal(E / ℚ) →* (B ≃ₐ[ℚ] B) :=
    (AlgEquiv.autCongr eE).toMonoidHom
  have raw_restriction_commutes
      (σ : C ≃ₐ[F] C) (x : E) :
      (eE
          (numberFieldCyclotomicZHatFiniteCompositumRestriction
            (F := F) E σ x) : C) =
        σ (eE x : C) := by
    change
      algebraMap E C
          (numberFieldCyclotomicZHatFiniteCompositumRestriction
            (F := F) E σ x) =
        σ (algebraMap E C x)
    change
      algebraMap E C
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ C σ) E) x) =
        (MulSemiringAction.toAlgEquiv ℚ C σ)
          (algebraMap E C x)
    exact
      AlgEquiv.restrictNormal_commutes
        (MulSemiringAction.toAlgEquiv ℚ C σ) E x
  have hcomm (σ : C ≃ₐ[F] C) :
      transportE
          (numberFieldCyclotomicZHatFiniteCompositumRestriction
            (F := F) E σ) =
        rB (changeBase σ) := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := eE.surjective x
    apply Subtype.ext
    have hBrestrict :
        (rB (changeBase σ) (eE y) : C) =
          changeBase σ (eE y : C) := by
      exact
        IntermediateField.restrictRestrictAlgEquivMapHom_apply
          B A (changeBase σ) (eE y)
    calc
      (transportE
            (numberFieldCyclotomicZHatFiniteCompositumRestriction
              (F := F) E σ) (eE y) : C) =
          (eE
            (numberFieldCyclotomicZHatFiniteCompositumRestriction
              (F := F) E σ y) : C) := by
        change
          ((eE.symm.trans
            ((numberFieldCyclotomicZHatFiniteCompositumRestriction
              (F := F) E σ).trans eE)) (eE y) : C) =
            (eE
              (numberFieldCyclotomicZHatFiniteCompositumRestriction
                (F := F) E σ y) : C)
        simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
      _ = σ (eE y : C) := raw_restriction_commutes σ y
      _ = changeBase σ (eE y : C) := rfl
      _ = (rB (changeBase σ) (eE y) : C) := hBrestrict.symm
  intro σ τ hστ
  apply hchangeBase
  apply hrB
  rw [← hcomm σ, ← hcomm τ, hστ]

noncomputable def
    numberFieldCyclotomicZHatFiniteCompositumGalEquivFixingSubgroup
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Gal(numberFieldCyclotomicZHatFiniteCompositum F E / F) ≃*
      (numberFieldCyclotomicZHatFiniteIntersection F E).fixingSubgroup := by
  letI : Normal ℚ E := E.isGalois.to_normal
  let r :=
    numberFieldCyclotomicZHatFiniteCompositumRestriction
      (F := F) E
  let eRange :
      Gal(numberFieldCyclotomicZHatFiniteCompositum F E / F) ≃*
        r.range :=
    MulEquiv.ofBijective r.rangeRestrict
      ⟨fun σ τ h =>
          numberFieldCyclotomicZHatFiniteCompositumRestriction_injective
            (F := F) E (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩
  have hrange :
      r.range =
        (numberFieldCyclotomicZHatFiniteIntersection F E).fixingSubgroup := by
    simpa only [r,
      numberFieldCyclotomicZHatFiniteCompositumRestriction] using
      (numberFieldCyclotomicZHatFiniteCompositum_restriction_range
        (K := F) E)
  exact
    eRange.trans
      (MulEquiv.subgroupCongr hrange)

theorem
    numberFieldCyclotomicZHatFiniteCompositum_galois_card
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Nat.card
        (Gal(numberFieldCyclotomicZHatFiniteCompositum F E / F)) =
      Nat.card
        (numberFieldCyclotomicZHatFiniteIntersection F E).fixingSubgroup :=
  Nat.card_congr
    (numberFieldCyclotomicZHatFiniteCompositumGalEquivFixingSubgroup
      (F := F) E).toEquiv

end FiniteCyclotomicBaseChange

theorem numberFieldCyclotomicZHatCompositumRestriction_range
    (F : Type*) [Field F] [NumberField F] :
    (numberFieldCyclotomicZHatCompositumRestriction F).range =
      ((numberFieldCyclotomicZHatIntersection F).restrict
        (show
          numberFieldCyclotomicZHatIntersection F ≤
            rationalCyclotomicZHatField from
          by
            dsimp only [numberFieldCyclotomicZHatIntersection]
            exact inf_le_right)).fixingSubgroup := by
  let C := numberFieldCyclotomicZHatCompositum F
  let : Algebra ℚ C := C.algebra'
  let : Algebra F C :=
    numberFieldCyclotomicZHatCompositum_algebra F
  let : IsScalarTower ℚ F C :=
    numberFieldCyclotomicZHatCompositum_scalarTower F
  let : Algebra rationalCyclotomicZHatField C :=
    rationalCyclotomicZHatCompositum_algebra F
  let : IsScalarTower ℚ rationalCyclotomicZHatField C :=
    rationalCyclotomicZHatCompositum_scalarTower F
  let : Normal ℚ rationalCyclotomicZHatField :=
    rationalCyclotomicZHatField_normal
  let eF : F →ₐ[ℚ] C :=
    numberFieldCyclotomicZHatCompositumEmbedding F
  let eT : rationalCyclotomicZHatField →ₐ[ℚ] C :=
    rationalCyclotomicZHatCompositumEmbedding F
  let r := numberFieldCyclotomicZHatCompositumRestriction F
  have hIntersection_le :
      numberFieldCyclotomicZHatIntersection F ≤
        rationalCyclotomicZHatField := by
    change
      numberFieldInRationalSeparableClosure F ⊓
          rationalCyclotomicZHatField ≤
        rationalCyclotomicZHatField
    exact inf_le_right
  let J : IntermediateField ℚ rationalCyclotomicZHatField :=
    (numberFieldCyclotomicZHatIntersection F).restrict
      hIntersection_le
  have eF_eq_algebraMap (y : F) :
      eF y = algebraMap F C y := by
    rfl
  have restriction_commutes
      (τ : C ≃ₐ[F] C) (z : rationalCyclotomicZHatField) :
      eT (r τ z) = τ (eT z) := by
    change
      algebraMap rationalCyclotomicZHatField C (r τ z) =
        τ (algebraMap rationalCyclotomicZHatField C z)
    change
      algebraMap rationalCyclotomicZHatField C
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ C τ)
            rationalCyclotomicZHatField) z) =
        (MulSemiringAction.toAlgEquiv ℚ C τ)
          (algebraMap rationalCyclotomicZHatField C z)
    exact
      AlgEquiv.restrictNormal_commutes
        (MulSemiringAction.toAlgEquiv ℚ C τ)
        rationalCyclotomicZHatField z
  have hJ (x : rationalCyclotomicZHatField) :
      x ∈ J ↔ eT x ∈ eF.fieldRange := by
    change
      x ∈ (numberFieldCyclotomicZHatIntersection F).restrict
          hIntersection_le ↔
        eT x ∈ eF.fieldRange
    rw [IntermediateField.mem_restrict]
    change
      x.1 ∈
          numberFieldInRationalSeparableClosure F ⊓
            rationalCyclotomicZHatField ↔
        eT x ∈ eF.fieldRange
    rw [IntermediateField.mem_inf]
    simp only [x.2, and_true]
    change
      x.1 ∈ (numberFieldSeparableClosureEmbedding F).fieldRange ↔
        eT x ∈ eF.fieldRange
    rw [AlgHom.mem_fieldRange, AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      change numberFieldSeparableClosureEmbedding F y = x.1
      exact hy
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change numberFieldSeparableClosureEmbedding F y = x.1
      exact congrArg Subtype.val hy
  have hfixedField :
      IntermediateField.fixedField r.range = J := by
    ext x
    rw [IntermediateField.mem_fixedField_iff]
    rw [hJ]
    constructor
    · intro hx
      have hfixed :
          ∀ τ : C ≃ₐ[F] C, τ (eT x) = eT x := by
        intro τ
        have hxτ : r τ x = x :=
          hx (r τ) ⟨τ, rfl⟩
        have hrestrict :
            eT (r τ x) = τ (eT x) := by
          exact restriction_commutes τ x
        exact hrestrict.symm.trans (congrArg eT hxτ)
      have hmem :
          eT x ∈ Set.range (algebraMap F C) :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed
          (eT x)).2 hfixed
      rw [AlgHom.mem_fieldRange]
      obtain ⟨y, hy⟩ := hmem
      exact ⟨y, (eF_eq_algebraMap y).trans hy⟩
    · intro hx σ hσ
      obtain ⟨τ, rfl⟩ := hσ
      rw [AlgHom.mem_fieldRange] at hx
      obtain ⟨y, hy⟩ := hx
      apply eT.injective
      have hrestrict :
          eT (r τ x) = τ (eT x) := by
        exact restriction_commutes τ x
      calc
        eT (r τ x) = τ (eT x) := hrestrict
        _ = τ (eF y) := congrArg τ hy.symm
        _ = eF y := by
          rw [eF_eq_algebraMap]
          exact τ.commutes y
        _ = eT x := hy
  let H : ClosedSubgroup
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
    { toSubgroup := r.range
      isClosed' := by
        change IsClosed (Set.range r)
        have hrClosed :
            IsClosed
              (Set.range
                (numberFieldCyclotomicZHatCompositumRestriction F)) :=
          (isCompact_range
            (numberFieldCyclotomicZHatCompositumRestriction_continuous F)).isClosed
        simpa only [r] using hrClosed }
  change r.range = J.fixingSubgroup
  calc
    r.range =
        (IntermediateField.fixedField r.range).fixingSubgroup :=
      (by
        have hH := InfiniteGalois.fixingSubgroup_fixedField H
        change
          (IntermediateField.fixedField r.range).fixingSubgroup =
            r.range at hH
        exact hH.symm)
    _ = J.fixingSubgroup :=
      congrArg
        (fun E : IntermediateField ℚ rationalCyclotomicZHatField =>
          E.fixingSubgroup)
        hfixedField

noncomputable def numberFieldCyclotomicZHatCompositumCoordinate
    (F : Type*) [Field F] [NumberField F] :
    Gal(numberFieldCyclotomicZHatCompositum F / F) →*
      Multiplicative ZHat :=
  rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom.comp
    (numberFieldCyclotomicZHatCompositumRestriction F)

theorem numberFieldCyclotomicZHatCompositumCoordinate_injective
    (F : Type*) [Field F] [NumberField F] :
    Function.Injective
      (numberFieldCyclotomicZHatCompositumCoordinate F) :=
  rationalCyclotomicZHatFieldGalEquivZHat.injective.comp
    (numberFieldCyclotomicZHatCompositumRestriction_injective F)

noncomputable instance
    numberFieldCyclotomicZHatCompositumGal_isMulTorsionFree
    (F : Type*) [Field F] [NumberField F] :
    IsMulTorsionFree
      (Gal(numberFieldCyclotomicZHatCompositum F / F)) :=
  Function.Injective.isMulTorsionFree
    (numberFieldCyclotomicZHatCompositumCoordinate F)
    (numberFieldCyclotomicZHatCompositumCoordinate_injective F)

theorem
    numberFieldCyclotomicZHatCompositumCoordinate_range_toAddSubgroup
    (F : Type*) [Field F] [NumberField F] :
    (numberFieldCyclotomicZHatCompositumCoordinate F).range.toAddSubgroup' =
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree F)).toAddMonoidHom.range := by
  rw [numberFieldCyclotomicZHatCompositumCoordinate,
    MonoidHom.range_comp,
    numberFieldCyclotomicZHatCompositumRestriction_range]
  exact
    rationalCyclotomicZHatFieldGal_fixingSubgroup_image_eq_mulNat_range
      F

theorem exists_positiveZHatDegree_lift_of_surjective
    {D A : Type*} [Group D] [Group A]
    (restriction : D →* A)
    (hrestriction : Function.Surjective restriction)
    (degree : D →* Multiplicative ZHat)
    (hdegree :
      ((restriction.ker.map degree).toAddSubgroup').index ≠ 0)
    (σ : A) :
    ∃ τ : D,
      restriction τ = σ ∧
        ∃ n : ℕ, 0 < n ∧
          degree τ =
            (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
  obtain ⟨s, hs⟩ := hrestriction σ
  let H : AddSubgroup ZHat :=
    (restriction.ker.map degree).toAddSubgroup'
  obtain ⟨n, hn, hmem⟩ :=
    exists_positive_nsmul_one_sub_mem_of_index_ne_zero
      H hdegree (Multiplicative.toAdd (degree s))
  have hcorrection :
      n • (1 : ZHat) -
          Multiplicative.toAdd (degree s) ∈ H := by
    simpa only [neg_sub] using H.neg_mem hmem
  rw [Subgroup.mem_toAddSubgroup'] at hcorrection
  obtain ⟨k, hk, hdk⟩ := hcorrection
  refine ⟨s * k, ?_, ⟨n, hn, ?_⟩⟩
  · rw [map_mul, hs]
    change restriction k = 1 at hk
    rw [hk, mul_one]
  · apply Multiplicative.ext
    rw [map_mul]
    rw [toAdd_mul, toAdd_pow, toAdd_ofAdd]
    have hdk' := congrArg Multiplicative.toAdd hdk
    rw [toAdd_ofAdd] at hdk'
    rw [hdk']
    abel

theorem MonoidHom.ext_of_eq_on_finitePrimaryComponents
    {G A : Type*}
    [CommGroup G] [Finite G]
    [CommGroup A]
    (f g : G →* A)
    (hprimary :
      ∀ (p : ℕ) (_hp : Fact p.Prime)
        (x : CommGroup.primaryComponent G p),
        f x = g x) :
    f = g := by
  classical
  let sylowFintype (p : ℕ) : Fintype (Sylow p G) :=
    Fintype.ofFinite _
  let e :
      (∀ p : (Nat.card G).primeFactors,
        ∀ P : Sylow p.1 G, P) ≃* G :=
    Sylow.directProductOfNormal
      (G := G)
      (fun P =>
        Subgroup.normal_of_isMulCommutative
          (P : Subgroup G))
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy :
      y =
        ∏ p : (Nat.card G).primeFactors,
          ∏ P : Sylow p.1 G,
            Pi.mulSingle p
              (Pi.mulSingle P (y p P)) := by
    calc
      y =
          ∏ p : (Nat.card G).primeFactors,
            Pi.mulSingle p (y p) :=
        (Finset.univ_prod_mulSingle y).symm
      _ =
          ∏ p : (Nat.card G).primeFactors,
            Pi.mulSingle p
              (∏ P : Sylow p.1 G,
                Pi.mulSingle P (y p P)) := by
        apply Finset.prod_congr rfl
        intro p _
        rw [Finset.univ_prod_mulSingle]
      _ =
          ∏ p : (Nat.card G).primeFactors,
            ∏ P : Sylow p.1 G,
              Pi.mulSingle p
                (Pi.mulSingle P (y p P)) := by
        apply Finset.prod_congr rfl
        intro p _
        exact
          map_prod
            (MonoidHom.mulSingle
              (fun q : (Nat.card G).primeFactors =>
                ∀ Q : Sylow q.1 G, Q) p)
            (fun P : Sylow p.1 G =>
              Pi.mulSingle P (y p P)) Finset.univ
  have hfactor
      (p : (Nat.card G).primeFactors)
      (P : Sylow p.1 G) :
      f (e (Pi.mulSingle p
          (Pi.mulSingle P (y p P)))) =
        g (e (Pi.mulSingle p
          (Pi.mulSingle P (y p P)))) := by
    let hpFact : Fact (Nat.Prime p.1) :=
      ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let u :
        ∀ q : (Nat.card G).primeFactors,
          ∀ Q : Sylow q.1 G, Q :=
      Pi.mulSingle p
        (Pi.mulSingle P (y p P))
    let z : G := e u
    have hz :
        z ∈ CommGroup.primaryComponent G p.1 := by
      obtain ⟨n, hn⟩ :=
        P.isPGroup' (y p P)
      refine ⟨n, ?_⟩
      have hu : u ^ p.1 ^ n = 1 := by
        dsimp only [u]
        rw [← Pi.mulSingle_pow,
          ← Pi.mulSingle_pow,
          hn,
          Pi.mulSingle_one,
          Pi.mulSingle_one]
      calc
        z ^ p.1 ^ n = e (u ^ p.1 ^ n) := by
          exact (map_pow e u (p.1 ^ n)).symm
        _ = e 1 := by rw [hu]
        _ = 1 := map_one e
    exact
      hprimary p.1 hpFact
        ⟨z, hz⟩
  rw [hy]
  simp only [map_prod, hfactor]

theorem zHatToPadicInt_surjective
    (p : Nat.Primes) :
    Function.Surjective (zHatToPadicInt p) := by
  classical
  intro x
  let y : ProfiniteIntegerPrimeProduct :=
    Pi.single p x
  obtain ⟨z, hz⟩ :=
    zHatToProfiniteIntegerPrimeProduct_surjective y
  refine ⟨z, ?_⟩
  have hp := congrFun hz p
  simpa only [zHatToProfiniteIntegerPrimeProduct_apply,
    y, Pi.single_eq_same] using hp

noncomputable def rationalCyclotomicPadicCoordinate
    (p : Nat.Primes) :
    (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) →ₜ*
      Multiplicative ℤ_[p.1] := by
  let pCoordinate :
      Multiplicative ZHat →ₜ*
        Multiplicative ℤ_[p.1] :=
    ⟨AddMonoidHom.toMultiplicative
        (zHatToPadicInt p).toAddMonoidHom,
      continuous_ofAdd.comp
        ((continuous_zHatToPadicInt p).comp
          continuous_toAdd)⟩
  exact
    pCoordinate.comp
      (ContinuousMonoidHom.toContinuousMonoidHom
        rationalCyclotomicZHatFieldGalEquivZHat)

@[simp]
theorem rationalCyclotomicPadicCoordinate_apply
    (p : Nat.Primes)
    (σ :
      rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :
    Multiplicative.toAdd
        (rationalCyclotomicPadicCoordinate p σ) =
      zHatToPadicInt p
        (Multiplicative.toAdd
          (rationalCyclotomicZHatFieldGalEquivZHat σ)) :=
  rfl

noncomputable def
    numberFieldCyclotomicPadicDecompositionCoordinate
    (F : Type) [Field F] [NumberField F]
    (wC : AbsoluteValue
      (numberFieldCyclotomicZHatCompositum F) ℝ)
    (p : Nat.Primes) :
    absoluteValueDecompositionGroup F wC →ₜ*
      Multiplicative ℤ_[p.1] where
  toMonoidHom :=
    (rationalCyclotomicPadicCoordinate p).toMonoidHom.comp
      ((numberFieldCyclotomicZHatCompositumRestriction F).comp
        (absoluteValueDecompositionGroup F wC).subtype)
  continuous_toFun :=
    (rationalCyclotomicPadicCoordinate p).continuous_toFun.comp
      ((numberFieldCyclotomicZHatCompositumRestriction_continuous
        (K := F)).comp continuous_subtype_val)

@[simp]
theorem numberFieldCyclotomicPadicDecompositionCoordinate_apply
    (F : Type) [Field F] [NumberField F]
    (wC : AbsoluteValue
      (numberFieldCyclotomicZHatCompositum F) ℝ)
    (p : Nat.Primes)
    (σ : absoluteValueDecompositionGroup F wC) :
    numberFieldCyclotomicPadicDecompositionCoordinate
        F wC p σ =
      rationalCyclotomicPadicCoordinate p
        (numberFieldCyclotomicZHatCompositumRestriction F σ.1) :=
  rfl

theorem
    numberFieldCyclotomicPadicDecompositionCoordinate_infiniteGlobalArtin
    (F : Type) [Field F] [NumberField F]
    (wC : AbsoluteValue
      (numberFieldCyclotomicZHatCompositum F) ℝ)
    (p : Nat.Primes) (a : IdeleGroup F)
    (ha :
      infiniteGlobalArtinMonoidHom F
          (numberFieldCyclotomicZHatCompositum F) a ∈
        absoluteValueDecompositionGroup F wC) :
    numberFieldCyclotomicPadicDecompositionCoordinate
        F wC p
        ⟨infiniteGlobalArtinMonoidHom F
          (numberFieldCyclotomicZHatCompositum F) a, ha⟩ =
      Multiplicative.ofAdd
        (zHatToPadicInt p
          (Multiplicative.toAdd
            (rationalCyclotomicZHatIdeleValue
              (IdeleGroup.norm ℚ F a)))) := by
  apply Multiplicative.ext
  rw [
    numberFieldCyclotomicPadicDecompositionCoordinate_apply,
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom,
    rationalCyclotomicPadicCoordinate_apply,
    rationalCyclotomicZHatIdeleValue_apply]
  rfl

theorem
    numberFieldCyclotomicPadicDecompositionCoordinate_range_isClosed
    (F : Type) [Field F] [NumberField F]
    (wC : AbsoluteValue
      (numberFieldCyclotomicZHatCompositum F) ℝ)
    (p : Nat.Primes) :
    IsClosed
      ((numberFieldCyclotomicPadicDecompositionCoordinate
        F wC p).range :
        Set (Multiplicative ℤ_[p.1])) := by
  let :
      CompactSpace
        (absoluteValueDecompositionGroup F wC) :=
    isCompact_iff_compactSpace.mp
      (absoluteValueDecompositionGroup_isClosed F wC).isCompact
  rw [MonoidHom.coe_range]
  exact
    (isCompact_range
      (numberFieldCyclotomicPadicDecompositionCoordinate
        F wC p).continuous_toFun).isClosed

theorem
    rationalCyclotomicCharacterPrimeProduct_finitePlaceIdele_principalComponent_toZModPow
    (p q : Nat.Primes) (k d : ℕ) (x : ℚˣ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField
            (IdeleGroup.finitePlaceIdele
              (RayClass.rationalPrime q)
              ((IdeleGroup.finiteComponent
                (RayClass.rationalPrime q)
                (IdeleGroup.principalIdele ℚ x)) ^ d))) p) =
      (rationalCyclotomicPrincipalFinitePlaceCharacter
        p k x q) ^ d := by
  have hprime :
      RayClass.rationalPrime q =
        ((Rat.HeightOneSpectrum.primesEquiv
          (R := NumberField.RingOfIntegers ℚ)).symm q) := by
    rfl
  rw [
    rationalCyclotomicGlobalArtin_character_toZModPow,
    globalArtinMonoidHom_finitePlaceIdele,
    hprime,
    map_pow,
    map_pow]
  exact
    congrArg (fun u => u ^ d)
      (rationalCyclotomicPrincipalFinitePlaceCharacter_chosenArtin_spec
        p k x q).symm

theorem
    rationalCyclotomicCharacterPrimeProduct_finitePlaceIdele_primeSucc
    (p : Nat.Primes) (d : ℕ) :
    KummerTheory.rationalCyclotomicCharacterPrimeProduct
        (infiniteGlobalArtinMonoidHom
          ℚ KummerTheory.rationalCyclotomicField
          (IdeleGroup.finitePlaceIdele
            (RayClass.rationalPrime p)
            ((IdeleGroup.finiteComponent
              (RayClass.rationalPrime p)
              (IdeleGroup.principalIdele ℚ
                (Units.mk0
                  ((p.1 + 1 : ℕ) : ℚ)
                  (by positivity)))) ^ d))) p =
      (padicNatUnit p (p.1 + 1)
        (Nat.coprime_self_add_right.mpr
          (Nat.coprime_one_right p.1))) ^ d := by
  let x : ℚˣ :=
    Units.mk0
      ((p.1 + 1 : ℕ) : ℚ)
      (by positivity)
  have hx :
      (x : ℚ) =
        ((p.1 + 1 : ℕ) : ℚ) :=
    rfl
  have hprimeUnit :
      (rationalPrimeUnit x p : ℚ) =
        ((p.1 + 1 : ℕ) : ℚ) := by
    rw [rationalPrimeUnit_val,
      hx,
      padicValRat_rationalPrime_succ,
      neg_zero,
      zpow_zero,
      one_mul]
  have hunit :
      padicIntUnitOfRat p
          (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p) =
        padicNatUnit p (p.1 + 1)
          (Nat.coprime_self_add_right.mpr
            (Nat.coprime_one_right p.1)) := by
    apply Units.ext
    apply Subtype.ext
    rw [padicIntUnitOfRat_coe,
      padicNatUnit_val,
      hprimeUnit]
    exact PadicInt.coe_natCast (p.1 + 1)
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  let hpFact : Fact (Nat.Prime p.1) := ⟨p.2⟩
  have hred :=
    rationalCyclotomicCharacterPrimeProduct_finitePlaceIdele_principalComponent_toZModPow
      p p k d x
  rw [
    rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime p k x,
    hunit] at hred
  have hredVal := congrArg Units.val hred
  simp only [Units.coe_map, Units.val_pow_eq_pow_val] at hredVal
  have htoZModPow (z : ℤ_[p.1]) :
      (PadicInt.toZModPow
          (p := p.1) (k : ℕ)).toMonoidHom z =
        PadicInt.toZModPow (p := p.1) (k : ℕ) z :=
    rfl
  simp only [htoZModPow] at hredVal
  simpa only [x, Units.val_pow_eq_pow_val, map_pow] using hredVal

theorem
    rationalCyclotomicCharacterPrimeProduct_finitePlaceIdele_primeAway
    (p q : Nat.Primes) (hqp : q ≠ p) (d : ℕ) :
    KummerTheory.rationalCyclotomicCharacterPrimeProduct
        (infiniteGlobalArtinMonoidHom
          ℚ KummerTheory.rationalCyclotomicField
          (IdeleGroup.finitePlaceIdele
            (RayClass.rationalPrime q)
            ((IdeleGroup.finiteComponent
              (RayClass.rationalPrime q)
              (IdeleGroup.principalIdele ℚ
                (Units.mk0 (q.1 : ℚ)
                  (by exact_mod_cast q.2.ne_zero)))) ^ d))) p =
      ((padicNatUnit p q.1
        ((Nat.coprime_primes p.2 q.2).2
          (fun hpq =>
            hqp (Subtype.ext hpq.symm))))⁻¹) ^ d := by
  let x : ℚˣ :=
    Units.mk0 (q.1 : ℚ)
      (by exact_mod_cast q.2.ne_zero)
  let hcoprime : p.1.Coprime q.1 :=
    (Nat.coprime_primes p.2 q.2).2
      (fun hpq =>
        hqp (Subtype.ext hpq.symm))
  have hx : (x : ℚ) = q.1 := rfl
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  let hpFact : Fact (Nat.Prime p.1) := ⟨p.2⟩
  have hlocal :
      rationalCyclotomicPrincipalFinitePlaceCharacter
          p k x q =
        (ZMod.unitOfCoprime q.1
          (q.2.coprime_iff_not_dvd.mpr
            (rationalPrime_not_dvd_pow_of_ne
              q p hqp k)))⁻¹ := by
    rw [
      rationalCyclotomicPrincipalFinitePlaceCharacter_of_ne
        p q hqp k x,
      hx,
      padicValRat.self q.2.one_lt,
      zpow_neg,
      zpow_one]
  have hred :=
    rationalCyclotomicCharacterPrimeProduct_finitePlaceIdele_principalComponent_toZModPow
      p q k d x
  rw [hlocal] at hred
  have htarget :
      Units.map
          (PadicInt.toZModPow
            (p := p.1) (k : ℕ)).toMonoidHom
          (((padicNatUnit p q.1 hcoprime)⁻¹) ^ d) =
        ((ZMod.unitOfCoprime q.1
          (hcoprime.symm.pow_right k))⁻¹) ^ d := by
    rw [map_pow, map_inv,
      padicNatUnit_toZModPow]
  have hredVal :=
    congrArg Units.val (hred.trans htarget.symm)
  simp only [Units.coe_map, Units.val_pow_eq_pow_val] at hredVal
  have htoZModPow (z : ℤ_[p.1]) :
      (PadicInt.toZModPow
          (p := p.1) (k : ℕ)).toMonoidHom z =
        PadicInt.toZModPow (p := p.1) (k : ℕ) z :=
    rfl
  simp only [htoZModPow] at hredVal
  simpa only [x, hcoprime, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val] using hredVal

theorem
    numberFieldCyclotomicPadicDecompositionCoordinate_range_toAddSubgroup_ne_bot
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (wC : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v)
      (numberFieldCyclotomicZHatCompositum F))
    (p : Nat.Primes) :
    (numberFieldCyclotomicPadicDecompositionCoordinate
        F wC.1 p).range.toAddSubgroup' ≠
      (⊥ : AddSubgroup ℤ_[p.1]) := by
  let q₀ : HeightOneSpectrum (𝓞 ℚ) :=
    finitePlaceBelow (K := ℚ) v
  let q : Nat.Primes :=
    Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) q₀
  have hq :
      RayClass.rationalPrime q = q₀ := by
    simpa only [q] using
      (Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ)).symm_apply_apply q₀
  let x : ℚˣ :=
    if q = p then
      Units.mk0
        ((p.1 + 1 : ℕ) : ℚ)
        (by positivity)
    else
      Units.mk0 (q.1 : ℚ)
        (by exact_mod_cast q.2.ne_zero)
  let b : (q₀.adicCompletion ℚ)ˣ :=
    IdeleGroup.finiteComponent q₀
      (IdeleGroup.principalIdele ℚ x)
  let d : ℕ :=
    IdeleGroup.finitePlaceCompletionDegree
      (K := ℚ) (L := F) v
  have hd : 0 < d :=
    IdeleGroup.finitePlaceCompletionDegree_pos
      (K := ℚ) (L := F) v
  let a : IdeleGroup F :=
    IdeleGroup.finitePlaceIdele v
      (IdeleGroup.finitePlaceBaseUnitExtension
        (K := ℚ) (L := F) v b)
  have hnorm :
      IdeleGroup.norm ℚ F a =
        IdeleGroup.finitePlaceIdele q₀ (b ^ d) := by
    exact
      IdeleGroup.norm_finitePlaceIdele_finitePlaceBaseUnitExtension
        (K := ℚ) (L := F) v b
  have hArtin :
      infiniteGlobalArtinMonoidHom F
          (numberFieldCyclotomicZHatCompositum F) a ∈
        absoluteValueDecompositionGroup F wC.1 := by
    exact
      infiniteGlobalArtinMonoidHom_finitePlaceIdele_mem_absoluteValueDecompositionGroup
        v wC
        (IdeleGroup.finitePlaceBaseUnitExtension
          (K := ℚ) (L := F) v b)
  let τ :
      absoluteValueDecompositionGroup F wC.1 :=
    ⟨infiniteGlobalArtinMonoidHom F
        (numberFieldCyclotomicZHatCompositum F) a,
      hArtin⟩
  have hτne :
      numberFieldCyclotomicPadicDecompositionCoordinate
          F wC.1 p τ ≠ 1 := by
    intro hτone
    have hcoordinate :=
      numberFieldCyclotomicPadicDecompositionCoordinate_infiniteGlobalArtin
        F wC.1 p a hArtin
    have hfreeNorm :
        zHatToPadicInt p
            (Multiplicative.toAdd
              (rationalCyclotomicZHatIdeleValue
                (IdeleGroup.norm ℚ F a))) =
          0 := by
      have hone :
          Multiplicative.ofAdd
              (zHatToPadicInt p
                (Multiplicative.toAdd
                  (rationalCyclotomicZHatIdeleValue
                    (IdeleGroup.norm ℚ F a)))) =
            1 :=
        hcoordinate.symm.trans hτone
      exact congrArg Multiplicative.toAdd hone
    rw [hnorm,
      rationalCyclotomicZHatIdeleValue_eq_fullCharacterFreePart]
        at hfreeNorm
    let σQ :=
      infiniteGlobalArtinMonoidHom
        ℚ KummerTheory.rationalCyclotomicField
        (IdeleGroup.finitePlaceIdele q₀ (b ^ d))
    let u : ZHatˣ :=
      KummerTheory.rationalCyclotomicCharacterContinuousMulEquiv σQ
    have hfree :
        zHatToPadicInt p
            (Multiplicative.toAdd
              (KummerTheory.zHatUnitsDecomposition u).1) =
          0 := by
      simpa only [u, σQ] using hfreeNorm
    have hfinite :
        IsOfFinOrder
          (KummerTheory.rationalCyclotomicCharacterPrimeProduct
            σQ p) := by
      have htorsion :=
        KummerTheory.zHatUnit_padicCoordinate_isOfFinOrder_of_freeCoordinate_eq_zero
          u p hfree
      simpa only [
        u,
        KummerTheory.zHatUnitsContinuousMulEquivPrimeProduct_rationalCyclotomicCharacter]
        using htorsion
    by_cases hqp : q = p
    · have hcharacter :
          KummerTheory.rationalCyclotomicCharacterPrimeProduct
              σQ p =
            (padicNatUnit p (p.1 + 1)
              (Nat.coprime_self_add_right.mpr
                (Nat.coprime_one_right p.1))) ^ d := by
        dsimp only [σQ, b, x]
        rw [ite_eq_left hqp, ← hq, hqp]
        exact
          rationalCyclotomicCharacterPrimeProduct_finitePlaceIdele_primeSucc
            p d
      have hpowerFinite :
          IsOfFinOrder
            ((padicNatUnit p (p.1 + 1)
              (Nat.coprime_self_add_right.mpr
                (Nat.coprime_one_right p.1))) ^ d) := by
        rw [← hcharacter]
        exact hfinite
      have hbaseFinite := hpowerFinite.of_pow hd.ne'
      exact
        (padicNatUnit_not_isOfFinOrder_of_one_lt
          p (p.1 + 1)
          (Nat.coprime_self_add_right.mpr
            (Nat.coprime_one_right p.1))
          (Nat.lt_trans p.2.one_lt
            (Nat.lt_succ_self p.1))) hbaseFinite
    · let hcoprime : p.1.Coprime q.1 :=
        (Nat.coprime_primes p.2 q.2).2
          (fun hpq =>
            hqp (Subtype.ext hpq.symm))
      have hcharacter :
          KummerTheory.rationalCyclotomicCharacterPrimeProduct
              σQ p =
            ((padicNatUnit p q.1 hcoprime)⁻¹) ^ d := by
        dsimp only [σQ, b, x]
        rw [ite_eq_right hqp, ← hq]
        simpa only [hcoprime] using
          rationalCyclotomicCharacterPrimeProduct_finitePlaceIdele_primeAway
            p q hqp d
      have hinversePowerFinite :
          IsOfFinOrder
            (((padicNatUnit p q.1 hcoprime)⁻¹) ^ d) := by
        rw [← hcharacter]
        exact hfinite
      have hinverseFinite := hinversePowerFinite.of_pow hd.ne'
      have hbaseFinite := hinverseFinite.of_inv
      exact
        (padicNatUnit_not_isOfFinOrder_of_one_lt
          p q.1 hcoprime q.2.one_lt) hbaseFinite
  intro hbot
  have hmem :
      Multiplicative.toAdd
          (numberFieldCyclotomicPadicDecompositionCoordinate
            F wC.1 p τ) ∈
        (numberFieldCyclotomicPadicDecompositionCoordinate
          F wC.1 p).range.toAddSubgroup' := by
    rw [Subgroup.mem_toAddSubgroup', ofAdd_toAdd]
    exact ⟨τ, rfl⟩
  rw [hbot] at hmem
  exact
    hτne
      (congrArg Multiplicative.ofAdd
        (AddSubgroup.mem_bot.mp hmem))

theorem
    numberFieldCyclotomicPadicDecompositionCoordinate_range_index_ne_zero
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (wC : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v)
      (numberFieldCyclotomicZHatCompositum F))
    (p : Nat.Primes) :
    ((numberFieldCyclotomicPadicDecompositionCoordinate
        F wC.1 p).range.toAddSubgroup').index ≠ 0 := by
  let H : AddSubgroup ℤ_[p.1] :=
    (numberFieldCyclotomicPadicDecompositionCoordinate
      F wC.1 p).range.toAddSubgroup'
  have hclosed :
      IsClosed (H : Set ℤ_[p.1]) := by
    change
      IsClosed
        ((numberFieldCyclotomicPadicDecompositionCoordinate
          F wC.1 p).range :
          Set (Multiplicative ℤ_[p.1]))
    exact
      numberFieldCyclotomicPadicDecompositionCoordinate_range_isClosed
        F wC.1 p
  have hne : H ≠ ⊥ :=
    numberFieldCyclotomicPadicDecompositionCoordinate_range_toAddSubgroup_ne_bot
      F v wC p
  have hopen : IsOpen (H : Set ℤ_[p.1]) :=
    PadicInt.addSubgroup_isOpen_of_isClosed_of_ne_bot
      p.1 H hclosed hne
  let : Finite (ℤ_[p.1] ⧸ H) :=
    AddSubgroup.quotient_finite_of_isOpen H hopen
  exact H.index_ne_zero_of_finite

theorem
    numberFieldCyclotomicPadicDecompositionCoordinate_range_index_ne_zero_of_isEquiv
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (wC : AbsoluteValue
      (numberFieldCyclotomicZHatCompositum F) ℝ)
    (wC' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v)
      (numberFieldCyclotomicZHatCompositum F))
    (hww' : wC.IsEquiv wC'.1)
    (p : Nat.Primes) :
    ((numberFieldCyclotomicPadicDecompositionCoordinate
        F wC p).range.toAddSubgroup').index ≠ 0 := by
  have hD :
      absoluteValueDecompositionGroup F wC =
        absoluteValueDecompositionGroup F wC'.1 :=
    absoluteValueDecompositionGroup_eq_of_absoluteValue_isEquiv
      wC wC'.1 hww'
  have hrange :
      (numberFieldCyclotomicPadicDecompositionCoordinate
          F wC p).range =
        (numberFieldCyclotomicPadicDecompositionCoordinate
          F wC'.1 p).range := by
    ext y
    constructor
    · rintro ⟨σ, rfl⟩
      let σ' :
          absoluteValueDecompositionGroup F wC'.1 :=
        ⟨σ.1, by
          rw [← hD]
          exact σ.2⟩
      exact ⟨σ', rfl⟩
    · rintro ⟨σ, rfl⟩
      let σ' :
          absoluteValueDecompositionGroup F wC :=
        ⟨σ.1, by
          rw [hD]
          exact σ.2⟩
      exact ⟨σ', rfl⟩
  rw [hrange]
  exact
    numberFieldCyclotomicPadicDecompositionCoordinate_range_index_ne_zero
      F v wC' p

theorem
    numberFieldCyclotomicPadicDecompositionCoordinate_range_index_ne_zero_of_base_isEquiv
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (wC : AbsoluteValue
      (numberFieldCyclotomicZHatCompositum F) ℝ)
    (hbase :
      (wC.comp
          (f := algebraMap F
            (numberFieldCyclotomicZHatCompositum F))
          (algebraMap F
            (numberFieldCyclotomicZHatCompositum F)).injective).IsEquiv
        (NumberField.HeightOneSpectrum.adicAbv F v))
    (p : Nat.Primes) :
    ((numberFieldCyclotomicPadicDecompositionCoordinate
        F wC p).range.toAddSubgroup').index ≠ 0 := by
  let vF : AbsoluteValue F ℝ :=
    NumberField.HeightOneSpectrum.adicAbv F v
  let wF : AbsoluteValue F ℝ :=
    wC.comp
      (f := algebraMap F
        (numberFieldCyclotomicZHatCompositum F))
      (algebraMap F
        (numberFieldCyclotomicZHatCompositum F)).injective
  have hvFna : IsNonarchimedean (vF : F → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F v
  have hwFna : IsNonarchimedean (wF : F → ℝ) := by
    rw [AbsoluteValue.isNonarchimedean_iff_bounded_nat]
    refine ⟨1, ?_⟩
    intro n
    exact
      (hbase.le_one_iff).2
        (hvFna.apply_natCast_le_one
          (map_zero_le vF 1) (map_one vF))
  have hwCna :
      IsNonarchimedean
        (wC :
          numberFieldCyclotomicZHatCompositum F → ℝ) := by
    rw [AbsoluteValue.isNonarchimedean_iff_bounded_nat]
    refine ⟨1, ?_⟩
    intro n
    have hn :
        (n : numberFieldCyclotomicZHatCompositum F) =
          algebraMap F
            (numberFieldCyclotomicZHatCompositum F)
            (n : F) := by
      exact
        (map_natCast
          (algebraMap F
            (numberFieldCyclotomicZHatCompositum F)) n).symm
    rw [hn]
    exact
      hwFna.apply_natCast_le_one
        (map_zero_le wF 1) (map_one wF)
  obtain ⟨c, hc, hpow⟩ :=
    (AbsoluteValue.isEquiv_iff_exists_rpow_eq).1 hbase
  let wC' :
      AbsoluteValueExtension vF
        (numberFieldCyclotomicZHatCompositum F) :=
    ⟨AbsoluteValue.nonarchimedeanRpow
        wC hwCna c hc,
      by
        intro x
        change
          wC
                (algebraMap F
                  (numberFieldCyclotomicZHatCompositum F) x) ^
              c =
            vF x
        exact congrFun hpow x⟩
  have hwwC' : wC.IsEquiv wC'.1 :=
    AbsoluteValue.isEquiv_nonarchimedeanRpow
      wC hwCna c hc
  exact
    numberFieldCyclotomicPadicDecompositionCoordinate_range_index_ne_zero_of_isEquiv
      F v wC wC' hwwC' p

theorem rationalCyclotomicPadicCoordinate_surjective
    (p : Nat.Primes) :
    Function.Surjective
      (rationalCyclotomicPadicCoordinate p) := by
  intro y
  obtain ⟨z, hz⟩ :=
    zHatToPadicInt_surjective p
      (Multiplicative.toAdd y)
  obtain ⟨σ, hσ⟩ :=
    rationalCyclotomicZHatFieldGalEquivZHat.surjective
      (Multiplicative.ofAdd z)
  refine ⟨σ, ?_⟩
  apply Multiplicative.ext
  rw [rationalCyclotomicPadicCoordinate_apply, hσ]
  exact hz

noncomputable def rationalCyclotomicPadicKernel
    (p : Nat.Primes) :
    ClosedSubgroup
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) where
  toSubgroup :=
    (rationalCyclotomicPadicCoordinate p).toMonoidHom.ker
  isClosed' := by
    change
      IsClosed
        ((rationalCyclotomicPadicCoordinate p) ⁻¹'
          ({1} : Set (Multiplicative ℤ_[p.1])))
    exact
      isClosed_singleton.preimage
        (rationalCyclotomicPadicCoordinate p).continuous_toFun

instance rationalCyclotomicPadicKernel_normal
    (p : Nat.Primes) :
    (rationalCyclotomicPadicKernel p).toSubgroup.Normal := by
  change
    (rationalCyclotomicPadicCoordinate p).toMonoidHom.ker.Normal
  exact MonoidHom.normal_ker _

abbrev rationalCyclotomicPadicFieldWithinZHat
    (p : Nat.Primes) :
    IntermediateField ℚ rationalCyclotomicZHatField :=
  IntermediateField.fixedField
    (rationalCyclotomicPadicKernel p).toSubgroup

noncomputable instance
    rationalCyclotomicPadicFieldWithinZHat_isGalois
    (p : Nat.Primes) :
    IsGalois ℚ (rationalCyclotomicPadicFieldWithinZHat p) := by
  change
    IsGalois ℚ
      (IntermediateField.fixedField
        (rationalCyclotomicPadicKernel p).toSubgroup)
  exact
    IsGalois.of_fixedField_normal_subgroup
      (rationalCyclotomicPadicKernel p).toSubgroup

instance rationalCyclotomicPadicFieldWithinZHat_scalarTower
    (p : Nat.Primes) :
    IsScalarTower ℚ (rationalCyclotomicPadicFieldWithinZHat p)
      rationalCyclotomicZHatField := by
  apply IsScalarTower.of_algebraMap_eq'
  rfl

def rationalCyclotomicPadicField
    (p : Nat.Primes) :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  IntermediateField.lift
    (rationalCyclotomicPadicFieldWithinZHat p)

theorem rationalCyclotomicPadicField_le_cyclotomicZHatField
    (p : Nat.Primes) :
    rationalCyclotomicPadicField p ≤
      rationalCyclotomicZHatField :=
  IntermediateField.lift_le
    (rationalCyclotomicPadicFieldWithinZHat p)

theorem rationalCyclotomicPadicFieldWithinZHat_fixingSubgroup
    (p : Nat.Primes) :
    (rationalCyclotomicPadicFieldWithinZHat p).fixingSubgroup =
      (rationalCyclotomicPadicKernel p).toSubgroup := by
  exact
    InfiniteGalois.fixingSubgroup_fixedField
      (rationalCyclotomicPadicKernel p)

noncomputable def
    rationalCyclotomicPadicFieldWithinZHatGalEquivPadicInt
    (p : Nat.Primes) :
    (rationalCyclotomicPadicFieldWithinZHat p ≃ₐ[ℚ]
        rationalCyclotomicPadicFieldWithinZHat p) ≃*
      Multiplicative ℤ_[p.1] :=
  (InfiniteGalois.normalAutEquivQuotient
      (rationalCyclotomicPadicKernel p)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (rationalCyclotomicPadicCoordinate p).toMonoidHom
      (rationalCyclotomicPadicCoordinate_surjective p))

theorem
    rationalCyclotomicPadicFieldWithinZHatGalEquivPadicInt_restrict
    (p : Nat.Primes)
    (σ :
      rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :
    rationalCyclotomicPadicFieldWithinZHatGalEquivPadicInt p
        (AlgEquiv.restrictNormalHom
          (rationalCyclotomicPadicFieldWithinZHat p) σ) =
      rationalCyclotomicPadicCoordinate p σ := by
  let e :=
    InfiniteGalois.normalAutEquivQuotient
      (rationalCyclotomicPadicKernel p)
  let q :=
    QuotientGroup.quotientKerEquivOfSurjective
      (rationalCyclotomicPadicCoordinate p).toMonoidHom
      (rationalCyclotomicPadicCoordinate_surjective p)
  change
    q
        (e.symm (e σ)) =
      rationalCyclotomicPadicCoordinate p σ
  rw [e.symm_apply_apply]
  rfl

noncomputable instance
    rationalCyclotomicPadicField_isAbelianGalois
    (p : Nat.Primes) :
    IsAbelianGalois ℚ (rationalCyclotomicPadicField p) := by
  exact
    @IsAbelianGalois.of_algHom
      ℚ (rationalCyclotomicPadicField p)
      rationalCyclotomicZHatField
      _ _ _ _ _
      (IntermediateField.inclusion
        (rationalCyclotomicPadicField_le_cyclotomicZHatField p))
      rationalCyclotomicZHatField_isAbelianGalois

theorem padicIntToZModPow_surjective
    (p : Nat.Primes) (n : ℕ) :
    Function.Surjective
      (PadicInt.toZModPow
        (p := p.1) n) := by
  intro x
  refine ⟨(x.val : ℤ_[p.1]), ?_⟩
  calc
    PadicInt.toZModPow n (x.val : ℤ_[p.1]) =
        (x.val : ZMod (p.1 ^ n)) := by
      exact map_natCast
        (PadicInt.toZModPow
          (p := p.1) n) x.val
    _ = x := ZMod.natCast_zmod_val x

noncomputable def rationalCyclotomicPadicReduction
    (p : Nat.Primes) (n : ℕ) :
    (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) →*
      Multiplicative (ZMod (p.1 ^ n)) :=
  (AddMonoidHom.toMultiplicative
      (PadicInt.toZModPow
        (p := p.1) n).toAddMonoidHom).comp
    (rationalCyclotomicPadicCoordinate p).toMonoidHom

@[simp]
theorem rationalCyclotomicPadicReduction_apply
    (p : Nat.Primes) (n : ℕ)
    (σ :
      rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :
    Multiplicative.toAdd
        (rationalCyclotomicPadicReduction p n σ) =
      PadicInt.toZModPow n
        (Multiplicative.toAdd
          (rationalCyclotomicPadicCoordinate p σ)) :=
  rfl

theorem rationalCyclotomicPadicReduction_surjective
    (p : Nat.Primes) (n : ℕ) :
    Function.Surjective
      (rationalCyclotomicPadicReduction p n) := by
  intro y
  obtain ⟨a, ha⟩ :=
    padicIntToZModPow_surjective p n
      (Multiplicative.toAdd y)
  obtain ⟨σ, hσ⟩ :=
    rationalCyclotomicPadicCoordinate_surjective p
      (Multiplicative.ofAdd a)
  refine ⟨σ, ?_⟩
  apply Multiplicative.ext
  rw [rationalCyclotomicPadicReduction_apply, hσ]
  exact ha

noncomputable def rationalCyclotomicPadicLevelKernel
    (p : Nat.Primes) (n : ℕ) :
    ClosedSubgroup
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) where
  toSubgroup :=
    (rationalCyclotomicPadicReduction p n).ker
  isClosed' := by
    let c :=
      fun σ :
          rationalCyclotomicZHatField ≃ₐ[ℚ]
            rationalCyclotomicZHatField =>
        Multiplicative.toAdd
          (rationalCyclotomicPadicCoordinate p σ)
    have hc : Continuous c :=
      continuous_toAdd.comp
        (rationalCyclotomicPadicCoordinate p).continuous_toFun
    have hspan :
        IsClosed
          ((Ideal.span
            ({(p.1 : ℤ_[p.1]) ^ n} :
              Set ℤ_[p.1]) :
            Ideal ℤ_[p.1]) :
            Set ℤ_[p.1]) := by
      have hset :
          ((Ideal.span
              ({(p.1 : ℤ_[p.1]) ^ n} :
                Set ℤ_[p.1]) :
              Ideal ℤ_[p.1]) :
              Set ℤ_[p.1]) =
            Metric.closedBall 0
              ((p.1 : ℝ) ^ (-n : ℤ)) := by
        ext x
        change
          x ∈
              (Ideal.span
                ({(p.1 : ℤ_[p.1]) ^ n} : Set ℤ_[p.1]) :
                Ideal ℤ_[p.1]) ↔
            dist x 0 ≤ (p.1 : ℝ) ^ (-n : ℤ)
        rw [dist_zero_right,
          PadicInt.norm_le_pow_iff_mem_span_pow]
      rw [hset]
      exact Metric.isClosed_closedBall
    change
      IsClosed
        {σ |
          rationalCyclotomicPadicReduction p n σ = 1}
    rw [show
      {σ |
        rationalCyclotomicPadicReduction p n σ = 1} =
          c ⁻¹'
            ((Ideal.span
              ({(p.1 : ℤ_[p.1]) ^ n} :
                Set ℤ_[p.1]) :
              Ideal ℤ_[p.1]) :
              Set ℤ_[p.1]) by
      ext σ
      change
        PadicInt.toZModPow n (c σ) = 0 ↔
          c σ ∈
            (Ideal.span
              ({(p.1 : ℤ_[p.1]) ^ n} :
                Set ℤ_[p.1]) :
              Ideal ℤ_[p.1])
      rw [← PadicInt.ker_toZModPow n,
        RingHom.mem_ker]]
    exact hspan.preimage hc

instance rationalCyclotomicPadicLevelKernel_normal
    (p : Nat.Primes) (n : ℕ) :
    (rationalCyclotomicPadicLevelKernel p n).toSubgroup.Normal := by
  change (rationalCyclotomicPadicReduction p n).ker.Normal
  exact MonoidHom.normal_ker _

theorem rationalCyclotomicPadicLevelKernel_isOpen
    (p : Nat.Primes) (n : ℕ) :
    IsOpen
      ((rationalCyclotomicPadicLevelKernel p n :
          Subgroup
            (rationalCyclotomicZHatField ≃ₐ[ℚ]
              rationalCyclotomicZHatField)) :
        Set
          (rationalCyclotomicZHatField ≃ₐ[ℚ]
            rationalCyclotomicZHatField)) := by
  let q :=
    rationalCyclotomicPadicReduction p n
  let :
      Finite
        ((rationalCyclotomicZHatField ≃ₐ[ℚ]
            rationalCyclotomicZHatField) ⧸ q.ker) :=
    Finite.of_injective
      (QuotientGroup.quotientKerEquivOfSurjective
        q
        (rationalCyclotomicPadicReduction_surjective p n))
      (QuotientGroup.quotientKerEquivOfSurjective
        q
        (rationalCyclotomicPadicReduction_surjective p n)).injective
  let : q.ker.FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  change
    IsOpen
      (q.ker :
        Set
          (rationalCyclotomicZHatField ≃ₐ[ℚ]
            rationalCyclotomicZHatField))
  exact
    q.ker.isOpen_of_isClosed_of_finiteIndex
      (rationalCyclotomicPadicLevelKernel p n).isClosed'

noncomputable abbrev rationalCyclotomicPadicFiniteLevel
    (p : Nat.Primes) (n : ℕ) :
    FiniteGaloisIntermediateField
      ℚ rationalCyclotomicZHatField where
  toIntermediateField :=
    IntermediateField.fixedField
      (rationalCyclotomicPadicLevelKernel p n).toSubgroup
  finiteDimensional := by
    apply
      (InfiniteGalois.isOpen_iff_finite
        (IntermediateField.fixedField
          (rationalCyclotomicPadicLevelKernel p n).toSubgroup)).mp
    rw [
      InfiniteGalois.fixingSubgroup_fixedField
        (rationalCyclotomicPadicLevelKernel p n)]
    exact
      rationalCyclotomicPadicLevelKernel_isOpen p n
  isGalois := by infer_instance

noncomputable instance rationalCyclotomicPadicFiniteLevel_isGalois
    (p : Nat.Primes) (n : ℕ) :
    IsGalois ℚ (rationalCyclotomicPadicFiniteLevel p n) :=
  (rationalCyclotomicPadicFiniteLevel p n).isGalois

instance rationalCyclotomicPadicFiniteLevel_scalarTower
    (p : Nat.Primes) (n : ℕ) :
    IsScalarTower ℚ (rationalCyclotomicPadicFiniteLevel p n)
      rationalCyclotomicZHatField := by
  apply IsScalarTower.of_algebraMap_eq'
  rfl

noncomputable def
    rationalCyclotomicPadicFiniteLevelGalEquivZMod
    (p : Nat.Primes) (n : ℕ) :
    (rationalCyclotomicPadicFiniteLevel p n ≃ₐ[ℚ]
        rationalCyclotomicPadicFiniteLevel p n) ≃*
      Multiplicative (ZMod (p.1 ^ n)) :=
  (InfiniteGalois.normalAutEquivQuotient
      (rationalCyclotomicPadicLevelKernel p n)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (rationalCyclotomicPadicReduction p n)
      (rationalCyclotomicPadicReduction_surjective p n))

theorem
    rationalCyclotomicPadicFiniteLevelGalEquivZMod_restrict
    (p : Nat.Primes) (n : ℕ)
    (σ :
      rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :
    rationalCyclotomicPadicFiniteLevelGalEquivZMod p n
        (AlgEquiv.restrictNormalHom
          (rationalCyclotomicPadicFiniteLevel p n) σ) =
      rationalCyclotomicPadicReduction p n σ := by
  let e :=
    InfiniteGalois.normalAutEquivQuotient
      (rationalCyclotomicPadicLevelKernel p n)
  let q :=
    QuotientGroup.quotientKerEquivOfSurjective
      (rationalCyclotomicPadicReduction p n)
      (rationalCyclotomicPadicReduction_surjective p n)
  change
    q
        (e.symm (e σ)) =
      rationalCyclotomicPadicReduction p n σ
  rw [e.symm_apply_apply]
  rfl

noncomputable def
    numberFieldCyclotomicPadicFiniteCompositumCoordinate
    (F : Type*) [Field F] [NumberField F]
    (p : Nat.Primes) (n : ℕ) :
    Gal(numberFieldCyclotomicZHatFiniteCompositum F
          (rationalCyclotomicPadicFiniteLevel p n) / F) →*
      Multiplicative (ZMod (p.1 ^ n)) :=
  (rationalCyclotomicPadicFiniteLevelGalEquivZMod
      p n).toMonoidHom.comp
    (numberFieldCyclotomicZHatFiniteCompositumRestriction
      (F := F)
      (rationalCyclotomicPadicFiniteLevel p n))

theorem
    numberFieldCyclotomicPadicFiniteCompositumCoordinate_injective
    (F : Type*) [Field F] [NumberField F]
    (p : Nat.Primes) (n : ℕ) :
    Function.Injective
      (numberFieldCyclotomicPadicFiniteCompositumCoordinate
        F p n) :=
  (rationalCyclotomicPadicFiniteLevelGalEquivZMod p n).injective.comp
    (numberFieldCyclotomicZHatFiniteCompositumRestriction_injective
      (F := F)
      (rationalCyclotomicPadicFiniteLevel p n))

theorem
    numberFieldCyclotomicPadicFiniteCompositum_isCyclic
    (F : Type*) [Field F] [NumberField F]
    (p : Nat.Primes) (n : ℕ) :
    IsCyclic
      (Gal(numberFieldCyclotomicZHatFiniteCompositum F
        (rationalCyclotomicPadicFiniteLevel p n) / F)) :=
  isCyclic_of_injective
    (numberFieldCyclotomicPadicFiniteCompositumCoordinate
      F p n)
    (numberFieldCyclotomicPadicFiniteCompositumCoordinate_injective
      F p n)

theorem rationalCyclotomicPadicFiniteLevel_finrank
    (p : Nat.Primes) (n : ℕ) :
    Module.finrank ℚ
        (rationalCyclotomicPadicFiniteLevel p n) =
      p.1 ^ n := by
  let :
      FiniteDimensional ℚ
        (rationalCyclotomicPadicFiniteLevel p n).toIntermediateField :=
    (rationalCyclotomicPadicFiniteLevel p n).finiteDimensional
  calc
    Module.finrank ℚ
        (rationalCyclotomicPadicFiniteLevel p n) =
        Nat.card
          (rationalCyclotomicPadicFiniteLevel p n ≃ₐ[ℚ]
            rationalCyclotomicPadicFiniteLevel p n) :=
      (IsGalois.card_aut_eq_finrank
        ℚ (rationalCyclotomicPadicFiniteLevel p n)).symm
    _ =
        Nat.card
          (Multiplicative (ZMod (p.1 ^ n))) :=
      Nat.card_congr
        (rationalCyclotomicPadicFiniteLevelGalEquivZMod
          p n).toEquiv
    _ = Nat.card (ZMod (p.1 ^ n)) :=
      Nat.card_congr Multiplicative.toAdd
    _ = p.1 ^ n := Nat.card_zmod (p.1 ^ n)

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.HasseNormPrinciple
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

open CategoryTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand

private theorem mulExact_transport_mulEquiv
    {A B C B' C' : Type*}
    [Monoid A] [Monoid B] [Monoid C] [Monoid B'] [Monoid C']
    (f : A →* B) (g : B →* C)
    (eB : B ≃* B') (eC : C ≃* C')
    (h : Function.MulExact f g) :
    Function.MulExact
      (eB.toMonoidHom.comp f)
      (eC.toMonoidHom.comp (g.comp eB.symm.toMonoidHom)) := by
  intro y
  show
    eC (g (eB.symm y)) = 1 ↔
      ∃ x, eB (f x) = y
  constructor
  · intro hy
    have hy' : g (eB.symm y) = 1 :=
      eC.map_eq_one_iff.mp hy
    obtain ⟨x, hx⟩ := (h (eB.symm y)).mp hy'
    refine ⟨x, ?_⟩
    simpa only [eB.apply_symm_apply] using congrArg eB hx
  · rintro ⟨x, hx⟩
    apply eC.map_eq_one_iff.mpr
    apply (h (eB.symm y)).mpr
    refine ⟨x, ?_⟩
    apply eB.injective
    simpa only [eB.apply_symm_apply] using hx

private noncomputable def tateH0FixedCycle
    {G A : Type}
    [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (a : fixedSubgroup G A) :
    (tateComplex (Rep.ofMulDistribMulAction G A)).cycles 0 := by
  let M := Rep.ofMulDistribMulAction G A
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
      (Rep.norm_comp_d_eq_zero M)
  let eS : (tateComplex M).sc' (-1) 0 1 ≅ S :=
    ShortComplex.isoMk
      (by exact groupHomology.chainsIso₀ M)
      (groupCohomology.cochainsIso₀ M)
      (groupCohomology.cochainsIso₁ M)
      (by
        show
          (groupHomology.chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom =
            M.tateNorm ≫ (groupCohomology.cochainsIso₀ M).hom
        rw [Rep.tateNorm]
        simp)
      (groupCohomology.comp_d₀₁_eq M)
  let x : S.moduleCatLeftHomologyData.K := by
    show LinearMap.ker
      (groupCohomology.d₀₁ (Rep.ofMulDistribMulAction G A)).hom
    exact ⟨Additive.ofMul a.1, by
      rw [groupCohomology.d₀₁_ker_eq_invariants]
      intro g
      apply Additive.ofMul.injective
      exact a.2 g⟩
  exact
    ((tateComplex M).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).inv
      ((ShortComplex.cyclesMapIso eS).inv
        (S.moduleCatCyclesIso.inv x))

private theorem tateH0FixedCycle_iCycles
    {G A : Type}
    [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (a : fixedSubgroup G A) :
    let M := Rep.ofMulDistribMulAction G A
    (tateComplex M).iCycles 0 (tateH0FixedCycle a) =
      (groupCohomology.cochainsIso₀ M).inv
        (by
          show Additive A
          exact Additive.ofMul a.1) := by
  let M := Rep.ofMulDistribMulAction G A
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
      (Rep.norm_comp_d_eq_zero M)
  let eS : (tateComplex M).sc' (-1) 0 1 ≅ S :=
    ShortComplex.isoMk
      (by exact groupHomology.chainsIso₀ M)
      (groupCohomology.cochainsIso₀ M)
      (groupCohomology.cochainsIso₁ M)
      (by
        show
          (groupHomology.chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom =
            M.tateNorm ≫ (groupCohomology.cochainsIso₀ M).hom
        rw [Rep.tateNorm]
        simp)
      (groupCohomology.comp_d₀₁_eq M)
  let x : S.moduleCatLeftHomologyData.K := by
    show LinearMap.ker
      (groupCohomology.d₀₁ (Rep.ofMulDistribMulAction G A)).hom
    exact ⟨Additive.ofMul a.1, by
      rw [groupCohomology.d₀₁_ker_eq_invariants]
      intro g
      apply Additive.ofMul.injective
      exact a.2 g⟩
  show
    (((((tateComplex M).cyclesIsoSc'
            (-1) 0 1 (by simp) (by simp)).inv ≫
          (tateComplex M).iCycles 0).hom
      ((ShortComplex.cyclesMapIso eS).inv
        (S.moduleCatCyclesIso.inv x)))) =
      (groupCohomology.cochainsIso₀ M).inv
        (by
          show Additive A
          exact Additive.ofMul a.1)
  rw [HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  show
    (((ShortComplex.cyclesMap eS.inv ≫
          ((tateComplex M).sc' (-1) 0 1).iCycles).hom
      (S.moduleCatCyclesIso.inv x))) =
      (groupCohomology.cochainsIso₀ M).inv
        (by
          show Additive A
          exact Additive.ofMul a.1)
  rw [ShortComplex.cyclesMap_i]
  show
    (((S.moduleCatCyclesIso.inv ≫ S.iCycles ≫ eS.inv.τ₂).hom x)) =
      (groupCohomology.cochainsIso₀ M).inv
        (by
          show Additive A
          exact Additive.ofMul a.1)
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
  show
    (groupCohomology.cochainsIso₀
        (Rep.ofMulDistribMulAction G A)).inv (Additive.ofMul a.1) =
      (groupCohomology.cochainsIso₀
        (Rep.ofMulDistribMulAction G A)).inv (Additive.ofMul a.1)
  rfl

private theorem tateH0FixedCycle_map
    {G A B : Type}
    [Group G] [Fintype G] [CommGroup A] [CommGroup B]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    (f : A →* B) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a)
    (a : fixedSubgroup G A) :
    let φ := equivariantRepHom f hf
    let b : fixedSubgroup G B :=
      ⟨f a, fun g ↦ by rw [← hf g a, a.2 g]⟩
    HomologicalComplex.cyclesMap (tateComplex.map φ) 0
        (tateH0FixedCycle a) =
      tateH0FixedCycle b := by
  let MA := Rep.ofMulDistribMulAction G A
  let MB := Rep.ofMulDistribMulAction G B
  let φ := equivariantRepHom f hf
  let b : fixedSubgroup G B :=
    ⟨f a, fun g ↦ by rw [← hf g a, a.2 g]⟩
  apply
    (ModuleCat.mono_iff_injective ((tateComplex MB).iCycles 0)).1
      inferInstance
  show
    (((HomologicalComplex.cyclesMap (tateComplex.map φ) 0 ≫
          (tateComplex MB).iCycles 0).hom
        (tateH0FixedCycle a))) =
      (tateComplex MB).iCycles 0 (tateH0FixedCycle b)
  rw [HomologicalComplex.cyclesMap_i]
  simp only [ModuleCat.comp_apply]
  rw [tateH0FixedCycle_iCycles a, tateH0FixedCycle_iCycles b]
  apply
    (ModuleCat.mono_iff_injective
      (groupCohomology.cochainsIso₀ MB).hom).1 inferInstance
  show
    (((groupCohomology.cochainsMap (.id G) φ).f 0 ≫
          (groupCohomology.cochainsIso₀ MB).hom).hom
        ((groupCohomology.cochainsIso₀ MA).inv
          (by
            show Additive A
            exact Additive.ofMul a.1))) =
      (groupCohomology.cochainsIso₀ MB).hom
        ((groupCohomology.cochainsIso₀ MB).inv
          (Additive.ofMul b.1))
  rw [groupCohomology.cochainsMap_f_0_comp_cochainsIso₀]
  rfl

private theorem isoZeroBoundary_fixedCycle
    {G A : Type}
    [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (a : fixedSubgroup G A) :
    let M := Rep.ofMulDistribMulAction G A
    let S : ShortComplex (ModuleCat ℤ) :=
      ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
        (Rep.norm_comp_d_eq_zero M)
    (TateCohomology.isoZeroBoundary M).hom
        ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)) =
      S.homologyπ
        (S.moduleCatCyclesIso.inv
          (by
            show LinearMap.ker
              (groupCohomology.d₀₁
                (Rep.ofMulDistribMulAction G A)).hom
            exact ⟨Additive.ofMul a.1, by
              rw [groupCohomology.d₀₁_ker_eq_invariants]
              intro g
              apply Additive.ofMul.injective
              exact a.2 g⟩)) := by
  dsimp only
  let M := Rep.ofMulDistribMulAction G A
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
      (Rep.norm_comp_d_eq_zero M)
  let eSc :
      (tateComplex M).sc 0 ≅ (tateComplex M).sc' (-1) 0 1 :=
    (tateComplex M).isoSc' (-1) 0 1 (by simp) (by simp)
  let eS : (tateComplex M).sc' (-1) 0 1 ≅ S :=
    ShortComplex.isoMk
      (by exact groupHomology.chainsIso₀ M)
      (groupCohomology.cochainsIso₀ M)
      (groupCohomology.cochainsIso₁ M)
      (by
        show
          (groupHomology.chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom =
            M.tateNorm ≫ (groupCohomology.cochainsIso₀ M).hom
        rw [Rep.tateNorm]
        simp)
      (groupCohomology.comp_d₀₁_eq M)
  let x : S.moduleCatLeftHomologyData.K := by
    show LinearMap.ker
      (groupCohomology.d₀₁ (Rep.ofMulDistribMulAction G A)).hom
    exact ⟨Additive.ofMul a.1, by
      rw [groupCohomology.d₀₁_ker_eq_invariants]
      intro g
      apply Additive.ofMul.injective
      exact a.2 g⟩
  let y : S.cycles := S.moduleCatCyclesIso.inv x
  have hcycle :
      ShortComplex.cyclesMap eS.hom
          (((tateComplex M).cyclesIsoSc'
            (-1) 0 1 (by simp) (by simp)).hom
            (tateH0FixedCycle a)) =
        y := by
    rw [show
      tateH0FixedCycle a =
        ((tateComplex M).cyclesIsoSc'
          (-1) 0 1 (by simp) (by simp)).inv
          ((ShortComplex.cyclesMapIso eS).inv y) by
      rfl]
    show
      (ShortComplex.cyclesMapIso eS).hom
          (((tateComplex M).cyclesIsoSc'
              (-1) 0 1 (by simp) (by simp)).hom
            (((tateComplex M).cyclesIsoSc'
                (-1) 0 1 (by simp) (by simp)).inv
              ((ShortComplex.cyclesMapIso eS).inv y))) =
        y
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have hIso :
      (TateCohomology.isoZeroBoundary M).hom =
        ((tateComplex M).homologyIsoSc'
            (-1) 0 1 (by simp) (by simp)).hom ≫
          ShortComplex.homologyMap eS.hom := by
    show
      ShortComplex.homologyMap ((eSc ≪≫ eS).hom) =
        ShortComplex.homologyMap eSc.hom ≫
          ShortComplex.homologyMap eS.hom
    rw [Iso.trans_hom, ShortComplex.homologyMap_comp]
  rw [hIso]
  show
    ((((tateComplex M).homologyπ 0 ≫
        ((tateComplex M).homologyIsoSc'
          (-1) 0 1 (by simp) (by simp)).hom) ≫
      ShortComplex.homologyMap eS.hom).hom
        (tateH0FixedCycle a)) =
    S.homologyπ y
  rw [HomologicalComplex.π_homologyIsoSc'_hom]
  rw [Category.assoc, ShortComplex.homologyπ_naturality]
  simp only [ModuleCat.comp_apply]
  exact congrArg (fun z : S.cycles ↦ S.homologyπ z) hcycle

private theorem tateH0IsoHerbrandH0_fixedCycle
    {G A : Type}
    [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (a : fixedSubgroup G A) :
    (tateH0IsoHerbrandH0 (G := G) (A := A)).hom
        ((tateComplex (Rep.ofMulDistribMulAction G A)).homologyπ 0
          (tateH0FixedCycle a)) =
      Additive.ofMul (HerbrandH0.mk a) := by
  let M := Rep.ofMulDistribMulAction G A
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
      (Rep.norm_comp_d_eq_zero M)
  let x : S.moduleCatLeftHomologyData.K := by
    show LinearMap.ker
      (groupCohomology.d₀₁ (Rep.ofMulDistribMulAction G A)).hom
    exact ⟨Additive.ofMul a.1, by
      rw [groupCohomology.d₀₁_ker_eq_invariants]
      intro g
      apply Additive.ofMul.injective
      exact a.2 g⟩
  let y : S.cycles := S.moduleCatCyclesIso.inv x
  have hz :
      (TateCohomology.isoZeroBoundary M).hom
          ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)) =
        S.homologyπ y := by
    exact isoZeroBoundary_fixedCycle a
  show
    (tateH0IsoHerbrandH0 (G := G) (A := A)).hom
        (show tateCohomology M 0 from
          (tateComplex M).homologyπ 0 (tateH0FixedCycle a)) =
      Additive.ofMul (HerbrandH0.mk a)
  have hy :
      S.moduleCatHomologyIso.hom (S.homologyπ y) =
        S.moduleCatLeftHomologyData.π x := by
    rw [ShortComplex.π_moduleCatCyclesIso_hom_apply]
    rw [show y = S.moduleCatCyclesIso.inv x by rfl,
      Iso.inv_hom_id_apply]
    rfl
  have hPresentation :
      ∃ eQ : S.moduleCatLeftHomologyData.H ≅
          ModuleCat.of ℤ (Additive (HerbrandH0 G A)),
        tateH0IsoHerbrandH0 (G := G) (A := A) =
            TateCohomology.isoZeroBoundary M ≪≫
              S.moduleCatHomologyIso ≪≫ eQ ∧
          eQ.hom (S.moduleCatLeftHomologyData.π x) =
            Additive.ofMul (HerbrandH0.mk a) := by
    exact ⟨_, rfl, rfl⟩
  obtain ⟨eQ, hIso, hQ⟩ := hPresentation
  calc
    (tateH0IsoHerbrandH0 (G := G) (A := A)).hom
        ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)) =
      (TateCohomology.isoZeroBoundary M ≪≫
        S.moduleCatHomologyIso ≪≫ eQ).hom
          ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)) :=
      congrArg
        (fun e ↦ e.hom
          ((tateComplex M).homologyπ 0 (tateH0FixedCycle a))) hIso
    _ = eQ.hom
        (S.moduleCatHomologyIso.hom
          ((TateCohomology.isoZeroBoundary M).hom
            ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)))) := rfl
    _ = eQ.hom (S.moduleCatHomologyIso.hom (S.homologyπ y)) :=
      congrArg (fun z ↦ eQ.hom (S.moduleCatHomologyIso.hom z)) hz
    _ = eQ.hom (S.moduleCatLeftHomologyData.π x) :=
      congrArg (fun z ↦ eQ.hom z) hy
    _ = Additive.ofMul (HerbrandH0.mk a) := hQ

def allInfinitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
  [FiniteDimensional K L] :
    Subgroup (IdeleGroup K) :=
  ⨅ v : InfinitePlace K,
    (Units.map
      (Algebra.norm v.Completion :
        (v.Completion ⊗[K] L) →* v.Completion)).range.comap
      (IdeleGroup.infiniteComponent v)

def allPlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Subgroup (IdeleGroup K) :=
  allFinitePlaceLocalNormCondition (K := K) (L := L) ⊓
    allInfinitePlaceLocalNormCondition (K := K) (L := L)

theorem relativeIdeleNorm_range_le_allPlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    (RelativeIdeleGroup.norm K L).range ≤
      allPlaceLocalNormCondition (K := K) (L := L) := by
  intro a ha
  refine ⟨relativeIdeleNorm_range_le_allFinitePlaceLocalNormCondition
      (K := K) (L := L) ha, ?_⟩
  rcases ha with ⟨b, rfl⟩
  rw [allInfinitePlaceLocalNormCondition]
  apply Subgroup.mem_iInf.mpr
  intro v
  exact
    ⟨RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v b,
      (RelativeIdeleGroup.infiniteComponent_norm
        (K := K) (L := L) v b).symm⟩

theorem relativeIdeleNorm_range_eq_allPlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    (RelativeIdeleGroup.norm K L).range =
      allPlaceLocalNormCondition (K := K) (L := L) := by
  apply le_antisymm
  · exact
      relativeIdeleNorm_range_le_allPlaceLocalNormCondition
        (K := K) (L := L)
  · intro a ha
    apply
      (mem_relativeIdeleNorm_range_iff_localTensorNorms
        (K := K) (L := L) a).2
    constructor
    · intro v
      have hv :
          IdeleGroup.infiniteComponent v a ∈
            (Units.map
              (Algebra.norm v.Completion :
                (v.Completion ⊗[K] L) →* v.Completion)).range := by
        exact
          Subgroup.mem_iInf.mp
            (show
              a ∈ allInfinitePlaceLocalNormCondition
                (K := K) (L := L) from ha.2) v
      simpa [infiniteTensorNormSubgroup,
        infiniteTensorDetNorm] using hv
    · intro v
      have hv :
          IdeleGroup.finiteComponent v a ∈
            chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := L) v := by
        exact
          Subgroup.mem_iInf.mp
            (show
              a ∈ allFinitePlaceLocalNormCondition
                (K := K) (L := L) from ha.1) v
      rw [
        finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
      exact hv

def globalFieldNormSubgroup
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Subgroup Kˣ :=
  (Units.map
    (Algebra.norm K : L →* K)).range

def everywhereLocalFieldNormSubgroup
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Subgroup Kˣ :=
  (allPlaceLocalNormCondition (K := K) (L := L)).comap
    (IdeleGroup.principalIdele K)

theorem globalFieldNormSubgroup_le_everywhereLocalFieldNormSubgroup
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    globalFieldNormSubgroup K L ≤
      everywhereLocalFieldNormSubgroup K L := by
  rintro x ⟨y, rfl⟩
  show
    IdeleGroup.principalIdele K
        (Units.map
          (Algebra.norm K : L →* K) y) ∈
      allPlaceLocalNormCondition (K := K) (L := L)
  rw [← RelativeIdeleGroup.norm_principalIdele K L y]
  exact
    relativeIdeleNorm_range_le_allPlaceLocalNormCondition
      (K := K) (L := L) ⟨_, rfl⟩

noncomputable def principalIdeleHerbrandH0Map
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) →*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) := by
  letI :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let f :=
    equivariantRepHom
      (RelativeIdeleGroup.principalSubgroup K L).subtype
      (RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
  let eP :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  let eI :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  exact eI.toMonoidHom.comp <|
    ((tateCohomologyFunctor 0).map f).hom.toAddMonoidHom.toMultiplicative.comp
      eP.symm.toMonoidHom

private theorem principalIdeleHerbrandH0Map_mk
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    ∀ a : fixedSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L),
      principalIdeleHerbrandH0Map K L (HerbrandH0.mk a) =
        HerbrandH0.mk
          (⟨(RelativeIdeleGroup.principalSubgroup K L).subtype a,
            fun σ ↦ by
              rw [← RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant
                K L σ a, a.2 σ]⟩ :
            fixedSubgroup (L ≃ₐ[K] L) (RelativeIdeleGroup K L)) := by
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  intro a
  let aI :
      fixedSubgroup (L ≃ₐ[K] L) (RelativeIdeleGroup K L) :=
    ⟨(RelativeIdeleGroup.principalSubgroup K L).subtype a, fun σ ↦ by
      rw [← RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant
        K L σ a, a.2 σ]⟩
  let f :=
    equivariantRepHom
      (RelativeIdeleGroup.principalSubgroup K L).subtype
      (RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
  let eP :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)).toLinearEquiv.toAddEquiv
  let eI :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup K L)).toLinearEquiv.toAddEquiv
  let cP :
      tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L)) 0 :=
    (tateComplex
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.principalSubgroup K L))).homologyπ 0
      (tateH0FixedCycle a)
  let cI :
      tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L)) 0 :=
    (tateComplex
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup K L))).homologyπ 0
      (tateH0FixedCycle aI)
  have hP :
      (tateH0IsoHerbrandH0
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L)).hom cP =
        (Additive.ofMul (HerbrandH0.mk a) :
          Additive
            (HerbrandH0 (L ≃ₐ[K] L)
              (RelativeIdeleGroup.principalSubgroup K L))) := by
    dsimp only [cP]
    exact tateH0IsoHerbrandH0_fixedCycle a
  have hI :
      (tateH0IsoHerbrandH0
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L)).hom cI =
        (Additive.ofMul (HerbrandH0.mk aI) :
          Additive (HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup K L))) := by
    dsimp only [cI]
    exact tateH0IsoHerbrandH0_fixedCycle aI
  have hPe :
      eP cP =
        (Additive.ofMul (HerbrandH0.mk a) :
          Additive
            (HerbrandH0 (L ≃ₐ[K] L)
              (RelativeIdeleGroup.principalSubgroup K L))) := by
    show
      (tateH0IsoHerbrandH0
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L)).hom cP = _
    exact hP
  have hIe :
      eI cI =
        (Additive.ofMul (HerbrandH0.mk aI) :
          Additive (HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup K L))) := by
    show
      (tateH0IsoHerbrandH0
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L)).hom cI = _
    exact hI
  have hc :
      ((tateCohomologyFunctor 0).map f).hom cP = cI := by
    dsimp only [cP, cI]
    show
      ((((tateComplex
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.principalSubgroup K L))).homologyπ 0) ≫
          HomologicalComplex.homologyMap (tateComplex.map f) 0).hom
        (tateH0FixedCycle a)) =
        (tateComplex
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup K L))).homologyπ 0
          (tateH0FixedCycle aI)
    rw [HomologicalComplex.homologyπ_naturality]
    simp only [ModuleCat.comp_apply]
    exact congrArg
      (fun z ↦
        (tateComplex
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup K L))).homologyπ 0 z)
      (by
        simpa only [f, aI] using
          tateH0FixedCycle_map
            (G := L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L).subtype
            (RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant
              K L)
            a)
  have hadd :
    eI
        (((tateCohomologyFunctor 0).map f).hom
          (eP.symm
            (Additive.ofMul (HerbrandH0.mk a) :
              Additive
                (HerbrandH0 (L ≃ₐ[K] L)
                  (RelativeIdeleGroup.principalSubgroup K L))))) =
      (Additive.ofMul (HerbrandH0.mk aI) :
        Additive (HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup K L))) := by
    rw [← hPe, eP.symm_apply_apply, ← hIe]
    exact congrArg eI hc
  show
    Additive.toMul
        (eI (((tateCohomologyFunctor 0).map f).hom
          (eP.symm
            (Additive.ofMul (HerbrandH0.mk a) :
              Additive
                (HerbrandH0 (L ≃ₐ[K] L)
                  (RelativeIdeleGroup.principalSubgroup K L)))))) =
      HerbrandH0.mk aI
  exact congrArg Additive.toMul hadd

section IdeleClassConnecting

noncomputable local instance instanceHasseNormPrinciple1RelativeIdeleMulDistribMulAction :
    CatalanProofSupport.instanceType (@RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction) := @RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction

noncomputable local instance instanceHasseNormPrinciple2PrincipalIdeleMulDistribMulAction :
    CatalanProofSupport.instanceType (@RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction) := @RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction

noncomputable local instance instanceHasseNormPrinciple3IdeleClassMulDistribMulAction :
    CatalanProofSupport.instanceType (@RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction) := @RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction


noncomputable def ideleClassToPrincipalConnecting
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)) →*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) := by
  let q :
      RelativeIdeleGroup K L →*
        RelativeIdeleGroup.ClassGroup K L :=
    QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L)
  have hqEquivariant :
      ∀ (τ : L ≃ₐ[K] L) (a : RelativeIdeleGroup K L),
        q (τ • a) = τ • q a :=
    RelativeIdeleGroup.Cohomology.ideleClassQuotientMap_equivariant K L
  have hqExact :
      ∀ a : RelativeIdeleGroup K L,
        q a = 1 ↔
          ∃ p : RelativeIdeleGroup.principalSubgroup K L,
            (RelativeIdeleGroup.principalSubgroup K L).subtype p = a :=
    RelativeIdeleGroup.Cohomology.principalIdele_ideleClass_exact K L
  have hqSurjective : Function.Surjective q :=
    QuotientGroup.mk'_surjective
      (RelativeIdeleGroup.principalSubgroup K L)
  let S :=
    equivariantShortComplex
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)
      (B := RelativeIdeleGroup K L)
      (C := RelativeIdeleGroup.ClassGroup K L)
      (i := (RelativeIdeleGroup.principalSubgroup K L).subtype)
      (j := q)
      (hi := RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
      (hj := hqEquivariant)
      (hker := hqExact)
  have hS : S.ShortExact :=
    equivariantShortComplex_shortExact
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)
      (B := RelativeIdeleGroup K L)
      (C := RelativeIdeleGroup.ClassGroup K L)
      (i := (RelativeIdeleGroup.principalSubgroup K L).subtype)
      (j := q)
      (hi := RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
      (hj := hqEquivariant)
      (hker := hqExact)
      (hinj := (RelativeIdeleGroup.principalSubgroup K L).subtype_injective)
      (hsurj := hqSurjective)
  let eP :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  exact eP.toMonoidHom.comp <|
    (TateCohomology.δ hS (-1)).hom.toAddMonoidHom.toMultiplicative

theorem ideleClassToPrincipalConnecting_range_eq_ker
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    MonoidHom.range (ideleClassToPrincipalConnecting K L) =
      MonoidHom.ker (principalIdeleHerbrandH0Map K L) := by
  let q :
      RelativeIdeleGroup K L →*
        RelativeIdeleGroup.ClassGroup K L :=
    QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L)
  have hqEquivariant :
      ∀ (τ : L ≃ₐ[K] L) (a : RelativeIdeleGroup K L),
        q (τ • a) = τ • q a :=
    RelativeIdeleGroup.Cohomology.ideleClassQuotientMap_equivariant K L
  have hqExact :
      ∀ a : RelativeIdeleGroup K L,
        q a = 1 ↔
          ∃ p : RelativeIdeleGroup.principalSubgroup K L,
            (RelativeIdeleGroup.principalSubgroup K L).subtype p = a :=
    RelativeIdeleGroup.Cohomology.principalIdele_ideleClass_exact K L
  have hqSurjective : Function.Surjective q :=
    QuotientGroup.mk'_surjective
      (RelativeIdeleGroup.principalSubgroup K L)
  let S :=
    equivariantShortComplex
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)
      (B := RelativeIdeleGroup K L)
      (C := RelativeIdeleGroup.ClassGroup K L)
      (i := (RelativeIdeleGroup.principalSubgroup K L).subtype)
      (j := q)
      (hi := RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
      (hj := hqEquivariant)
      (hker := hqExact)
  have hS : S.ShortExact :=
    equivariantShortComplex_shortExact
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)
      (B := RelativeIdeleGroup K L)
      (C := RelativeIdeleGroup.ClassGroup K L)
      (i := (RelativeIdeleGroup.principalSubgroup K L).subtype)
      (j := q)
      (hi := RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
      (hj := hqEquivariant)
      (hker := hqExact)
      (hinj := (RelativeIdeleGroup.principalSubgroup K L).subtype_injective)
      (hsurj := hqSurjective)
  let δm :=
    (TateCohomology.δ hS (-1)).hom.toAddMonoidHom.toMultiplicative
  let fm :=
    ((tateCohomologyFunctor 0).map S.f).hom.toAddMonoidHom.toMultiplicative
  let eP :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  let eI :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  let connecting := eP.toMonoidHom.comp δm
  let principal :=
    eI.toMonoidHom.comp (fm.comp eP.symm.toMonoidHom)
  have hbase : Function.MulExact δm fm := by
    apply
      CyclicCohomology.ProfiniteCohomology.Herbrand.mulExact_of_moduleCat_shortComplex_exact
    · simpa using TateCohomology.exact₁ hS (-1)
  have htarget : Function.MulExact connecting principal := by
    exact
      mulExact_transport_mulEquiv δm fm eP eI hbase
  show MonoidHom.range connecting = MonoidHom.ker principal
  exact htarget.monoidHom_ker_eq.symm

end IdeleClassConnecting

noncomputable def fieldUnitsHerbrandH0EquivGlobalNormQuotient
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    HerbrandH0 (L ≃ₐ[K] L) Lˣ ≃*
      Kˣ ⧸ globalFieldNormSubgroup K L := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let eTate :
      (CyclicCohomology.unitsInvariantSubmodule K L ⧸
        CyclicCohomology.unitsTateH0NormSubmodule K L) ≃+
        tateCohomology
          (Rep.ofAlgebraAutOnUnits K L) 0 :=
    (CyclicCohomology.tateUnitsH0IsoInvariantsQuotient
      K L).symm.toLinearEquiv.toAddEquiv
  let e₀ :=
    (LocalClassFieldTheory.herbrandH0MulEquivInvariantsNormQuotient
      K L).trans eTate.toMultiplicative
  let e₁ :
      tateCohomology
          (Rep.ofAlgebraAutOnUnits K L) 0 ≃+
        Additive (LocalFieldTheory.NormQuotient K L) :=
    (CyclicCohomology.H0TateUnitsIsoNormQuotient
      K L).toLinearEquiv.toAddEquiv
  exact
    e₀.trans <|
      e₁.toMultiplicative.trans <|
        (MulEquiv.multiplicativeAdditive
          (LocalFieldTheory.NormQuotient K L)).trans <|
            LocalFieldTheory.normQuotientEquivOfSubgroupEq
              K L (globalFieldNormSubgroup K L) rfl

noncomputable def fieldUnitsToRelativeIdeleHerbrandH0
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    HerbrandH0 (L ≃ₐ[K] L) Lˣ →*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  exact
    (principalIdeleHerbrandH0Map K L).comp
      (fieldUnitsHerbrandH0EquivPrincipalIdeles
        K L).toMonoidHom

noncomputable def baseFieldUnitAsFixedUnit
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (x : Kˣ) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    fixedSubgroup (L ≃ₐ[K] L) Lˣ := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  refine
    ⟨Units.map (algebraMap K L) x, ?_⟩
  intro σ
  apply Units.ext
  simp

theorem fieldUnitsHerbrandH0_map_baseFieldUnit_eq_one_of_mem_norm
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (x : Kˣ)
    (hx :
      IdeleGroup.principalIdele K x ∈
        (RelativeIdeleGroup.norm K L).range) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    fieldUnitsToRelativeIdeleHerbrandH0 K L
        (HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x)) = 1 := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let aP :
      fixedSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) :=
    CyclicCohomology.fixedSubgroupEquivariantMulEquiv
      (fieldUnitsEquivPrincipalIdeles K L)
      (fieldUnitsEquivPrincipalIdeles_smul K L)
      (baseFieldUnitAsFixedUnit K L x)
  let aI :
      fixedSubgroup (L ≃ₐ[K] L) (RelativeIdeleGroup K L) :=
    ⟨(RelativeIdeleGroup.principalSubgroup K L).subtype aP, fun σ ↦ by
      rw [← RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant
        K L σ aP, aP.2 σ]⟩
  have hmk : HerbrandH0.mk aI = 1 := by
    apply (HerbrandH0.mk_eq_one_iff aI).2
    obtain ⟨z, hz⟩ := hx
    refine ⟨z, ?_⟩
    show
      tateNorm (L ≃ₐ[K] L) (RelativeIdeleGroup K L) z =
        (aI : RelativeIdeleGroup K L)
    dsimp only [aP,
      aI,
      CyclicCohomology.fixedSubgroupEquivariantMulEquiv,
      fieldUnitsEquivPrincipalIdeles]
    rw [RelativeIdeleGroup.Cohomology.relativeIdele_tateNorm_eq_inclusion_norm,
      hz, RelativeIdeleGroup.inclusion_principalIdele]
    rfl
  have hmap :
      fieldUnitsToRelativeIdeleHerbrandH0 K L
          (HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x)) =
        HerbrandH0.mk aI := by
    have hfield :
        fieldUnitsHerbrandH0EquivPrincipalIdeles K L
            (HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x)) =
          HerbrandH0.mk aP := by
      simpa only [fieldUnitsHerbrandH0EquivPrincipalIdeles, aP] using
        CyclicCohomology.herbrandH0EquivariantMulEquiv_mk
          (fieldUnitsEquivPrincipalIdeles K L)
          (fieldUnitsEquivPrincipalIdeles_smul K L)
          (baseFieldUnitAsFixedUnit K L x)
    show
      principalIdeleHerbrandH0Map K L
          (fieldUnitsHerbrandH0EquivPrincipalIdeles K L
            (HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x))) =
        HerbrandH0.mk aI
    rw [hfield]
    simpa only [aI] using
      principalIdeleHerbrandH0Map_mk K L aP
  exact hmap.trans hmk

noncomputable def ideleClassToFieldUnitsConnecting
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)) →*
      HerbrandH0 (L ≃ₐ[K] L) Lˣ := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  exact
    (fieldUnitsHerbrandH0EquivPrincipalIdeles
      K L).symm.toMonoidHom.comp
        (ideleClassToPrincipalConnecting K L)

theorem ideleClassToFieldUnitsConnecting_range_eq_ker
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    MonoidHom.range
        (ideleClassToFieldUnitsConnecting K L) =
      MonoidHom.ker
        (fieldUnitsToRelativeIdeleHerbrandH0 K L) := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let e :=
    fieldUnitsHerbrandH0EquivPrincipalIdeles K L
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    show
      principalIdeleHerbrandH0Map K L
          (e (e.symm
            (ideleClassToPrincipalConnecting K L c))) = 1
    rw [e.apply_symm_apply]
    exact
      (ideleClassToPrincipalConnecting_range_eq_ker
        K L).le
        ⟨c, rfl⟩
  · intro hq
    change
      principalIdeleHerbrandH0Map K L (e q) = 1 at hq
    have heq :
        e q ∈
          MonoidHom.range
            (ideleClassToPrincipalConnecting K L) := by
      rw [ideleClassToPrincipalConnecting_range_eq_ker K L]
      exact hq
    obtain ⟨c, hc⟩ := heq
    refine ⟨c, ?_⟩
    show e.symm
        (ideleClassToPrincipalConnecting K L c) = q
    rw [hc, e.symm_apply_apply]

theorem fieldUnitsToRelativeIdeleHerbrandH0_injective_of_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton
      (letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)))] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    Function.Injective
      (fieldUnitsToRelativeIdeleHerbrandH0 K L) := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [← ideleClassToFieldUnitsConnecting_range_eq_ker K L]
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c = 1 := Subsingleton.elim c 1
    subst c
    simp
  · intro hq
    have hqOne : q = 1 := Subgroup.mem_bot.mp hq
    subst q
    exact ⟨1, map_one _⟩

theorem everywhereLocalFieldNormSubgroup_le_global_of_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton
      (letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)))] :
    everywhereLocalFieldNormSubgroup K L ≤
      globalFieldNormSubgroup K L := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  intro x hx
  have hxNorm :
      IdeleGroup.principalIdele K x ∈
        (RelativeIdeleGroup.norm K L).range := by
    rw [
      relativeIdeleNorm_range_eq_allPlaceLocalNormCondition
        (K := K) (L := L)]
    exact hx
  let q : HerbrandH0 (L ≃ₐ[K] L) Lˣ :=
    HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x)
  have hqMap :
      fieldUnitsToRelativeIdeleHerbrandH0 K L q = 1 :=
    fieldUnitsHerbrandH0_map_baseFieldUnit_eq_one_of_mem_norm
      K L x hxNorm
  have hq : q = 1 := by
    apply
      fieldUnitsToRelativeIdeleHerbrandH0_injective_of_subsingleton
        K L
    simpa using hqMap
  have hxTate :
      (baseFieldUnitAsFixedUnit K L x : Lˣ) ∈
        tateNormSubgroup (L ≃ₐ[K] L) Lˣ :=
    (HerbrandH0.mk_eq_one_iff
      (baseFieldUnitAsFixedUnit K L x)).1 hq
  obtain ⟨y, hy⟩ := hxTate
  refine ⟨y, ?_⟩
  apply Units.ext
  apply FaithfulSMul.algebraMap_injective K L
  show
    algebraMap K L
        ((Units.map (Algebra.norm K : L →* K) y : Kˣ) : K) =
      algebraMap K L (x : K)
  have hUnits :
      Units.map (algebraMap K L).toMonoidHom
          (Units.map (Algebra.norm K : L →* K) y) =
        Units.map (algebraMap K L).toMonoidHom x := by
    calc
      Units.map (algebraMap K L).toMonoidHom
          (Units.map (Algebra.norm K : L →* K) y) =
          ∏ τ : L ≃ₐ[K] L,
            Units.map τ.toRingEquiv.toMonoidHom y :=
        RelativeIdeleGroup.fieldNormUnits_eq_prod_conjugates K L y
      _ = tateNorm (L ≃ₐ[K] L) Lˣ y := rfl
      _ = (baseFieldUnitAsFixedUnit K L x : Lˣ) := hy
      _ = Units.map (algebraMap K L).toMonoidHom x := rfl
  exact congrArg Units.val hUnits

noncomputable def hasseNormDiagonal
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Kˣ ⧸ globalFieldNormSubgroup K L →*
      IdeleGroup K ⧸ allPlaceLocalNormCondition (K := K) (L := L) :=
  QuotientGroup.map
    (globalFieldNormSubgroup K L)
    (allPlaceLocalNormCondition (K := K) (L := L))
    (IdeleGroup.principalIdele K)
    globalFieldNormSubgroup_le_everywhereLocalFieldNormSubgroup

@[simp]
theorem hasseNormDiagonal_mk
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (x : Kˣ) :
    hasseNormDiagonal K L
        (QuotientGroup.mk' (globalFieldNormSubgroup K L) x) =
      QuotientGroup.mk'
        (allPlaceLocalNormCondition (K := K) (L := L))
        (IdeleGroup.principalIdele K x) :=
  rfl

theorem hasseNormDiagonal_injective_iff
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Function.Injective (hasseNormDiagonal K L) ↔
      everywhereLocalFieldNormSubgroup K L ≤
        globalFieldNormSubgroup K L := by
  constructor
  · intro hinj x hx
    have hdiag :
        hasseNormDiagonal K L
            (QuotientGroup.mk'
              (globalFieldNormSubgroup K L) x) =
          hasseNormDiagonal K L 1 := by
      rw [map_one, hasseNormDiagonal_mk]
      exact
        (QuotientGroup.eq_one_iff
          (IdeleGroup.principalIdele K x)).2 hx
    have hq :
        QuotientGroup.mk' (globalFieldNormSubgroup K L) x = 1 :=
      hinj hdiag
    exact (QuotientGroup.eq_one_iff x).1 hq
  · intro hlocal
    rw [← MonoidHom.ker_eq_bot_iff]
    apply le_antisymm
    · intro q hq
      refine QuotientGroup.induction_on q ?_ hq
      intro x hx
      have hxlocal :
          x ∈ everywhereLocalFieldNormSubgroup K L := by
        exact
          (QuotientGroup.eq_one_iff
            (IdeleGroup.principalIdele K x)).1 hx
      show
        QuotientGroup.mk'
            (globalFieldNormSubgroup K L) x = 1
      exact (QuotientGroup.eq_one_iff x).2 (hlocal hxlocal)
    · exact bot_le

theorem hasseNormDiagonal_injective_iff_subgroup_eq
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Function.Injective (hasseNormDiagonal K L) ↔
      globalFieldNormSubgroup K L =
        everywhereLocalFieldNormSubgroup K L := by
  rw [hasseNormDiagonal_injective_iff]
  exact
    ⟨fun h => le_antisymm
        globalFieldNormSubgroup_le_everywhereLocalFieldNormSubgroup h,
      fun h => h ▸ le_rfl⟩

theorem hasseNormDiagonal_injective_of_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton
      (letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)))] :
    Function.Injective (hasseNormDiagonal K L) :=
  hasseNormDiagonal_injective_iff.mpr
    (everywhereLocalFieldNormSubgroup_le_global_of_subsingleton
      K L)

theorem hasseNormPrinciple_of_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton
      (letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)))] :
    globalFieldNormSubgroup K L =
      everywhereLocalFieldNormSubgroup K L :=
  (hasseNormDiagonal_injective_iff_subgroup_eq.mp
    (hasseNormDiagonal_injective_of_subsingleton K L))

theorem hasseNormDiagonal_injective_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    Function.Injective (hasseNormDiagonal K L) := by
  obtain ⟨sigma, hsigma⟩ :=
    IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let :
      Subsingleton
        (Multiplicative
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) (-1))) :=
    ideleClass_tateHMinusOne_subsingleton_cyclic
      K L sigma hsigma
  exact hasseNormDiagonal_injective_of_subsingleton K L

theorem hasseNormPrinciple_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    globalFieldNormSubgroup K L =
      everywhereLocalFieldNormSubgroup K L :=
  hasseNormDiagonal_injective_iff_subgroup_eq.mp
    (hasseNormDiagonal_injective_cyclic K L)

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- Catalan.Thaine.DedekindLocalExponent
section
open IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma residue_coboundary_eq_pow_multiplicity
    (R k : Type*) [CommRing R] [IsDedekindDomain R] [Field k]
    (P : HeightOneSpectrum R)
    (tau : R ≃+* R) (hpres : ∀ x : R, tau x ∈ P.asIdeal ↔ x ∈ P.asIdeal)
    (red : R →+* k) (hker : RingHom.ker red = P.asIdeal)
    (hinertia : ∀ x : R, red (tau x) = red x)
    (pi t alpha : R) (eta : Rˣ)
    (hpi : emultiplicity P.asIdeal (Ideal.span {pi}) = 1)
    (ht : t ∉ P.asIdeal) (hpi_action : tau pi = pi * t)
    (halpha : alpha ≠ 0) (heta : tau alpha = (eta : R) * alpha) :
    red (eta : R) = (red t) ^ multiplicity P.asIdeal (Ideal.span {alpha}) := by
  let S := Localization.AtPrime P.asIdeal
  obtain ⟨tauLoc, redLoc, htau, hred, hinertiaLoc⟩ :=
    exists_localized_action_and_residue R k P.asIdeal tau hpres red hker hinertia
  have hpiLoc : IsDiscreteValuationRing.addVal S (algebraMap R S pi) = 1 := by
    rw [local_addVal_eq_emultiplicity, hpi]
  have halphaLoc : algebraMap R S alpha ≠ 0 := by
    intro h
    apply halpha
    apply IsLocalization.injective S P.asIdeal.primeCompl_le_nonZeroDivisors
    simpa only [map_zero] using h
  obtain ⟨n, u, hdecomp, hn⟩ := exists_unit_decomposition_of_addVal_one S
    (algebraMap R S pi) (algebraMap R S alpha) hpiLoc halphaLoc
  let tLoc : Sˣ := (IsLocalization.map_units S (⟨t, ht⟩ : P.asIdeal.primeCompl)).unit
  have htLoc : (tLoc : S) = algebraMap R S t :=
    (IsLocalization.map_units S (⟨t, ht⟩ : P.asIdeal.primeCompl)).unit_spec
  let etaLoc : Sˣ := Units.map (algebraMap R S).toMonoidHom eta
  have hetaLoc : (etaLoc : S) = algebraMap R S (eta : R) := rfl
  have hpiLoc_action : tauLoc (algebraMap R S pi) = (tLoc : S) * algebraMap R S pi := by
    rw [htau, hpi_action, map_mul, htLoc, mul_comm]
  let localFractionAlgebra : Algebra S (FractionRing S) :=
    OreLocalization.instAlgebra (R₀ := S) (R := S) (S := nonZeroDivisors S)
  let sigma : FractionRing S ≃+* FractionRing S :=
    IsFractionRing.ringEquivOfRingEquiv (A := S) (B := S) tauLoc
  have hcompat (x : S) : sigma (algebraMap S (FractionRing S) x) =
      algebraMap S (FractionRing S) (tauLoc x) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := S) (B := S) tauLoc x
  have heq := residue_coboundary_of_uniformizer_decomposition S (FractionRing S) k
    tauLoc sigma hcompat redLoc hinertiaLoc (algebraMap R S pi)
    (irreducible_of_addVal_one S _ hpiLoc).ne_zero tLoc u etaLoc hpiLoc_action
    (algebraMap S (FractionRing S) (algebraMap R S alpha)) (n : ℤ)
    (by simpa only [map_mul, map_pow, zpow_natCast] using
      congrArg (algebraMap S (FractionRing S)) hdecomp)
    (by rw [hcompat, htau, heta, map_mul, map_mul, hetaLoc])
  have hemult : emultiplicity P.asIdeal (Ideal.span {alpha}) = (n : ℕ∞) := by
    rw [← local_addVal_eq_emultiplicity R P alpha]
    exact hn
  have hmult : multiplicity P.asIdeal (Ideal.span {alpha}) = n :=
    multiplicity_eq_of_emultiplicity_eq_some hemult
  have hredEta : redLoc (etaLoc : S) = red (eta : R) := by
    rw [hetaLoc]
    exact hred (eta : R)
  have hredT : redLoc (tLoc : S) = red t := by
    rw [htLoc]
    exact hred t
  simpa only [hredEta, hredT, zpow_natCast, hmult] using heq

end Catalan.Thaine
end
end


-- Catalan.Thaine.NormFibers
section
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan.Thaine

lemma multiplicity_relNorm_eq_degree_mul_of_unramified
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (I : Ideal (𝓞 L)) (hI : I ≠ ⊥)
    (hIinv : ∀ sigma : L ≃ₐ[F] L,
      Ideal.map (A3.integralAut sigma).toRingHom I = I)
    (v : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver v.asIdeal]
    (hram : ∀ Q : v.asIdeal.primesOver (𝓞 L), Q.1.ramificationIdx (𝓞 F) = 1) :
    multiplicity v.asIdeal (Ideal.relNorm (𝓞 F) I) =
      Module.finrank F L * multiplicity P.asIdeal I := by
  classical
  let normFiberFintype : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
    (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  have hsum : (∑ Q : v.asIdeal.primesOver (𝓞 L), Q.1.inertiaDeg (𝓞 F)) =
      Module.finrank F L := by
    have h := Ideal.sum_ramification_inertia_eq_card v.asIdeal (𝓞 L) (G := L ≃ₐ[F] L)
    simpa only [hram, one_mul, IsGalois.card_aut_eq_finrank] using h
  have hm (Q : v.asIdeal.primesOver (𝓞 L)) :
      multiplicity Q.1 I = multiplicity P.asIdeal I := by
    let Qh : HeightOneSpectrum (𝓞 L) :=
      ⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.2⟩
    have normFiberPrimeOver : Qh.asIdeal.LiesOver v.asIdeal := Q.2.2
    exact (multiplicity_eq_of_invariant_same_fiber F L I hIinv v P Qh).symm
  rw [multiplicity_relNorm_eq_finsum F L I hI v, finsum_eq_sum_of_fintype]
  simp_rw [hm]
  rw [← Finset.sum_mul, hsum]

lemma multiplicity_relNorm_eq_of_unique_inertia_one
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L]
    (I : Ideal (𝓞 L)) (hI : I ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver v.asIdeal]
    (hf : P.asIdeal.inertiaDeg (𝓞 F) = 1)
    (huniq : ∀ Q : HeightOneSpectrum (𝓞 L), Q.asIdeal.LiesOver v.asIdeal → Q = P) :
    multiplicity v.asIdeal (Ideal.relNorm (𝓞 F) I) = multiplicity P.asIdeal I := by
  let P' : v.asIdeal.primesOver (𝓞 L) := Ideal.primesOver.mk v.asIdeal P.asIdeal
  have hQeq (Q : v.asIdeal.primesOver (𝓞 L)) : Q = P' := by
    let Qh : HeightOneSpectrum (𝓞 L) :=
      ⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.2⟩
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal (huniq Qh Q.2.2))
  rw [multiplicity_relNorm_eq_finsum F L I hI v,
    finsum_eq_single _ P' (fun Q hne => (hne (hQeq Q)).elim)]
  change P.asIdeal.inertiaDeg (𝓞 F) * multiplicity P.asIdeal I = _
  rw [hf, one_mul]

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralNormPowers
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance normPowersCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

local instance normPowersGalComm (p : ℕ) [Fact p.Prime] :
    CommGroup (G p (A3.Bsub p p)) := UnitModule.cyclotomicGalCommGroup p (A3.Bsub p p)

lemma literalNormMap_eq_mul_iota
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (A3.Bsub p p)ˣ) :
    literalFieldUnitMap p (literalNormMap p a) =
      a * actUnit p (A3.Bsub p p) (ι p (A3.Bsub p p)) a := by
  apply Units.ext
  exact literal_norm_eq_mul_iota p hp2 (a : A3.Bsub p p)

lemma literal_norm_upow_compat
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (A3.Bsub p p)ˣ)
    (Theta : R p (A3.Bsub p p)) :
    literalFieldUnitMap p (upow p (A3.F p) (literalNormMap p a) (literalRestrictionRing p Theta)) =
      upow p (A3.Bsub p p) a
        ((1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1) * Theta) := by
  have h1 : upow p (A3.Bsub p p) a 1 = a := by
    change upow p (A3.Bsub p p) a (MonoidAlgebra.single 1 1) = a
    rw [upow_single, zpow_one]
    rfl
  have hpair : a * actUnit p (A3.Bsub p p) (ι p (A3.Bsub p p)) a =
      upow p (A3.Bsub p p) a (1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1) := by
    rw [upow_add, h1, upow_single, zpow_one]
  rw [literal_field_upow_compat, literalNormMap_eq_mul_iota p hp2, hpair, ← upow_mul, mul_comm]

end Catalan.Thaine
end
end

