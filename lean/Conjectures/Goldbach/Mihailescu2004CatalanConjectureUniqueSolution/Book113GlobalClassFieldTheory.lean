import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book106GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book107GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book108GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidueNaturality
section
open scoped IsMulCommutative

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open GlobalClassFields
open KummerTheory
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

universe u

private noncomputable abbrev naturalityIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] : CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance instanceGlobalNormResidueNaturality1NaturalityIdeleClassCommGroup :
    CatalanProofSupport.instanceType (@naturalityIdeleClassCommGroup) := @naturalityIdeleClassCommGroup


local instance ideleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F]
    : IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance ideleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

private theorem finiteGaloisSubextension_eq_of_field_eq
    {G : Type u} [Group G] [TopologicalSpace G]
    {K : ClosedSubgroup G}
    (A B : FiniteGaloisSubextension K)
    (h : A.field = B.field) :
    A = B := by
  cases A with
  | mk A hA nA fA =>
      cases B with
      | mk B hB nB fB =>
          dsimp only at h
          cases h
          rfl

private theorem finiteGaloisSubextension_transport_eq_of_field_eq
    {G : Type u} [Group G] [TopologicalSpace G]
    {A B : FiniteAbstractField G}
    (hAB : A = B)
    (P : FiniteGaloisSubextension A.field)
    (Q : FiniteGaloisSubextension B.field)
    (hfield : P.field = Q.field) :
    Eq.mp
      (congrArg
        (fun X : FiniteAbstractField G =>
          FiniteGaloisSubextension X.field)
        hAB)
      P = Q := by
  cases hAB
  exact finiteGaloisSubextension_eq_of_field_eq P Q hfield

private theorem rationalAmbientFixedAddEquiv_transport_apply_val
    {A B : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)}
    (hAB : A = B)
    {X : Type} [AddGroup X]
    (e : X ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation A.field)
    (x : X) :
    ((Eq.mp
        (congrArg
          (fun Y : FiniteAbstractField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
            X ≃+ ambientFixedAddSubgroup
              rationalIdeleClassRepresentation Y.field)
          hAB)
        e x).1) =
      (e x).1 := by
  cases hAB
  rfl

private theorem addSubgroupCongr_apply_val
    {A : Type} [AddGroup A]
    {H K : AddSubgroup A}
    (h : H = K) (x : H) :
    ((AddEquiv.addSubgroupCongr h x).1 : A) = x.1 := by
  cases h
  rfl

private theorem rationalIdeleClassEquivFixed_congr_apply_val
    {A B : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (h : A = B)
    (e : B ≃ₐ[ℚ] A)
    (he : e.trans (IntermediateField.equivOfEq h) =
      (AlgEquiv.refl : B ≃ₐ[ℚ] B))
    (c : Additive (IdeleClassGroup B)) :
    ((rationalIdeleClassEquivFixed A)
        (MulEquiv.toAdditive (ideleClassCongr e) c)).1 =
      ((rationalIdeleClassEquivFixed B) c).1 := by
  cases h
  have he' : e = AlgEquiv.refl := by
    apply AlgEquiv.ext
    intro x
    have hx := DFunLike.congr_fun he x
    change e x = x at hx
    exact hx
  rw [he']
  have hc :
      MulEquiv.toAdditive
          (ideleClassCongr (AlgEquiv.refl : A ≃ₐ[ℚ] A)) c = c := by
    cases c with
    | ofMul c =>
        exact congrArg Additive.ofMul (ideleClassCongr_refl c)
  rw [hc]

private theorem rationalIdeleClassEquivFixed_transport_baseEquiv_val
    {T : Type} [Field T] [NumberField T]
    {A B : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (h : A = B) (e : T ≃ₐ[ℚ] B)
    (c : IdeleClassGroup T) :
    ((rationalIdeleClassEquivFixed A)
      (Additive.ofMul
        (ideleClassCongr (K := T) (M := A)
          (e.trans (IntermediateField.equivOfEq h).symm) c))).1 =
    ((rationalIdeleClassEquivFixed B)
      (Additive.ofMul (ideleClassCongr (K := T) (M := B) e c))).1 := by
  cases h
  have he :
      e.trans (IntermediateField.equivOfEq (rfl : A = A)).symm = e := by
    ext x
    rfl
  rw [he]

private def extensionQuotientMulEquivOfEq
    {G : Type u} [Group G] [TopologicalSpace G]
    {H H' J J' : ClosedSubgroup G}
    (hH : H = H') (hJ : J = J')
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hJH' : J'.toSubgroup ≤ H'.toSubgroup)
    [(CyclicCohomology.extensionSubgroup H J hJH).Normal]
    [(CyclicCohomology.extensionSubgroup H' J' hJH').Normal] :
    (H.toSubgroup ⧸ CyclicCohomology.extensionSubgroup H J hJH) ≃*
      (H'.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H' J' hJH') := by
  cases hH
  cases hJ
  exact MulEquiv.refl _

@[simp]
private theorem extensionQuotientMulEquivOfEq_mk
    {G : Type u} [Group G] [TopologicalSpace G]
    {H H' J J' : ClosedSubgroup G}
    (hH : H = H') (hJ : J = J')
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hJH' : J'.toSubgroup ≤ H'.toSubgroup)
    [(CyclicCohomology.extensionSubgroup H J hJH).Normal]
    [(CyclicCohomology.extensionSubgroup H' J' hJH').Normal]
    (σ : H.toSubgroup) :
    extensionQuotientMulEquivOfEq hH hJ hJH hJH'
        (QuotientGroup.mk σ) =
      QuotientGroup.mk
        ((MulEquiv.subgroupCongr
          (congrArg ClosedSubgroup.toSubgroup hH)) σ) := by
  cases hH
  cases hJ
  rfl

private theorem closedSubgroupCongr_apply_val
    {G : Type u} [Group G] [TopologicalSpace G]
    {H H' : ClosedSubgroup G}
    (hH : H = H') (σ : H.toSubgroup) :
    (((MulEquiv.subgroupCongr
        (congrArg ClosedSubgroup.toSubgroup hH)) σ).1 : G) = σ.1 := by
  cases hH
  rfl

private def abelianizedExtensionQuotientAddEquiv_transportBase
    {G : Type u} [Group G] [TopologicalSpace G]
    {A B : FiniteAbstractField G}
    (hAB : A = B)
    (P : FiniteGaloisSubextension A.field)
    {X : Type} [AddGroup X]
    (e : Additive (Group.Abelianization P.extensionQuotient) ≃+ X) :
    Additive
        (Group.Abelianization
          (Eq.mp
            (congrArg
              (fun Y : FiniteAbstractField G =>
                FiniteGaloisSubextension Y.field)
              hAB)
            P).extensionQuotient) ≃+ X := by
  cases hAB
  exact e

private def abelianizedExtensionQuotientAddEquiv_transportExtension
    {G : Type u} [Group G] [TopologicalSpace G]
    {K : ClosedSubgroup G}
    {P Q : FiniteGaloisSubextension K}
    (hPQ : P = Q)
    {X : Type} [AddGroup X]
    (e : Additive (Group.Abelianization P.extensionQuotient) ≃+ X) :
    Additive (Group.Abelianization Q.extensionQuotient) ≃+ X := by
  cases hPQ
  exact e

private def extensionQuotientMulEquiv_transportFiniteGalois
    {G : Type u} [Group G] [TopologicalSpace G]
    {A B : FiniteAbstractField G}
    (hAB : A = B)
    (P : FiniteGaloisSubextension A.field)
    {Q : FiniteGaloisSubextension B.field}
    (hPQ :
      Eq.mp
        (congrArg
          (fun Y : FiniteAbstractField G =>
            FiniteGaloisSubextension Y.field)
          hAB)
        P = Q) :
    Q.extensionQuotient ≃* P.extensionQuotient := by
  cases hAB
  cases hPQ
  exact MulEquiv.refl _

@[simp]
private theorem extensionQuotientMulEquiv_transportFiniteGalois_mk
    {G : Type u} [Group G] [TopologicalSpace G]
    {A B : FiniteAbstractField G}
    (hAB : A = B)
    (P : FiniteGaloisSubextension A.field)
    {Q : FiniteGaloisSubextension B.field}
    (hPQ :
      Eq.mp
        (congrArg
          (fun Y : FiniteAbstractField G =>
            FiniteGaloisSubextension Y.field)
          hAB)
        P = Q)
    (σ : B.field.toSubgroup) :
    extensionQuotientMulEquiv_transportFiniteGalois hAB P hPQ
        (Q.extensionQuotientMk σ) =
      P.extensionQuotientMk
        ((MulEquiv.subgroupCongr
          (congrArg ClosedSubgroup.toSubgroup
            (congrArg FiniteAbstractField.field hAB).symm)) σ) := by
  cases hAB
  cases hPQ
  rfl

private theorem abelianizedCanonicalEquiv_transportFiniteGalois
    {G : Type u} [Group G] [TopologicalSpace G]
    {A B : FiniteAbstractField G}
    (hAB : A = B)
    (P : FiniteGaloisSubextension A.field)
    {Q : FiniteGaloisSubextension B.field}
    (hPQ :
      Eq.mp
        (congrArg
          (fun Y : FiniteAbstractField G =>
            FiniteGaloisSubextension Y.field)
          hAB)
        P = Q)
    {X : Type} [CommGroup X]
    (e : P.extensionQuotient ≃* X) :
    abelianizedExtensionQuotientAddEquiv_transportExtension hPQ
        (abelianizedExtensionQuotientAddEquiv_transportBase
          hAB P
          (MulEquiv.toAdditive
            (e.abelianizationCongr.trans
              (Group.Abelianization.equivOfComm : X ≃* Group.Abelianization X).symm))) =
      MulEquiv.toAdditive
        (((extensionQuotientMulEquiv_transportFiniteGalois
            hAB P hPQ).trans e).abelianizationCongr.trans
          (Group.Abelianization.equivOfComm : X ≃* Group.Abelianization X).symm) := by
  cases hAB
  cases hPQ
  rfl

private def rationalFiniteNormResidueValue
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteGaloisSubextension K.field)
    {C X : Type} [AddGroup C] [AddGroup X]
    (eIdele : C ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation K.field)
    (eGalois : Additive (Group.Abelianization L.extensionQuotient) ≃+ X)
    (c : C) : X := by
  letI :
      Finite
        (K.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            K.field L.field L.below) :=
    L.finite
  exact
    eGalois
      (rationalCyclotomicDegreeData.normResidueSymbol
        rationalIdeleClassRepresentation
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        K L
        (finiteNormClass rationalIdeleClassRepresentation
          K.field L.field L.below (eIdele c)))

private theorem rationalFiniteNormResidueValue_transportBase
    {A B : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)}
    (hAB : A = B)
    (P : FiniteGaloisSubextension A.field)
    {C X : Type} [AddGroup C] [AddGroup X]
    (eIdele : C ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation A.field)
    (eGalois : Additive (Group.Abelianization P.extensionQuotient) ≃+ X)
    (c : C) :
    rationalFiniteNormResidueValue A P eIdele eGalois c =
      rationalFiniteNormResidueValue B
        (Eq.mp
          (congrArg
            (fun Y : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension Y.field)
            hAB)
          P)
        (Eq.mp
          (congrArg
            (fun Y : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              C ≃+ ambientFixedAddSubgroup
                rationalIdeleClassRepresentation Y.field)
            hAB)
          eIdele)
        (abelianizedExtensionQuotientAddEquiv_transportBase
          hAB P eGalois)
        c := by
  cases hAB
  rfl

private theorem rationalFiniteNormResidueValue_transportExtension
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    {P Q : FiniteGaloisSubextension K.field}
    (hPQ : P = Q)
    {C X : Type} [AddGroup C] [AddGroup X]
    (eIdele : C ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation K.field)
    (eGalois : Additive (Group.Abelianization P.extensionQuotient) ≃+ X)
    (c : C) :
    rationalFiniteNormResidueValue K P eIdele eGalois c =
      rationalFiniteNormResidueValue K Q eIdele
        (abelianizedExtensionQuotientAddEquiv_transportExtension
          hPQ eGalois)
        c := by
  cases hPQ
  rfl

private theorem abelianizationCongrToComm_apply
    {Q R : Type*} [Group Q] [CommGroup R]
    (e : Q ≃* R) (q : Q) :
    MulEquiv.toAdditive
        (e.abelianizationCongr.trans
          (Group.Abelianization.equivOfComm : R ≃* Group.Abelianization R).symm)
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul (e q) := by
  apply Additive.toMul.injective
  change
    (Group.Abelianization.equivOfComm : R ≃* Group.Abelianization R).symm
        (e.abelianizationCongr (Group.Abelianization.of q)) = e q
  rw [abelianizationCongr_of]
  exact
    (Group.Abelianization.equivOfComm : R ≃* Group.Abelianization R).symm_apply_apply _

private theorem commutativeAbelianizationEquiv_apply
    {Q R : Type*} [CommGroup Q] [Group R]
    (e : Q ≃* R) (q : Q) :
    MulEquiv.toAdditive
        ((Group.Abelianization.equivOfComm : Q ≃* Group.Abelianization Q).symm.trans e)
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul (e q) := by
  apply Additive.toMul.injective
  change
    e ((Group.Abelianization.equivOfComm : Q ≃* Group.Abelianization Q).symm
      (Group.Abelianization.of q)) = e q
  exact congrArg e
    ((Group.Abelianization.equivOfComm : Q ≃* Group.Abelianization Q).symm_apply_apply q)

section AbstractFixedFieldInclusion

variable
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)

local instance naturalityAbstractFixedFieldBaseQuotientFinite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (le_baseField H.field)) :=
  H.finite

local instance naturalityAbstractFixedFieldRelativeQuotientFinite :
    Finite
      (H.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H.field P.field P.below) :=
  P.finite

noncomputable local instance
    naturalityAbstractFixedFieldFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) H.field H.finite

noncomputable local instance
    naturalityAbstractRelativeFixedFieldFiniteDimensional :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    H.field P.field P.below H.finite P.finite

local instance naturalityAbstractFixedFieldRelativeScalarTower :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance
    naturalityAbstractRelativeFixedFieldAbsoluteFiniteDimensional :
    FiniteDimensional ℚ
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below)

noncomputable local instance naturalityAbstractFixedFieldNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  NumberField.of_module_finite ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) H.field)

noncomputable local instance
    naturalityAbstractRelativeFixedFieldNumberField :
    NumberField
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below)

noncomputable local instance
    naturalityAbstractRelativeFixedFieldIsGalois :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    H.field P.field P.below P.normal

noncomputable local instance
    naturalityAbstractRelativeFixedFieldIsAbelianGalois :
    IsAbelianGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois P

private theorem
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below
    let j : E →ₐ[ℚ] SeparableClosure ℚ :=
      E.val.restrictScalars ℚ
    numberFieldEmbeddedBaseSubgroup F E j = H.field := by
  dsimp only
  have hi :
      numberFieldEmbeddedLowerEmbedding
          (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
          (abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) P.below)
          ((abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) P.below).val.restrictScalars ℚ) =
        (abstractFixedField
          ℚ (SeparableClosure ℚ) H.field).val := by
    ext x
    rfl
  have hRange :
      (numberFieldEmbeddedLowerEmbedding
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below)
        ((abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below).val.restrictScalars ℚ)).fieldRange =
        abstractFixedField ℚ (SeparableClosure ℚ) H.field := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change
        numberFieldEmbeddedLowerEmbedding
            (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
            (abstractRelativeFixedField
              ℚ (SeparableClosure ℚ) P.below)
            ((abstractRelativeFixedField
              ℚ (SeparableClosure ℚ) P.below).val.restrictScalars ℚ) y ∈
          abstractFixedField ℚ (SeparableClosure ℚ) H.field
      rw [hi]
      exact y.property
    · intro hx
      refine ⟨⟨x, hx⟩, ?_⟩
      rw [hi]
      rfl
  rw [numberFieldEmbeddedBaseSubgroup, hRange]
  exact
    closedFixingSubgroup_abstractFixedField_eq
      ℚ (SeparableClosure ℚ) H.field

private theorem
    numberFieldEmbeddedTopSubgroup_abstractFixedFieldInclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below
    let j : E →ₐ[ℚ] SeparableClosure ℚ :=
      E.val.restrictScalars ℚ
    numberFieldEmbeddedTopSubgroup F E j = P.field := by
  dsimp only
  rw [numberFieldEmbeddedTopSubgroup]
  have hjRangeSelf :
      ((abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below).val.restrictScalars ℚ).fieldRange =
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below).restrictScalars ℚ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hjRange :
      ((abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below).val.restrictScalars ℚ).fieldRange =
        abstractFixedField ℚ (SeparableClosure ℚ) P.field := by
    exact hjRangeSelf.trans
      (IntermediateField.extendScalars_restrictScalars
        (abstractFixedField_le
          ℚ (SeparableClosure ℚ) P.below))
  rw [hjRange]
  exact
    closedFixingSubgroup_abstractFixedField_eq
      ℚ (SeparableClosure ℚ) P.field

private theorem rationalFiniteNormResidueValue_transportToAbstractExtension
    {A : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)}
    (hAH : A = H)
    (L : FiniteGaloisSubextension A.field)
    (hLP :
      Eq.mp
          (congrArg
            (fun Y : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension Y.field)
            hAH)
          L =
        P.toFiniteGaloisExtension)
    {C X : Type} [AddGroup C] [AddGroup X]
    (eIdele : C ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation A.field)
    (eGalois : Additive (Group.Abelianization L.extensionQuotient) ≃+ X)
    (c : C) :
    rationalFiniteNormResidueValue A L eIdele eGalois c =
      rationalFiniteNormResidueValue H P.toFiniteGaloisExtension
        (Eq.mp
          (congrArg
            (fun Y : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              C ≃+ ambientFixedAddSubgroup
                rationalIdeleClassRepresentation Y.field)
            hAH)
          eIdele)
        (abelianizedExtensionQuotientAddEquiv_transportExtension hLP
          (abelianizedExtensionQuotientAddEquiv_transportBase
            hAH L eGalois))
        c := by
  calc
    _ = rationalFiniteNormResidueValue H
        (Eq.mp
          (congrArg
            (fun Y : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension Y.field)
            hAH)
          L)
        (Eq.mp
          (congrArg
            (fun Y : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              C ≃+ ambientFixedAddSubgroup
                rationalIdeleClassRepresentation Y.field)
            hAH)
          eIdele)
        (abelianizedExtensionQuotientAddEquiv_transportBase hAH L eGalois)
        c :=
      rationalFiniteNormResidueValue_transportBase
        (A := A) (B := H) (C := C) (X := X)
        hAH L eIdele eGalois c
    _ = _ :=
      rationalFiniteNormResidueValue_transportExtension
        (K := H)
        (P := Eq.mp
          (congrArg
            (fun Y : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension Y.field)
            hAH)
          L)
        (Q := P.toFiniteGaloisExtension) (C := C) (X := X)
        hLP
        (Eq.mp
          (congrArg
            (fun Y : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              C ≃+ ambientFixedAddSubgroup
                rationalIdeleClassRepresentation Y.field)
            hAH)
          eIdele)
        (abelianizedExtensionQuotientAddEquiv_transportBase hAH L eGalois)
        c

private theorem rationalFiniteNormResidueValue_abstractFixedField_eq_ambient
    (c : IdeleClassGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :
    rationalFiniteNormResidueValue H P.toFiniteGaloisExtension
        (rationalAbstractFixedFieldIdeleClassEquivFixed H.field)
        (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H P)
        (Additive.ofMul c) =
      ambientFixedGlobalNormResidueAddMonoidHom H P
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          H.field (Additive.ofMul c)) := by
  let eRec :=
    rationalCyclotomicDegreeData.normResidueSymbol
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      H P.toFiniteGaloisExtension
  let eGal :=
    abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H P
  change
    eGal
        (eRec
          (finiteNormClass rationalIdeleClassRepresentation
            H.field P.field P.below
            (rationalAbstractFixedFieldIdeleClassEquivFixed
              H.field (Additive.ofMul c)))) =
      eGal
        (eRec
          (finiteNormClass rationalIdeleClassRepresentation
            H.field P.field P.below
            (rationalAbstractFixedFieldIdeleClassEquivFixed
              H.field (Additive.ofMul c))))
  rfl

private theorem rationalFiniteNormResidueValue_abstractFixedField_apply
    (c : IdeleClassGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :
    Additive.toMul
        (rationalFiniteNormResidueValue H P.toFiniteGaloisExtension
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field)
          (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup
            H P)
          (Additive.ofMul c)) =
      abstractFixedFieldGlobalNormResidueMonoidHom H P c := by
  let a :=
    rationalAbstractFixedFieldIdeleClassEquivFixed
      H.field (Additive.ofMul c)
  have hAbstract :=
    abstractFixedFieldGlobalNormResidueMonoidHom_fixed_apply H P a
  calc
    _ = Additive.toMul
        (ambientFixedGlobalNormResidueAddMonoidHom H P
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            H.field (Additive.ofMul c))) := by
      exact congrArg Additive.toMul
        (rationalFiniteNormResidueValue_abstractFixedField_eq_ambient
          (H := H) (P := P) c)
    _ = _ := by
      simpa only [a, AddEquiv.symm_apply_apply, toMul_ofMul] using
        hAbstract.symm

private theorem
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below
    let j : E →ₐ[ℚ] SeparableClosure ℚ :=
      E.val.restrictScalars ℚ
    numberFieldEmbeddedFiniteAbstractField F E j = H := by
  dsimp only
  exact FiniteAbstractField.eq_of_field_eq _ _
    (numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P)

private theorem
    numberFieldEmbeddedIdeleClassEquivAmbientFixed_transport_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (c : Additive
      (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below
    let j : E →ₐ[ℚ] SeparableClosure ℚ :=
      E.val.restrictScalars ℚ
    let HEmbedded :=
      numberFieldEmbeddedFiniteAbstractField F E j
    let hHEmbedded : HEmbedded = H :=
      numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
    Eq.mp
        (congrArg
          (fun X : FiniteAbstractField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
            Additive (IdeleClassGroup F) ≃+
              ambientFixedAddSubgroup
                rationalIdeleClassRepresentation X.field)
          hHEmbedded)
        (numberFieldEmbeddedIdeleClassEquivAmbientFixed F E j) c =
      rationalAbstractFixedFieldIdeleClassEquivFixed H.field c := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  have hBase :
      numberFieldEmbeddedBaseSubgroup F E j = H.field :=
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P
  have hHEmbedded :
      numberFieldEmbeddedFiniteAbstractField F E j = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  have hFixedBase :
      abstractFixedField ℚ (SeparableClosure ℚ)
          (numberFieldEmbeddedBaseSubgroup F E j) = F :=
    congrArg
      (abstractFixedField ℚ (SeparableClosure ℚ)) hBase
  let eBase : F ≃ₐ[ℚ] F :=
    (numberFieldEmbeddedAbstractBaseFieldEquiv F E j).trans
      (IntermediateField.equivOfEq hFixedBase)
  have heBase :
      eBase = (AlgEquiv.refl : F ≃ₐ[ℚ] F) := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change x.1 = x.1
    rfl
  let hEmbeddedQuotientFinite :=
    numberFieldEmbeddedAbsoluteQuotientFinite F E j
  let hEmbeddedFixedFiniteDimensional :=
    numberFieldEmbeddedAbstractFixedFieldFiniteDimensional F E j
  apply Subtype.ext
  rw [rationalAmbientFixedAddEquiv_transport_apply_val
    hHEmbedded
    (numberFieldEmbeddedIdeleClassEquivAmbientFixed F E j) c]
  dsimp only [numberFieldEmbeddedIdeleClassEquivAmbientFixed]
  simp only [AddEquiv.trans_apply]
  change
    ((rationalIdeleClassEquivFixed
        (abstractFixedField ℚ (SeparableClosure ℚ)
          (numberFieldEmbeddedBaseSubgroup F E j)))
      (MulEquiv.toAdditive
        (ideleClassCongr
          (numberFieldEmbeddedAbstractBaseFieldEquiv F E j)) c)).1 =
      ((rationalIdeleClassEquivFixed F) c).1
  exact rationalIdeleClassEquivFixed_congr_apply_val
    hFixedBase
    (numberFieldEmbeddedAbstractBaseFieldEquiv F E j)
    heBase c

private theorem
    numberFieldEmbeddedFiniteGaloisSubextension_transport_eq
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below
    let j : E →ₐ[ℚ] SeparableClosure ℚ :=
      E.val.restrictScalars ℚ
    let HEmbedded :=
      numberFieldEmbeddedFiniteAbstractField F E j
    let PEmbedded : FiniteGaloisSubextension HEmbedded.field :=
      numberFieldEmbeddedFiniteGaloisSubextension F E j
    let hHEmbedded : HEmbedded = H :=
      numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
    Eq.mp
        (congrArg
          (fun X : FiniteAbstractField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
            FiniteGaloisSubextension X.field)
          hHEmbedded)
        PEmbedded =
      P.toFiniteGaloisExtension := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  let PEmbedded : FiniteGaloisSubextension HEmbedded.field :=
    numberFieldEmbeddedFiniteGaloisSubextension F E j
  have hHEmbedded : HEmbedded = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  exact finiteGaloisSubextension_transport_eq_of_field_eq
    hHEmbedded PEmbedded P.toFiniteGaloisExtension
    (numberFieldEmbeddedTopSubgroup_abstractFixedFieldInclusion H P)

private noncomputable def
    abstractFixedFieldInclusionEmbeddedExtensionQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    P.toFiniteGaloisExtension.extensionQuotient ≃*
      Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  have hBase :
      numberFieldEmbeddedBaseSubgroup F E j = H.field :=
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P
  have hTop :
      numberFieldEmbeddedTopSubgroup F E j = P.field :=
    numberFieldEmbeddedTopSubgroup_abstractFixedFieldInclusion H P
  letI hAlgebra : Algebra F (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra F E j
  let eSep :=
    numberFieldEmbeddedSeparableClosureEquiv F E j
  letI hEmbeddedExtensionNormal :
      (CyclicCohomology.extensionSubgroup
        (numberFieldEmbeddedBaseSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup F E j)).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal F E j
  exact
    P.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
      ((extensionQuotientMulEquivOfEq
        hBase.symm hTop.symm P.below
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup F E j)).trans
      (ambientEmbeddedExtensionQuotientEquivGaloisGroup
        ℚ F E j eSep))

private noncomputable def
    abstractFixedFieldInclusionCanonicalExtensionQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    P.toFiniteGaloisExtension.extensionQuotient ≃*
      Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) := by
  exact
    P.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
      (abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field P.field P.below P.normal)

private noncomputable def
    abstractFixedFieldInclusionEmbeddedExtensionQuotientValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient) :
    Gal(
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) /
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :=
  abstractFixedFieldInclusionEmbeddedExtensionQuotientEquiv H P q

private noncomputable def
    abstractFixedFieldInclusionCanonicalExtensionQuotientValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient) :
    Gal(
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) /
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :=
  abstractFixedFieldInclusionCanonicalExtensionQuotientEquiv H P q

private noncomputable def
    abstractFixedFieldInclusionEmbeddedExtensionQuotientApplyVal
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) : SeparableClosure ℚ :=
  (abstractFixedFieldInclusionEmbeddedExtensionQuotientValue H P q x :
    SeparableClosure ℚ)

private noncomputable def
    abstractFixedFieldInclusionCanonicalExtensionQuotientApplyVal
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) : SeparableClosure ℚ :=
  (abstractFixedFieldInclusionCanonicalExtensionQuotientValue H P q x :
    SeparableClosure ℚ)

private noncomputable def
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup) :
    Gal(
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) /
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  have hBase :
      numberFieldEmbeddedBaseSubgroup F E j = H.field :=
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P
  letI hAlgebra : Algebra F (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra F E j
  let eSep :=
    numberFieldEmbeddedSeparableClosureEquiv F E j
  letI hEmbeddedExtensionNormal :
      (CyclicCohomology.extensionSubgroup
        (numberFieldEmbeddedBaseSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup F E j)).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal F E j
  let σEmbedded :
      (numberFieldEmbeddedBaseSubgroup F E j).toSubgroup :=
    (MulEquiv.subgroupCongr
      (congrArg ClosedSubgroup.toSubgroup hBase.symm)) σ
  exact
    ambientEmbeddedExtensionQuotientEquivGaloisGroup
      ℚ F E j eSep (QuotientGroup.mk σEmbedded)

private noncomputable def
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkApplyVal
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) : SeparableClosure ℚ :=
  (abstractFixedFieldInclusionAmbientEmbeddedQuotientMkValue H P σ x :
    SeparableClosure ℚ)

private noncomputable def
    abstractFixedFieldInclusionRebasedAutomorphismApplyVal
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) : SeparableClosure ℚ := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  have hBase :
      numberFieldEmbeddedBaseSubgroup F E j = H.field :=
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P
  let σEmbedded :
      (numberFieldEmbeddedBaseSubgroup F E j).toSubgroup :=
    (MulEquiv.subgroupCongr
      (congrArg ClosedSubgroup.toSubgroup hBase.symm)) σ
  exact σEmbedded.1.1 (x : SeparableClosure ℚ)

private theorem
    abstractFixedFieldInclusionEmbeddedExtensionQuotientValue_mk
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup) :
    abstractFixedFieldInclusionEmbeddedExtensionQuotientValue H P
        (P.toFiniteGaloisExtension.extensionQuotientMk σ) =
      abstractFixedFieldInclusionAmbientEmbeddedQuotientMkValue H P σ := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  have hBase :
      numberFieldEmbeddedBaseSubgroup F E j = H.field :=
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P
  have hTop :
      numberFieldEmbeddedTopSubgroup F E j = P.field :=
    numberFieldEmbeddedTopSubgroup_abstractFixedFieldInclusion H P
  let hAlgebra : Algebra F (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra F E j
  let eSep :=
    numberFieldEmbeddedSeparableClosureEquiv F E j
  let hEmbeddedExtensionNormal :
      (CyclicCohomology.extensionSubgroup
        (numberFieldEmbeddedBaseSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup F E j)).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal F E j
  simp only [
    abstractFixedFieldInclusionEmbeddedExtensionQuotientValue,
    abstractFixedFieldInclusionEmbeddedExtensionQuotientEquiv,
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkValue,
    MulEquiv.trans_apply,
    FiniteGaloisSubextension.extensionQuotientMk_apply]
  exact congrArg
    (ambientEmbeddedExtensionQuotientEquivGaloisGroup ℚ F E j eSep)
    (extensionQuotientMulEquivOfEq_mk
      hBase.symm hTop.symm P.below
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup F E j) σ)

private theorem
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkApplyVal_eq_rebased
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) :
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkApplyVal H P σ x =
      abstractFixedFieldInclusionRebasedAutomorphismApplyVal H P σ x := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  have hBase :
      numberFieldEmbeddedBaseSubgroup F E j = H.field :=
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P
  let hAlgebra : Algebra F (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra F E j
  let eSep :=
    numberFieldEmbeddedSeparableClosureEquiv F E j
  let hEmbeddedExtensionNormal :
      (CyclicCohomology.extensionSubgroup
        (numberFieldEmbeddedBaseSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup F E j)).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal F E j
  let σEmbedded :
      (numberFieldEmbeddedBaseSubgroup F E j).toSubgroup :=
    (MulEquiv.subgroupCongr
      (congrArg ClosedSubgroup.toSubgroup hBase.symm)) σ
  have hmk :=
    ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
      ℚ F E j eSep σEmbedded x
  change
    (ambientEmbeddedExtensionQuotientEquivGaloisGroup
        ℚ F E j eSep (QuotientGroup.mk σEmbedded) x :
        SeparableClosure ℚ) =
      σEmbedded.1.1 (x : SeparableClosure ℚ) at hmk
  simpa only [
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkApplyVal,
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkValue,
    abstractFixedFieldInclusionRebasedAutomorphismApplyVal] using hmk

private theorem
    abstractFixedFieldInclusionRebasedAutomorphismApplyVal_eq
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) :
    abstractFixedFieldInclusionRebasedAutomorphismApplyVal H P σ x =
      σ.1.1 (x : SeparableClosure ℚ) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  have hBase :
      numberFieldEmbeddedBaseSubgroup F E j = H.field :=
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P
  let σEmbedded :
      (numberFieldEmbeddedBaseSubgroup F E j).toSubgroup :=
    (MulEquiv.subgroupCongr
      (congrArg ClosedSubgroup.toSubgroup hBase.symm)) σ
  have hσEmbedded :
      (σEmbedded.1 : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) = σ.1 :=
    closedSubgroupCongr_apply_val hBase.symm σ
  change σEmbedded.1.1 (x : SeparableClosure ℚ) = _
  rw [hσEmbedded]

private theorem
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkValue_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) :
    abstractFixedFieldInclusionAmbientEmbeddedQuotientMkApplyVal H P σ x =
      σ.1.1 (x : SeparableClosure ℚ) := by
  exact
    (abstractFixedFieldInclusionAmbientEmbeddedQuotientMkApplyVal_eq_rebased
      H P σ x).trans
      (abstractFixedFieldInclusionRebasedAutomorphismApplyVal_eq H P σ x)

private theorem
    abstractFixedFieldInclusionEmbeddedExtensionQuotientEquiv_mk_val
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) :
    abstractFixedFieldInclusionEmbeddedExtensionQuotientApplyVal H P
        (P.toFiniteGaloisExtension.extensionQuotientMk σ) x =
      σ.1.1 (x : SeparableClosure ℚ) := by
  calc
    _ = abstractFixedFieldInclusionAmbientEmbeddedQuotientMkApplyVal
        H P σ x := by
      exact congrArg
        (fun g => (g x : SeparableClosure ℚ))
        (abstractFixedFieldInclusionEmbeddedExtensionQuotientValue_mk
          H P σ)
    _ = _ :=
      abstractFixedFieldInclusionAmbientEmbeddedQuotientMkValue_apply
        H P σ x

private theorem
    abstractFixedFieldInclusionCanonicalExtensionQuotientEquiv_mk_val
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup)
    (x : abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below) :
    abstractFixedFieldInclusionCanonicalExtensionQuotientApplyVal H P
        (P.toFiniteGaloisExtension.extensionQuotientMk σ) x =
      σ.1.1 (x : SeparableClosure ℚ) := by
  simp only [
    abstractFixedFieldInclusionCanonicalExtensionQuotientApplyVal,
    abstractFixedFieldInclusionCanonicalExtensionQuotientValue,
    abstractFixedFieldInclusionCanonicalExtensionQuotientEquiv,
    MulEquiv.trans_apply,
    FiniteGaloisSubextension.extensionQuotientMk_apply]
  exact
    (abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
      ℚ (SeparableClosure ℚ)
      H.field P.field P.below P.normal σ x).symm

private theorem
    abstractFixedFieldInclusionExtensionQuotientEquiv_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient) :
    abstractFixedFieldInclusionEmbeddedExtensionQuotientValue H P q =
      abstractFixedFieldInclusionCanonicalExtensionQuotientValue H P q := by
  refine P.toFiniteGaloisExtension.extensionQuotient_inductionOn
    (motive := fun q =>
      abstractFixedFieldInclusionEmbeddedExtensionQuotientValue H P q =
        abstractFixedFieldInclusionCanonicalExtensionQuotientValue H P q)
    q ?_
  intro σ
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact
    (abstractFixedFieldInclusionEmbeddedExtensionQuotientEquiv_mk_val
      H P σ x).trans
      (abstractFixedFieldInclusionCanonicalExtensionQuotientEquiv_mk_val
        H P σ x).symm

private noncomputable def
    abstractFixedFieldInclusionTransportedExtensionQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    P.toFiniteGaloisExtension.extensionQuotient ≃*
      Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  let PEmbedded : FiniteGaloisSubextension HEmbedded.field :=
    numberFieldEmbeddedFiniteGaloisSubextension F E j
  have hHEmbedded : HEmbedded = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  have hPEmbedded :
      Eq.mp
          (congrArg
            (fun X : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension X.field)
            hHEmbedded)
          PEmbedded =
        P.toFiniteGaloisExtension :=
    numberFieldEmbeddedFiniteGaloisSubextension_transport_eq H P
  exact
    (extensionQuotientMulEquiv_transportFiniteGalois
      hHEmbedded PEmbedded hPEmbedded).trans
      (numberFieldEmbeddedExtensionQuotientEquivGaloisGroup F E j)

private noncomputable def
    abstractFixedFieldInclusionTransportedExtensionQuotientValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient) :
    Gal(
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) /
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :=
  abstractFixedFieldInclusionTransportedExtensionQuotientEquiv H P q

private theorem
    abstractFixedFieldInclusionTransportedExtensionQuotientValue_mk
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (σ : H.field.toSubgroup) :
    abstractFixedFieldInclusionTransportedExtensionQuotientValue H P
        (P.toFiniteGaloisExtension.extensionQuotientMk σ) =
      abstractFixedFieldInclusionEmbeddedExtensionQuotientValue H P
        (P.toFiniteGaloisExtension.extensionQuotientMk σ) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  have hBase :
      numberFieldEmbeddedBaseSubgroup F E j = H.field :=
    numberFieldEmbeddedBaseSubgroup_abstractFixedFieldInclusion H P
  have hTop :
      numberFieldEmbeddedTopSubgroup F E j = P.field :=
    numberFieldEmbeddedTopSubgroup_abstractFixedFieldInclusion H P
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  let PEmbedded : FiniteGaloisSubextension HEmbedded.field :=
    numberFieldEmbeddedFiniteGaloisSubextension F E j
  have hHEmbedded : HEmbedded = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  have hPEmbedded :
      Eq.mp
          (congrArg
            (fun X : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension X.field)
            hHEmbedded)
          PEmbedded =
        P.toFiniteGaloisExtension :=
    numberFieldEmbeddedFiniteGaloisSubextension_transport_eq H P
  let hAlgebra : Algebra F (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra F E j
  let eSep :=
    numberFieldEmbeddedSeparableClosureEquiv F E j
  let hEmbeddedExtensionNormal :
      (CyclicCohomology.extensionSubgroup
        (numberFieldEmbeddedBaseSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup F E j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup F E j)).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal F E j
  have hFieldEq :
      (congrArg FiniteAbstractField.field hHEmbedded).symm = hBase.symm :=
    Subsingleton.elim _ _
  simp only [
    abstractFixedFieldInclusionTransportedExtensionQuotientValue,
    abstractFixedFieldInclusionEmbeddedExtensionQuotientValue,
    abstractFixedFieldInclusionTransportedExtensionQuotientEquiv,
    abstractFixedFieldInclusionEmbeddedExtensionQuotientEquiv,
    MulEquiv.trans_apply,
    extensionQuotientMulEquiv_transportFiniteGalois_mk,
    FiniteGaloisSubextension.extensionQuotientMk_apply,
    numberFieldEmbeddedExtensionQuotientEquivGaloisGroup]
  rw [hFieldEq]
  change
    ambientEmbeddedExtensionQuotientEquivGaloisGroup ℚ F E j eSep
        (QuotientGroup.mk
          ((MulEquiv.subgroupCongr
            (congrArg ClosedSubgroup.toSubgroup hBase.symm)) σ)) = _
  exact
    (congrArg
      (ambientEmbeddedExtensionQuotientEquivGaloisGroup ℚ F E j eSep)
      (extensionQuotientMulEquivOfEq_mk
        hBase.symm hTop.symm P.below
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup F E j) σ)).symm

private theorem
    abstractFixedFieldInclusionTransportedExtensionQuotientEquiv_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient) :
    abstractFixedFieldInclusionTransportedExtensionQuotientValue H P q =
      abstractFixedFieldInclusionEmbeddedExtensionQuotientValue H P q := by
  refine P.toFiniteGaloisExtension.extensionQuotient_inductionOn
    (motive := fun q =>
      abstractFixedFieldInclusionTransportedExtensionQuotientValue H P q =
        abstractFixedFieldInclusionEmbeddedExtensionQuotientValue H P q)
    q ?_
  intro σ
  exact abstractFixedFieldInclusionTransportedExtensionQuotientValue_mk
    H P σ

private noncomputable def
    abstractFixedFieldInclusionTransportedAbelianizedEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    Additive
        (Group.Abelianization
          P.toFiniteGaloisExtension.extensionQuotient) ≃+
      Additive
        (Gal(
          (abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) P.below) /
          (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  let PEmbedded : FiniteGaloisSubextension HEmbedded.field :=
    numberFieldEmbeddedFiniteGaloisSubextension F E j
  have hHEmbedded : HEmbedded = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  have hPEmbedded :
      Eq.mp
          (congrArg
            (fun X : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension X.field)
            hHEmbedded)
          PEmbedded =
        P.toFiniteGaloisExtension :=
    numberFieldEmbeddedFiniteGaloisSubextension_transport_eq H P
  exact
    abelianizedExtensionQuotientAddEquiv_transportExtension hPEmbedded
      (abelianizedExtensionQuotientAddEquiv_transportBase
        hHEmbedded PEmbedded
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
          F E j))

private noncomputable def
    abstractFixedFieldInclusionTransportedCanonicalAbelianizedEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    Additive
        (Group.Abelianization
          P.toFiniteGaloisExtension.extensionQuotient) ≃+
      Additive
        (Gal(
          (abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) P.below) /
          (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) := by
  let Q :=
    Gal(
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) /
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field))
  exact
    MulEquiv.toAdditive
      ((MulEquiv.abelianizationCongr
        (abstractFixedFieldInclusionTransportedExtensionQuotientEquiv H P)).trans
          (Group.Abelianization.equivOfComm : Q ≃* Group.Abelianization Q).symm)

private noncomputable def
    abstractFixedFieldInclusionTransportedAbelianizedValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (z : Additive
      (Group.Abelianization P.toFiniteGaloisExtension.extensionQuotient)) :
    Additive
      (Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :=
  abstractFixedFieldInclusionTransportedAbelianizedEquiv H P z

private noncomputable def
    abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (z : Additive
      (Group.Abelianization P.toFiniteGaloisExtension.extensionQuotient)) :
    Additive
      (Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :=
  abstractFixedFieldInclusionTransportedCanonicalAbelianizedEquiv H P z

private noncomputable def
    abstractFixedFieldInclusionCanonicalAbelianizedValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (z : Additive
      (Group.Abelianization P.toFiniteGaloisExtension.extensionQuotient)) :
    Additive
      (Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :=
  abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H P z

private theorem
    abstractFixedFieldInclusionTransportedAbelianizedValue_eq_canonical
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (z : Additive
      (Group.Abelianization P.toFiniteGaloisExtension.extensionQuotient)) :
    abstractFixedFieldInclusionTransportedAbelianizedValue H P z =
      abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue
        H P z := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  let PEmbedded : FiniteGaloisSubextension HEmbedded.field :=
    numberFieldEmbeddedFiniteGaloisSubextension F E j
  have hHEmbedded : HEmbedded = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  have hPEmbedded :
      Eq.mp
          (congrArg
            (fun X : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension X.field)
            hHEmbedded)
          PEmbedded =
        P.toFiniteGaloisExtension :=
    numberFieldEmbeddedFiniteGaloisSubextension_transport_eq H P
  let qEmbedded : PEmbedded.extensionQuotient ≃* Gal(E / F) :=
    numberFieldEmbeddedExtensionQuotientEquivGaloisGroup F E j
  have hCanonical :
      abstractFixedFieldInclusionTransportedAbelianizedEquiv H P =
        abstractFixedFieldInclusionTransportedCanonicalAbelianizedEquiv
          H P := by
    simpa only [
      abstractFixedFieldInclusionTransportedAbelianizedEquiv,
      abstractFixedFieldInclusionTransportedCanonicalAbelianizedEquiv,
      abstractFixedFieldInclusionTransportedExtensionQuotientEquiv,
      numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup,
      qEmbedded] using
      (abelianizedCanonicalEquiv_transportFiniteGalois
        hHEmbedded PEmbedded hPEmbedded qEmbedded)
  exact DFunLike.congr_fun hCanonical z

private theorem
    abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue_of
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient) :
    abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue H P
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul
        (abstractFixedFieldInclusionTransportedExtensionQuotientValue
          H P q) := by
  simpa only [
    abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue,
    abstractFixedFieldInclusionTransportedCanonicalAbelianizedEquiv,
    abstractFixedFieldInclusionTransportedExtensionQuotientValue] using
    (abelianizationCongrToComm_apply
      (abstractFixedFieldInclusionTransportedExtensionQuotientEquiv H P) q)

private theorem
    abstractFixedFieldInclusionCanonicalAbelianizedValue_of
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (q : P.toFiniteGaloisExtension.extensionQuotient) :
    abstractFixedFieldInclusionCanonicalAbelianizedValue H P
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul
        (abstractFixedFieldInclusionCanonicalExtensionQuotientValue
          H P q) := by
  let hRawQuotientCommGroup :
      CommGroup P.toFiniteGaloisExtension.extensionQuotient :=
    { (inferInstance :
        Group P.toFiniteGaloisExtension.extensionQuotient) with
      mul_comm := P.commutative.is_comm.comm }
  let qAbstractRaw :=
    abstractFixedFieldInclusionCanonicalExtensionQuotientEquiv H P
  change
    MulEquiv.toAdditive
        ((Group.Abelianization.equivOfComm :
          P.toFiniteGaloisExtension.extensionQuotient ≃*
            Group.Abelianization
              P.toFiniteGaloisExtension.extensionQuotient).symm.trans
          qAbstractRaw)
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul (qAbstractRaw q)
  exact commutativeAbelianizationEquiv_apply qAbstractRaw q

private theorem
    abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue_eq
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (z : Additive
      (Group.Abelianization P.toFiniteGaloisExtension.extensionQuotient)) :
    abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue H P z =
      abstractFixedFieldInclusionCanonicalAbelianizedValue H P z := by
  let q : P.toFiniteGaloisExtension.extensionQuotient :=
    Quotient.out z.toMul
  have hz : Additive.ofMul (Group.Abelianization.of q) = z := by
    apply Additive.ext
    exact Quotient.out_eq' z.toMul
  rw [← hz]
  calc
    _ = Additive.ofMul
        (abstractFixedFieldInclusionTransportedExtensionQuotientValue
          H P q) :=
      abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue_of
        H P q
    _ = Additive.ofMul
        (abstractFixedFieldInclusionEmbeddedExtensionQuotientValue
          H P q) :=
      congrArg Additive.ofMul
        (abstractFixedFieldInclusionTransportedExtensionQuotientEquiv_apply
          H P q)
    _ = Additive.ofMul
        (abstractFixedFieldInclusionCanonicalExtensionQuotientValue
          H P q) :=
      congrArg Additive.ofMul
        (abstractFixedFieldInclusionExtensionQuotientEquiv_apply H P q)
    _ = _ :=
      (abstractFixedFieldInclusionCanonicalAbelianizedValue_of H P q).symm

private theorem
    abstractFixedFieldInclusionTransportedAbelianizedValue_eq
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (z : Additive
      (Group.Abelianization P.toFiniteGaloisExtension.extensionQuotient)) :
    abstractFixedFieldInclusionTransportedAbelianizedValue H P z =
      abstractFixedFieldInclusionCanonicalAbelianizedValue H P z :=
  (abstractFixedFieldInclusionTransportedAbelianizedValue_eq_canonical
    H P z).trans
    (abstractFixedFieldInclusionTransportedCanonicalAbelianizedValue_eq
      H P z)

private noncomputable def
    abstractFixedFieldInclusionEmbeddedNormResidueValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (c : Additive
      (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :
    Additive
      (Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  let PEmbedded : FiniteGaloisSubextension HEmbedded.field :=
    numberFieldEmbeddedFiniteGaloisSubextension F E j
  exact
    rationalFiniteNormResidueValue HEmbedded PEmbedded
      (numberFieldEmbeddedIdeleClassEquivAmbientFixed F E j)
      (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
        F E j)
      c

private noncomputable def
    abstractFixedFieldInclusionTransportedNormResidueValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (c : Additive
      (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :
    Additive
      (Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  have hHEmbedded : HEmbedded = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  let eIdeleEmbedded :=
    numberFieldEmbeddedIdeleClassEquivAmbientFixed F E j
  let eIdeleOverH :
      Additive (IdeleClassGroup F) ≃+
        ambientFixedAddSubgroup rationalIdeleClassRepresentation H.field :=
    Eq.mp
      (congrArg
        (fun X : FiniteAbstractField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
          Additive (IdeleClassGroup F) ≃+
            ambientFixedAddSubgroup
              rationalIdeleClassRepresentation X.field)
        hHEmbedded)
      eIdeleEmbedded
  exact
    rationalFiniteNormResidueValue H P.toFiniteGaloisExtension
      eIdeleOverH
      (abstractFixedFieldInclusionTransportedAbelianizedEquiv H P)
      c

private noncomputable def
    abstractFixedFieldInclusionCanonicalNormResidueValue
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (c : Additive
      (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :
    Additive
      (Gal(
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) /
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :=
  rationalFiniteNormResidueValue H P.toFiniteGaloisExtension
    (rationalAbstractFixedFieldIdeleClassEquivFixed H.field)
    (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H P)
    c

private theorem
    abstractFixedFieldInclusionEmbeddedNormResidueValue_eq_transported
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (c : Additive
      (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :
    abstractFixedFieldInclusionEmbeddedNormResidueValue H P c =
      abstractFixedFieldInclusionTransportedNormResidueValue H P c := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  let PEmbedded : FiniteGaloisSubextension HEmbedded.field :=
    numberFieldEmbeddedFiniteGaloisSubextension F E j
  have hHEmbedded : HEmbedded = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  have hPEmbedded :
      Eq.mp
          (congrArg
            (fun X : FiniteAbstractField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
              FiniteGaloisSubextension X.field)
            hHEmbedded)
          PEmbedded =
        P.toFiniteGaloisExtension :=
    numberFieldEmbeddedFiniteGaloisSubextension_transport_eq H P
  let eIdeleEmbedded :=
    numberFieldEmbeddedIdeleClassEquivAmbientFixed F E j
  let eGaloisEmbedded :=
    numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup F E j
  simpa only [
    abstractFixedFieldInclusionEmbeddedNormResidueValue,
    abstractFixedFieldInclusionTransportedNormResidueValue,
    abstractFixedFieldInclusionTransportedAbelianizedEquiv,
    eIdeleEmbedded,
    eGaloisEmbedded] using
    (rationalFiniteNormResidueValue_transportToAbstractExtension
      (H := H) (P := P)
      (A := HEmbedded)
      (C := Additive (IdeleClassGroup F))
      (X := Additive Gal(E / F))
      hHEmbedded PEmbedded hPEmbedded
      eIdeleEmbedded eGaloisEmbedded c)

private theorem rationalFiniteNormResidueValue_congr_apply
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteGaloisSubextension K.field)
    {C X : Type} [AddGroup C] [AddGroup X]
    (eIdele eIdele' : C ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation K.field)
    (eGalois eGalois' :
      Additive (Group.Abelianization L.extensionQuotient) ≃+ X)
    (c : C)
    (heIdele : eIdele c = eIdele' c)
    (heGalois : ∀ z, eGalois z = eGalois' z) :
    rationalFiniteNormResidueValue K L eIdele eGalois c =
      rationalFiniteNormResidueValue K L eIdele' eGalois' c := by
  unfold rationalFiniteNormResidueValue
  rw [heIdele]
  exact heGalois _

private theorem
    abstractFixedFieldInclusionTransportedNormResidueValue_eq_canonical
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (c : Additive
      (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :
    abstractFixedFieldInclusionTransportedNormResidueValue H P c =
      abstractFixedFieldInclusionCanonicalNormResidueValue H P c := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let j : E →ₐ[ℚ] SeparableClosure ℚ :=
    E.val.restrictScalars ℚ
  let HEmbedded :=
    numberFieldEmbeddedFiniteAbstractField F E j
  have hHEmbedded : HEmbedded = H :=
    numberFieldEmbeddedFiniteAbstractField_abstractFixedFieldInclusion H P
  let eIdeleEmbedded :=
    numberFieldEmbeddedIdeleClassEquivAmbientFixed F E j
  let eIdeleOverH :
      Additive (IdeleClassGroup F) ≃+
        ambientFixedAddSubgroup rationalIdeleClassRepresentation H.field :=
    Eq.mp
      (congrArg
        (fun X : FiniteAbstractField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) =>
          Additive (IdeleClassGroup F) ≃+
            ambientFixedAddSubgroup
              rationalIdeleClassRepresentation X.field)
        hHEmbedded)
      eIdeleEmbedded
  simpa only [
    abstractFixedFieldInclusionTransportedNormResidueValue,
    abstractFixedFieldInclusionCanonicalNormResidueValue,
    eIdeleEmbedded,
    eIdeleOverH] using
    (rationalFiniteNormResidueValue_congr_apply
      H P.toFiniteGaloisExtension
      eIdeleOverH
      (rationalAbstractFixedFieldIdeleClassEquivFixed H.field)
      (abstractFixedFieldInclusionTransportedAbelianizedEquiv H P)
      (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H P)
      c
      (numberFieldEmbeddedIdeleClassEquivAmbientFixed_transport_apply H P c)
      (fun z => abstractFixedFieldInclusionTransportedAbelianizedValue_eq
        H P z))

private theorem
    abstractFixedFieldInclusionEmbeddedNormResidueValue_eq
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field)
    (c : Additive
      (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field))) :
    abstractFixedFieldInclusionEmbeddedNormResidueValue H P c =
      abstractFixedFieldInclusionCanonicalNormResidueValue H P c :=
  (abstractFixedFieldInclusionEmbeddedNormResidueValue_eq_transported
    H P c).trans
    (abstractFixedFieldInclusionTransportedNormResidueValue_eq_canonical
      H P c)

theorem
    globalNormResidueMonoidHomOfEmbedding_abstractFixedFieldInclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension H.field) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below
    let j : E →ₐ[ℚ] SeparableClosure ℚ :=
      E.val.restrictScalars ℚ
    globalNormResidueMonoidHomOfEmbedding F E j =
      abstractFixedFieldGlobalNormResidueMonoidHom H P := by
  dsimp only
  apply MonoidHom.ext
  intro c
  rw [globalNormResidueMonoidHomOfEmbedding_apply]
  change
    Additive.toMul
        (abstractFixedFieldInclusionEmbeddedNormResidueValue
          H P (Additive.ofMul c)) =
      abstractFixedFieldGlobalNormResidueMonoidHom H P c
  calc
    _ = Additive.toMul
        (abstractFixedFieldInclusionCanonicalNormResidueValue
          H P (Additive.ofMul c)) :=
      congrArg Additive.toMul
        (abstractFixedFieldInclusionEmbeddedNormResidueValue_eq
          H P (Additive.ofMul c))
    _ = _ := by
      simpa only [abstractFixedFieldInclusionCanonicalNormResidueValue] using
        (rationalFiniteNormResidueValue_abstractFixedField_apply
          (H := H) (P := P) c)

end AbstractFixedFieldInclusion

section EmbeddedNumberFieldRestriction

variable
    (K K' L L' : Type)
    [Field K] [NumberField K]
    [Field K'] [NumberField K']
    [Field L] [NumberField L]
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K L] [Algebra K L']
    [Algebra K' L'] [Algebra L L']
    [IsScalarTower K K' L'] [IsScalarTower K L L']

private theorem numberFieldEmbeddedBaseSubgroup_baseChange_eq
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    numberFieldEmbeddedBaseSubgroup K K'
        (numberFieldEmbeddedLowerEmbedding K' L' j) =
      numberFieldEmbeddedBaseSubgroup K L
        (j.comp (IsScalarTower.toAlgHom ℚ L L')) := by
  have hi :
      numberFieldEmbeddedLowerEmbedding K K'
          (numberFieldEmbeddedLowerEmbedding K' L' j) =
        numberFieldEmbeddedLowerEmbedding K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L')) := by
    ext x
    simp only [numberFieldEmbeddedLowerEmbedding, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom']
    rw [← IsScalarTower.algebraMap_apply K K' L',
      ← IsScalarTower.algebraMap_apply K L L']
  simp only [numberFieldEmbeddedBaseSubgroup, hi]

omit [Field K] [NumberField K]
    [Algebra K K'] [Algebra K L'] [IsScalarTower K K' L'] in

private theorem numberFieldEmbeddedTopSubgroup_baseChange_eq
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    numberFieldEmbeddedTopSubgroup K K'
        (numberFieldEmbeddedLowerEmbedding K' L' j) =
      numberFieldEmbeddedBaseSubgroup K' L' j := by
  rfl

private noncomputable def numberFieldEmbeddedBaseChangeBaseEquiv
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    (numberFieldEmbeddedBaseSubgroup K K'
        (numberFieldEmbeddedLowerEmbedding K' L' j)).toSubgroup ≃*
      (numberFieldEmbeddedBaseSubgroup K L
        (j.comp (IsScalarTower.toAlgHom ℚ L L'))).toSubgroup :=
  MulEquiv.subgroupCongr
    (congrArg ClosedSubgroup.toSubgroup
      (numberFieldEmbeddedBaseSubgroup_baseChange_eq K K' L L' j))

private theorem numberFieldEmbeddedBaseChangeExtensionSubgroup_map_eq
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    (CyclicCohomology.extensionSubgroup
        (numberFieldEmbeddedBaseSubgroup K K'
          (numberFieldEmbeddedLowerEmbedding K' L' j))
        (numberFieldEmbeddedTopSubgroup K K'
          (numberFieldEmbeddedLowerEmbedding K' L' j))
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K K'
          (numberFieldEmbeddedLowerEmbedding K' L' j))).map
          (numberFieldEmbeddedBaseChangeBaseEquiv K K' L L' j).toMonoidHom =
      CyclicCohomology.extensionSubgroup
        (numberFieldEmbeddedBaseSubgroup K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L')))
        (numberFieldEmbeddedBaseSubgroup K' L' j)
        (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j) := by
  let e := numberFieldEmbeddedBaseChangeBaseEquiv K K' L L' j
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change
      ((e y :
          (numberFieldEmbeddedBaseSubgroup K L
            (j.comp (IsScalarTower.toAlgHom ℚ L L'))).toSubgroup) :
          SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) ∈
        (numberFieldEmbeddedBaseSubgroup K' L' j).toSubgroup
    dsimp only [e, numberFieldEmbeddedBaseChangeBaseEquiv]
    rw [MulEquiv.subgroupCongr_apply]
    exact hy
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change
      (((e.symm x :
          (numberFieldEmbeddedBaseSubgroup K K'
            (numberFieldEmbeddedLowerEmbedding K' L' j)).toSubgroup) :
          SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) ∈
        (numberFieldEmbeddedTopSubgroup K K'
          (numberFieldEmbeddedLowerEmbedding K' L' j)).toSubgroup)
    dsimp only [e, numberFieldEmbeddedBaseChangeBaseEquiv]
    rw [MulEquiv.subgroupCongr_symm_apply]
    exact hx

private theorem numberFieldEmbeddedBaseChangeExtensionSubgroup_normal
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    (CyclicCohomology.extensionSubgroup
      (numberFieldEmbeddedBaseSubgroup K L
        (j.comp (IsScalarTower.toAlgHom ℚ L L')))
      (numberFieldEmbeddedBaseSubgroup K' L' j)
      (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)).Normal := by
  let e := numberFieldEmbeddedBaseChangeBaseEquiv K K' L L' j
  have hNormal :=
    (numberFieldEmbeddedExtensionSubgroup_normal K K'
      (numberFieldEmbeddedLowerEmbedding K' L' j)).map
        e.toMonoidHom e.surjective
  rw [numberFieldEmbeddedBaseChangeExtensionSubgroup_map_eq
    K K' L L' j] at hNormal
  exact hNormal

noncomputable local instance
    numberFieldEmbeddedBaseChangeExtensionSubgroupNormal
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    (CyclicCohomology.extensionSubgroup
      (numberFieldEmbeddedBaseSubgroup K L
        (j.comp (IsScalarTower.toAlgHom ℚ L L')))
      (numberFieldEmbeddedBaseSubgroup K' L' j)
      (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)).Normal :=
  numberFieldEmbeddedBaseChangeExtensionSubgroup_normal K K' L L' j

private theorem numberFieldEmbeddedBaseChangeExtensionQuotient_finite
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    Finite
      ((numberFieldEmbeddedBaseSubgroup K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L'))).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (numberFieldEmbeddedBaseSubgroup K L
            (j.comp (IsScalarTower.toAlgHom ℚ L L')))
          (numberFieldEmbeddedBaseSubgroup K' L' j)
          (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)) := by
  let e := numberFieldEmbeddedBaseChangeBaseEquiv K K' L L' j
  let N :=
    CyclicCohomology.extensionSubgroup
      (numberFieldEmbeddedBaseSubgroup K K'
        (numberFieldEmbeddedLowerEmbedding K' L' j))
      (numberFieldEmbeddedTopSubgroup K K'
        (numberFieldEmbeddedLowerEmbedding K' L' j))
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K K'
        (numberFieldEmbeddedLowerEmbedding K' L' j))
  let M :=
    CyclicCohomology.extensionSubgroup
      (numberFieldEmbeddedBaseSubgroup K L
        (j.comp (IsScalarTower.toAlgHom ℚ L L')))
      (numberFieldEmbeddedBaseSubgroup K' L' j)
      (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)
  let hNNormal : N.Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal K K'
      (numberFieldEmbeddedLowerEmbedding K' L' j)
  let hMNormal : M.Normal :=
    numberFieldEmbeddedBaseChangeExtensionSubgroup_normal K K' L L' j
  let hNFinite :
      Finite
        ((numberFieldEmbeddedBaseSubgroup K K'
            (numberFieldEmbeddedLowerEmbedding K' L' j)).toSubgroup ⧸ N) :=
    numberFieldEmbeddedExtensionQuotient_finite K K'
      (numberFieldEmbeddedLowerEmbedding K' L' j)
  have hmap : N.map e.toMonoidHom = M :=
    numberFieldEmbeddedBaseChangeExtensionSubgroup_map_eq K K' L L' j
  have hle : N ≤ M.comap e.toMonoidHom := by
    rw [← hmap]
    exact Subgroup.le_comap_map e.toMonoidHom N
  let f :
      ((numberFieldEmbeddedBaseSubgroup K K'
          (numberFieldEmbeddedLowerEmbedding K' L' j)).toSubgroup ⧸ N) →*
        ((numberFieldEmbeddedBaseSubgroup K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L'))).toSubgroup ⧸ M) :=
    QuotientGroup.map N M e.toMonoidHom hle
  have hmk : Function.Surjective
      (QuotientGroup.mk ∘ e :
        (numberFieldEmbeddedBaseSubgroup K K'
            (numberFieldEmbeddedLowerEmbedding K' L' j)).toSubgroup →
          (numberFieldEmbeddedBaseSubgroup K L
              (j.comp (IsScalarTower.toAlgHom ℚ L L'))).toSubgroup ⧸ M) :=
    QuotientGroup.mk_surjective.comp e.surjective
  have hsurj : Function.Surjective f :=
    QuotientGroup.map_surjective_of_surjective
      (N := N) M e.toMonoidHom hmk hle
  exact Finite.of_surjective f hsurj

noncomputable local instance
    numberFieldEmbeddedBaseChangeExtensionQuotientFinite
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    Finite
      ((numberFieldEmbeddedBaseSubgroup K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L'))).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (numberFieldEmbeddedBaseSubgroup K L
            (j.comp (IsScalarTower.toAlgHom ℚ L L')))
          (numberFieldEmbeddedBaseSubgroup K' L' j)
          (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)) :=
  numberFieldEmbeddedBaseChangeExtensionQuotient_finite K K' L L' j

noncomputable local instance
    numberFieldEmbeddedBaseChangeBaseFixedFieldFiniteDimensional
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L')))) :=
  numberFieldEmbeddedAbstractFixedFieldFiniteDimensional K L
    (j.comp (IsScalarTower.toAlgHom ℚ L L'))

noncomputable local instance
    numberFieldEmbeddedBaseChangeRelativeFixedFieldFiniteDimensional
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L'))))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldEmbeddedBaseSubgroup K L
      (j.comp (IsScalarTower.toAlgHom ℚ L L')))
    (numberFieldEmbeddedBaseSubgroup K' L' j)
    (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)
    (numberFieldEmbeddedAbsoluteQuotientFinite K L
      (j.comp (IsScalarTower.toAlgHom ℚ L L')))
    (numberFieldEmbeddedBaseChangeExtensionQuotientFinite K K' L L' j)

local instance
    numberFieldEmbeddedBaseChangeRelativeFixedFieldScalarTower
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L'))))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance
    numberFieldEmbeddedBaseChangeRelativeFixedFieldAbsoluteFiniteDimensional
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)) :=
  FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedBaseSubgroup K L
        (j.comp (IsScalarTower.toAlgHom ℚ L L'))))
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j))

noncomputable local instance
    numberFieldEmbeddedBaseChangeRelativeFixedFieldNumberField
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j))

noncomputable local instance
    numberFieldEmbeddedBaseChangeRelativeFixedFieldIsGalois
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L
          (j.comp (IsScalarTower.toAlgHom ℚ L L'))))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    (numberFieldEmbeddedBaseSubgroup K L
      (j.comp (IsScalarTower.toAlgHom ℚ L L')))
    (numberFieldEmbeddedBaseSubgroup K' L' j)
    (numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j)
    (numberFieldEmbeddedBaseChangeExtensionSubgroupNormal K K' L L' j)

theorem
    numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup_restriction
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ)
    (z :
      Group.Abelianization
        (numberFieldEmbeddedFiniteGaloisSubextension
          K' L' j).extensionQuotient) :
    let jLower : L →ₐ[ℚ] SeparableClosure ℚ :=
      j.comp (IsScalarTower.toAlgHom ℚ L L')
    let H :=
      numberFieldEmbeddedBaseSubgroup K L jLower
    let H' :=
      numberFieldEmbeddedBaseSubgroup K' L' j
    let J :=
      numberFieldEmbeddedTopSubgroup K L jLower
    let J' :=
      numberFieldEmbeddedTopSubgroup K' L' j
    let hH'H :=
      numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j
    let hJ'J :=
      numberFieldEmbeddedTopSubgroup_le_of_tower K K' L L' j
    let hJH :=
      numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L jLower
    let hJ'H' :=
      numberFieldEmbeddedTopSubgroup_le_baseSubgroup K' L' j
    letI _ :
        (CyclicCohomology.extensionSubgroup H J hJH).Normal :=
      numberFieldEmbeddedExtensionSubgroup_normal K L jLower
    letI _ :
        (CyclicCohomology.extensionSubgroup H' J' hJ'H').Normal :=
      numberFieldEmbeddedExtensionSubgroup_normal K' L' j
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (Additive.toMul
          (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
            K' L' j (Additive.ofMul z))) =
      Additive.toMul
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
          K L jLower
          (MonoidHom.toAdditive
            (normResidueNaturalityAbelianizedRestriction
              H H' J J'
              hJH hJ'H'
              hH'H hJ'J)
            (Additive.ofMul z))) := by
  dsimp only
  let jLower : L →ₐ[ℚ] SeparableClosure ℚ :=
    j.comp (IsScalarTower.toAlgHom ℚ L L')
  let H :=
    numberFieldEmbeddedBaseSubgroup K L jLower
  let H' :=
    numberFieldEmbeddedBaseSubgroup K' L' j
  let J :=
    numberFieldEmbeddedTopSubgroup K L jLower
  let J' :=
    numberFieldEmbeddedTopSubgroup K' L' j
  let hH'H :=
    numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j
  let hJ'J :=
    numberFieldEmbeddedTopSubgroup_le_of_tower K K' L L' j
  let hJH :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup
      K L jLower
  let hJ'H' :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup
      K' L' j
  let hLowerNormal :
      (CyclicCohomology.extensionSubgroup H J hJH).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal K L jLower
  let hUpperNormal :
      (CyclicCohomology.extensionSubgroup H' J' hJ'H').Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal K' L' j
  let qLower :=
    numberFieldEmbeddedExtensionQuotientEquivGaloisGroup
      K L jLower
  let qUpper :=
    numberFieldEmbeddedExtensionQuotientEquivGaloisGroup
      K' L' j
  let qLowerRaw :
      (H.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H J hJH) ≃*
        Gal(L / K) := by
    exact
      { qLower.toEquiv with
        map_mul' := fun x y => qLower.map_mul x y }
  let qUpperRaw :
      (H'.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H' J' hJ'H') ≃*
        Gal(L' / K') := by
    exact
      { qUpper.toEquiv with
        map_mul' := fun x y => qUpper.map_mul x y }
  let restrictActual :
      Gal(L' / K') →* Gal(L / K) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K)
  obtain ⟨q, rfl⟩ :=
    QuotientGroup.mk_surjective z
  obtain ⟨σ, rfl⟩ :=
    (numberFieldEmbeddedFiniteGaloisSubextension
      K' L' j).extensionQuotientMk_surjective q
  change
    restrictActual
        ((Group.Abelianization.equivOfComm (H := Gal(L' / K'))).symm
          (qUpperRaw.abelianizationCongr
            (Group.Abelianization.of (QuotientGroup.mk σ)))) =
      (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
        (qLowerRaw.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            H H' J J' hJH hJ'H' hH'H hJ'J
            (Group.Abelianization.of (QuotientGroup.mk σ))))
  rw [normResidueNaturalityAbelianizedRestriction_of_mk,
    abelianizationCongr_of, abelianizationCongr_of]
  change
    restrictActual (qUpperRaw (QuotientGroup.mk σ)) =
      qLowerRaw
        (QuotientGroup.mk (Subgroup.inclusion hH'H σ))
  apply AlgEquiv.ext
  intro x
  apply jLower.injective
  let hUpperAlgebra : Algebra K' (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra K' L' j
  let eUpper :=
    numberFieldEmbeddedSeparableClosureEquiv K' L' j
  let hLowerAlgebra : Algebra K (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra K L jLower
  let eLower :=
    numberFieldEmbeddedSeparableClosureEquiv K L jLower
  calc
    jLower
        (restrictActual
          (qUpperRaw (QuotientGroup.mk σ)) x) =
        j
          ((qUpperRaw (QuotientGroup.mk σ))
            (algebraMap L L' x)) := by
      exact congrArg j
        (AlgEquiv.restrictNormal_commutes
          ((AlgEquiv.restrictScalarsHom K)
            (qUpperRaw (QuotientGroup.mk σ)))
          L x)
    _ = σ.1.1
        (j (algebraMap L L' x)) := by
      exact
        ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
          ℚ K' L' j eUpper σ (algebraMap L L' x)
    _ = (Subgroup.inclusion hH'H σ).1.1
        (jLower x) := rfl
    _ = jLower
        (qLowerRaw
          (QuotientGroup.mk
            (Subgroup.inclusion hH'H σ)) x) := by
      exact
        (ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
          ℚ K L jLower eLower
          (Subgroup.inclusion hH'H σ) x).symm

theorem numberFieldEmbeddedIdeleClassEquivAmbientFixed_relativeNorm
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ)
    (c : IdeleClassGroup K') :
    let jLower : L →ₐ[ℚ] SeparableClosure ℚ :=
      j.comp (IsScalarTower.toAlgHom ℚ L L')
    let H :=
      numberFieldEmbeddedBaseSubgroup K L jLower
    let H' :=
      numberFieldEmbeddedBaseSubgroup K' L' j
    let hH'H :=
      numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j
    letI _ : Finite
        (H.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H H' hH'H) :=
      numberFieldEmbeddedBaseChangeExtensionQuotientFinite
        K K' L L' j
    relativeNorm rationalIdeleClassRepresentation H H' hH'H
        (numberFieldEmbeddedIdeleClassEquivAmbientFixed
          K' L' j (Additive.ofMul c)) =
      numberFieldEmbeddedIdeleClassEquivAmbientFixed
        K L jLower
        (Additive.ofMul (OrdinaryIdeleClass.normToBase K K' c)) := by
  intro jLower H H'
  let hH'H :=
    numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j
  let hnormal :=
    numberFieldEmbeddedBaseChangeExtensionSubgroupNormal K K' L L' j
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ) hH'H
  let _ :
      (CyclicCohomology.extensionSubgroup H H' hH'H).Normal :=
    hnormal
  let _ :
      Finite
        (H.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H H' hH'H) :=
    numberFieldEmbeddedBaseChangeExtensionQuotientFinite
      K K' L L' j
  let _ :
      Finite
        ((baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            (baseField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
            H (le_baseField H)) :=
    numberFieldEmbeddedAbsoluteQuotientFinite K L jLower
  let _ : NumberField F :=
    numberFieldEmbeddedAbstractFixedFieldNumberField K L jLower
  let _ : NumberField E :=
    numberFieldEmbeddedBaseChangeRelativeFixedFieldNumberField
      K K' L L' j
  let _ : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ E
    exact
      numberFieldEmbeddedBaseChangeRelativeFixedFieldAbsoluteFiniteDimensional
        K K' L L' j
  let _ : NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) H') :=
    numberFieldEmbeddedAbstractFixedFieldNumberField K' L' j
  have hE :
      E.restrictScalars ℚ =
        abstractFixedField ℚ (SeparableClosure ℚ) H' :=
    IntermediateField.extendScalars_restrictScalars
      (abstractFixedField_le
        ℚ (SeparableClosure ℚ) hH'H)
  let eRel :
      E ≃ₐ[ℚ]
        abstractFixedField ℚ (SeparableClosure ℚ) H' :=
    IntermediateField.equivOfEq hE
  let eK :
      K ≃ₐ[ℚ] F :=
    numberFieldEmbeddedAbstractBaseFieldEquiv K L jLower
  let eK'Base :
      K' ≃ₐ[ℚ]
        abstractFixedField ℚ (SeparableClosure ℚ) H' :=
    numberFieldEmbeddedAbstractBaseFieldEquiv K' L' j
  let eK' : K' ≃ₐ[ℚ] E :=
    eK'Base.trans eRel.symm
  have hcompat (x : K) :
      eK' (algebraMap K K' x) =
        algebraMap F E (eK x) := by
    apply eRel.injective
    apply Subtype.ext
    change
      j (algebraMap K' L' (algebraMap K K' x)) =
        j (algebraMap L L' (algebraMap K L x))
    rw [← IsScalarTower.algebraMap_apply K K' L',
      ← IsScalarTower.algebraMap_apply K L L']
  have hupper :
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
          H H' hH'H
          (Additive.ofMul (ideleClassCongr eK' c)) =
        numberFieldEmbeddedIdeleClassEquivAmbientFixed
          K' L' j (Additive.ofMul c) := by
    apply Subtype.ext
    change
      ((rationalIdeleClassEquivFixed (E.restrictScalars ℚ))
          (Additive.ofMul (ideleClassCongr eK' c))).1 =
        ((rationalIdeleClassEquivFixed
            (abstractFixedField ℚ (SeparableClosure ℚ) H'))
          (Additive.ofMul (ideleClassCongr eK'Base c))).1
    exact rationalIdeleClassEquivFixed_transport_baseEquiv_val
      (T := K') (A := E.restrictScalars ℚ)
      (B := abstractFixedField ℚ (SeparableClosure ℚ) H') hE eK'Base c
  have hrelative :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_relativeNorm
      H H' hH'H hnormal
        (Additive.ofMul (ideleClassCongr eK' c))
  change
    relativeNorm rationalIdeleClassRepresentation H H' hH'H
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
          H H' hH'H
          (Additive.ofMul (ideleClassCongr eK' c))) =
      rationalAbstractFixedFieldIdeleClassEquivFixed H
        (Additive.ofMul
          (OrdinaryIdeleClass.normToBase F E
            (ideleClassCongr eK' c)))
    at hrelative
  calc
    relativeNorm rationalIdeleClassRepresentation H H' hH'H
        (numberFieldEmbeddedIdeleClassEquivAmbientFixed
          K' L' j (Additive.ofMul c)) =
      relativeNorm rationalIdeleClassRepresentation H H' hH'H
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
          H H' hH'H (Additive.ofMul (ideleClassCongr eK' c))) :=
      congrArg (relativeNorm rationalIdeleClassRepresentation H H' hH'H)
        hupper.symm
    _ = rationalAbstractFixedFieldIdeleClassEquivFixed H
        (Additive.ofMul
          (OrdinaryIdeleClass.normToBase F E (ideleClassCongr eK' c))) := hrelative
    _ = numberFieldEmbeddedIdeleClassEquivAmbientFixed
        K L jLower (Additive.ofMul (OrdinaryIdeleClass.normToBase K K' c)) := by
      change
        rationalAbstractFixedFieldIdeleClassEquivFixed H
            (Additive.ofMul
              (OrdinaryIdeleClass.normToBase F E (ideleClassCongr eK' c))) =
          rationalAbstractFixedFieldIdeleClassEquivFixed H
            (Additive.ofMul
              (ideleClassCongr eK (OrdinaryIdeleClass.normToBase K K' c)))
      apply congrArg (rationalAbstractFixedFieldIdeleClassEquivFixed H)
      apply congrArg Additive.ofMul
      exact
        (ideleClassCongr_ideleClassNorm
          (K := K) (K' := F) (L := K') (L' := E) eK eK' hcompat c).symm

theorem globalNormResidueMonoidHomOfEmbedding_norm_restriction
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    [FiniteDimensional K K'] [IsGalois K K']
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    let jLower : L →ₐ[ℚ] SeparableClosure ℚ :=
      j.comp (IsScalarTower.toAlgHom ℚ L L')
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (globalNormResidueMonoidHomOfEmbedding K' L' j) =
      (globalNormResidueMonoidHomOfEmbedding K L jLower).comp
        (OrdinaryIdeleClass.normToBase K K') := by
  dsimp only
  let jLower : L →ₐ[ℚ] SeparableClosure ℚ :=
    j.comp (IsScalarTower.toAlgHom ℚ L L')
  let H :=
    numberFieldEmbeddedBaseSubgroup K L jLower
  let H' :=
    numberFieldEmbeddedBaseSubgroup K' L' j
  let J :=
    numberFieldEmbeddedTopSubgroup K L jLower
  let J' :=
    numberFieldEmbeddedTopSubgroup K' L' j
  let hJH :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L jLower
  let hJ'H' :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup K' L' j
  let hH'H :=
    numberFieldEmbeddedBaseSubgroup_le_of_tower K K' L L' j
  let hJ'J :=
    numberFieldEmbeddedTopSubgroup_le_of_tower K K' L L' j
  let _ :
      (CyclicCohomology.extensionSubgroup H J hJH).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal K L jLower
  let _ :
      Finite
        (H.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H J hJH) :=
    numberFieldEmbeddedExtensionQuotient_finite K L jLower
  let _ :
      (CyclicCohomology.extensionSubgroup H' J' hJ'H').Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal K' L' j
  let _ :
      Finite
        (H'.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H' J' hJ'H') :=
    numberFieldEmbeddedExtensionQuotient_finite K' L' j
  let hHH'finite :=
    numberFieldEmbeddedBaseChangeExtensionQuotientFinite K K' L L' j
  let T :
      FiniteAbstractFieldExtension
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
    { field := numberFieldEmbeddedFiniteAbstractField K' L' j
      base := numberFieldEmbeddedFiniteAbstractField K L jLower
      below := hH'H
      finiteQuotient := hHH'finite }
  let hTBaseNormal :
      (CyclicCohomology.extensionSubgroup
        T.base.field J hJH).Normal := by
    change
      (CyclicCohomology.extensionSubgroup H J hJH).Normal
    exact numberFieldEmbeddedExtensionSubgroup_normal K L jLower
  let hTBaseFinite :
      Finite
        (T.base.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            T.base.field J hJH) := by
    change
      Finite
        (H.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H J hJH)
    exact numberFieldEmbeddedExtensionQuotient_finite K L jLower
  let hTFieldNormal :
      (CyclicCohomology.extensionSubgroup
        T.field.field J' hJ'H').Normal := by
    change
      (CyclicCohomology.extensionSubgroup H' J' hJ'H').Normal
    exact numberFieldEmbeddedExtensionSubgroup_normal K' L' j
  let hTFieldFinite :
      Finite
        (T.field.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            T.field.field J' hJ'H') := by
    change
      Finite
        (H'.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H' J' hJ'H')
    exact numberFieldEmbeddedExtensionQuotient_finite K' L' j
  let restrictActual :
      Gal(L' / K') →* Gal(L / K) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K)
  apply MonoidHom.ext
  intro c
  let a :=
    numberFieldEmbeddedIdeleClassEquivAmbientFixed
      K' L' j (Additive.ofMul c)
  have hnat :=
    DegreeData.normResidueNaturality_norm_restriction
      (D := rationalCyclotomicDegreeData)
      (A := rationalIdeleClassRepresentation)
      (v := rationalCyclotomicIdeleClassValuationData)
      (hcf := rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
      (T := T) (L := J) (L' := J')
      (hLnormal := hTBaseNormal)
      (hL'normal := hTFieldNormal)
      (hLKfinite := hTBaseFinite)
      (hL'K'finite := hTFieldFinite)
      hJH hJ'H' hJ'J
  have hnatc :=
    DFunLike.congr_fun hnat
      (finiteNormClass rationalIdeleClassRepresentation
        H' J' hJ'H' a)
  change _ =
    rationalCyclotomicDegreeData.normResidueSymbol
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      T.base
      { field := J
        below := hJH
        normal := hTBaseNormal
        finite := hTBaseFinite }
      (finiteReciprocityNaturalityNormMap
        rationalIdeleClassRepresentation
        T.base.field T.field.field J J'
        hJH hJ'H' T.below hJ'J
        (finiteNormClass rationalIdeleClassRepresentation
          T.field.field J' hJ'H' a)) at hnatc
  rw [finiteReciprocityNaturalityNormMap_finiteNormClass]
    at hnatc
  have hnorm :
      relativeNorm rationalIdeleClassRepresentation
          H H' hH'H a =
        numberFieldEmbeddedIdeleClassEquivAmbientFixed
          K L jLower
          (Additive.ofMul (OrdinaryIdeleClass.normToBase K K' c)) :=
    numberFieldEmbeddedIdeleClassEquivAmbientFixed_relativeNorm
      K K' L L' j c
  calc
    restrictActual
        (globalNormResidueMonoidHomOfEmbedding K' L' j c) =
      restrictActual
        (Additive.toMul
          (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
            K' L' j
            (rationalCyclotomicDegreeData.normResidueSymbol
              rationalIdeleClassRepresentation
              rationalCyclotomicIdeleClassValuationData
              rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
              (numberFieldEmbeddedFiniteAbstractField K' L' j)
              (numberFieldEmbeddedFiniteGaloisSubextension K' L' j)
              (finiteNormClass rationalIdeleClassRepresentation
                H' J' hJ'H' a)))) := by
      rw [globalNormResidueMonoidHomOfEmbedding_apply]
    _ =
      Additive.toMul
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
          K L jLower
          (MonoidHom.toAdditive
            (normResidueNaturalityAbelianizedRestriction
              H H' J J' hJH hJ'H' hH'H hJ'J)
            (rationalCyclotomicDegreeData.normResidueSymbol
              rationalIdeleClassRepresentation
              rationalCyclotomicIdeleClassValuationData
              rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
              (numberFieldEmbeddedFiniteAbstractField K' L' j)
              (numberFieldEmbeddedFiniteGaloisSubextension K' L' j)
              (finiteNormClass rationalIdeleClassRepresentation
                H' J' hJ'H' a)))) := by
      exact
        numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup_restriction
          K K' L L' j _
    _ =
      Additive.toMul
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
          K L jLower
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            (numberFieldEmbeddedFiniteAbstractField K L jLower)
            (numberFieldEmbeddedFiniteGaloisSubextension K L jLower)
            (finiteNormClass rationalIdeleClassRepresentation
              H J hJH
              (relativeNorm rationalIdeleClassRepresentation
                H H' hH'H a)))) := by
      exact congrArg
        (fun z =>
          Additive.toMul
            (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
              K L jLower z))
        hnatc
    _ =
      globalNormResidueMonoidHomOfEmbedding K L jLower
        (OrdinaryIdeleClass.normToBase K K' c) := by
      rw [hnorm,
        ← globalNormResidueMonoidHomOfEmbedding_apply]

end EmbeddedNumberFieldRestriction

variable
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]

theorem normResidueSymbol_restriction_sameBase
    (D : DegreeData G)
    (A : Rep ℤ G)
    (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField G)
    (M L : ClosedSubgroup G)
    (hLM : L.toSubgroup ≤ M.toSubgroup)
    (hMK : M.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal :
      (CyclicCohomology.extensionSubgroup
        K.field L (hLM.trans hMK)).Normal]
    [hMnormal :
      (CyclicCohomology.extensionSubgroup K.field M hMK).Normal]
    [hLfinite :
      Finite
        (K.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K.field L
            (hLM.trans hMK))] :
    letI _ : Finite
        (M.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup M L hLM) :=
      abstractReciprocity_lowerExtension_finite
        K.field M L hLM hMK
    letI hIntermediateFinite : Finite
        (K.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K.field M hMK) :=
      abstractReciprocity_intermediateQuotient_finite
        K.field M L hLM hMK
    let EM : FiniteGaloisSubextension K.field :=
      ⟨M, hMK, hMnormal, hIntermediateFinite⟩
    let EL : FiniteGaloisSubextension K.field :=
      ⟨L, hLM.trans hMK, hLnormal, hLfinite⟩
    let hEL_EM : EL.field.toSubgroup ≤ EM.field.toSubgroup :=
      hLM
    let QL : Type :=
      FiniteNormQuotient A K.field L (hLM.trans hMK)
    let QM : Type :=
      FiniteNormQuotient A K.field M hMK
    let AL : Type :=
      Additive
        (Group.Abelianization
          (K.field.toSubgroup ⧸
            CyclicCohomology.extensionSubgroup
              K.field L (hLM.trans hMK)))
    let AM : Type :=
      Additive
        (Group.Abelianization
          (K.field.toSubgroup ⧸
            CyclicCohomology.extensionSubgroup K.field M hMK))
    let restriction :
        AL →+ AM :=
      MonoidHom.toAdditive
        (normResidueNaturalityAbelianizedRestriction
          K.field K.field EM.field EL.field
          EM.below EL.below le_rfl hEL_EM)
    let projection :
        QL →+ QM :=
      abstractReciprocityNormProjection
        A K.field EM.field EL.field hEL_EM EM.below
    let normEL :
        QL →+ AL :=
      (DegreeData.normResidueSymbol
        (D := D) (A := A) (v := v) (hcf := hcf)
        (K := K) (L := EL)).toAddMonoidHom
    let normEM :
        QM →+ AM :=
      (DegreeData.normResidueSymbol
        (D := D) (A := A) (v := v) (hcf := hcf)
        (K := K) (L := EM)).toAddMonoidHom
    (restriction.comp normEL :
        QL →+ AM) =
      (normEM.comp projection :
        QL →+ AM) := by
  let _ : Finite
      (M.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup M L hLM) :=
    abstractReciprocity_lowerExtension_finite
      K.field M L hLM hMK
  let hIntermediateFinite : Finite
      (K.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K.field M hMK) :=
    abstractReciprocity_intermediateQuotient_finite
      K.field M L hLM hMK
  let EM : FiniteGaloisSubextension K.field :=
    ⟨M, hMK, hMnormal, hIntermediateFinite⟩
  let EL : FiniteGaloisSubextension K.field :=
    ⟨L, hLM.trans hMK, hLnormal, hLfinite⟩
  let hEL_EM : EL.field.toSubgroup ≤ EM.field.toSubgroup :=
    hLM
  let QL : Type :=
    FiniteNormQuotient A K.field L (hLM.trans hMK)
  let QM : Type :=
    FiniteNormQuotient A K.field M hMK
  let AL : Type :=
    Additive
      (Group.Abelianization
        (K.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            K.field L (hLM.trans hMK)))
  let AM : Type :=
    Additive
      (Group.Abelianization
        (K.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K.field M hMK))
  let restriction :
      AL →+ AM :=
    MonoidHom.toAdditive
      (normResidueNaturalityAbelianizedRestriction
        K.field K.field EM.field EL.field
        EM.below EL.below le_rfl hEL_EM)
  let projection :
      QL →+ QM :=
    abstractReciprocityNormProjection
      A K.field EM.field EL.field hEL_EM EM.below
  let T : FiniteAbstractFieldExtension G :=
    { base := K
      field := K
      below := le_rfl
      finiteQuotient :=
        (FiniteGaloisSubextension.refl K.field).finite }
  have hnat :=
    D.normResidueNaturality_norm_restriction
      (hLnormal := hMnormal) (hL'normal := hLnormal)
      (hLKfinite := hIntermediateFinite) (hL'K'finite := hLfinite)
      A v hcf T M L hMK (hLM.trans hMK) hLM
  rw [finiteReciprocityNaturalityNormMap_sameBase_eq_normProjection]
    at hnat
  dsimp only [T, restriction, projection, EM, EL, hEL_EM, QL, QM, AL, AM,
    FiniteGaloisSubextension.extensionQuotient] at hnat ⊢
  exact hnat

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinFiniteSupportApproximation
section
open scoped NumberField TensorProduct Classical BigOperators
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

public theorem artinFiniteSupportIdeleClassIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

noncomputable local instance instanceGlobalArtinFiniteSupportApproximation1ArtinFiniteSupportIdeleClassIsMulCommutative :
    CatalanProofSupport.instanceType (@artinFiniteSupportIdeleClassIsMulCommutative) := @artinFiniteSupportIdeleClassIsMulCommutative


variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

noncomputable def globalArtinFiniteSupport
    (a : IdeleGroup K) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (finitePlaceArtinFactors_hasFiniteMulSupport
    (K := K) (L := L) a).toFinset

@[simp]
theorem mem_globalArtinFiniteSupport_iff
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ globalArtinFiniteSupport (K := K) (L := L) a ↔
      chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v a) ≠ 1 := by
  unfold globalArtinFiniteSupport
  exact
    (finitePlaceArtinFactors_hasFiniteMulSupport
      (K := K) (L := L) a).mem_toFinset

noncomputable def artinFiniteSupportApproximation
    (a : IdeleGroup K) :
    IdeleGroup K :=
  (∏ v : InfinitePlace K,
    infinitePlaceIdele v
      (IdeleGroup.infiniteComponent v a)) *
  ∏ v : ↥(globalArtinFiniteSupport
      (K := K) (L := L) a),
    finitePlaceIdele v.1
      (IdeleGroup.finiteComponent v.1 a)

@[simp]
theorem artinFiniteSupportApproximation_infiniteComponent
    (a : IdeleGroup K)
    (w : InfinitePlace K) :
    IdeleGroup.infiniteComponent w
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) =
      IdeleGroup.infiniteComponent w a := by
  classical
  rw [artinFiniteSupportApproximation,
    prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily,
    map_mul, map_prod]
  change
    (∏ v : InfinitePlace K,
      IdeleGroup.infiniteComponent w
        (infinitePlaceIdele v
          (IdeleGroup.infiniteComponent v a))) * 1 =
      IdeleGroup.infiniteComponent w a
  rw [mul_one, Finset.prod_eq_single w]
  · exact
      infinitePlaceIdele_infiniteComponent_same w
        (IdeleGroup.infiniteComponent w a)
  · intro v _ hvw
    apply
      infinitePlaceIdele_infiniteComponent_of_ne v w
        (IdeleGroup.infiniteComponent v a)
    intro hwv
    exact hvw hwv.symm
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

theorem artinFiniteSupportApproximation_finiteComponent
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup.finiteComponent v
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) =
      if v ∈ globalArtinFiniteSupport
          (K := K) (L := L) a then
        IdeleGroup.finiteComponent v a
      else 1 := by
  classical
  rw [artinFiniteSupportApproximation,
    prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily]
  have hinfinite :
      IdeleGroup.finiteComponent v
          (∏ w : InfinitePlace K,
            infinitePlaceIdele w
              (IdeleGroup.infiniteComponent w a)) =
        1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro w _
    exact
      infinitePlaceIdele_finiteComponent w v
        (IdeleGroup.infiniteComponent w a)
  rw [map_mul, hinfinite, one_mul]
  change
    IdeleGroup.finiteIdeleOfFinset
        (globalArtinFiniteSupport
          (K := K) (L := L) a)
        (fun w =>
          IdeleGroup.finiteComponent w.1 a) v =
      if v ∈ globalArtinFiniteSupport
          (K := K) (L := L) a then
        IdeleGroup.finiteComponent v a
      else 1
  by_cases hv :
      v ∈ globalArtinFiniteSupport
        (K := K) (L := L) a
  · rw [ite_eq_left hv]
    exact
      IdeleGroup.finiteIdeleOfFinset_apply_mem
        (globalArtinFiniteSupport
          (K := K) (L := L) a)
        (fun w =>
          IdeleGroup.finiteComponent w.1 a)
        ⟨v, hv⟩
  · rw [ite_eq_right hv]
    exact
      IdeleGroup.finiteIdeleOfFinset_apply_notMem
        (globalArtinFiniteSupport
          (K := K) (L := L) a)
        (fun w =>
          IdeleGroup.finiteComponent w.1 a)
        v hv

@[simp]
theorem artinFiniteSupportApproximation_finiteComponent_of_mem
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∈ globalArtinFiniteSupport
        (K := K) (L := L) a) :
    IdeleGroup.finiteComponent v
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) =
      IdeleGroup.finiteComponent v a := by
  rw [artinFiniteSupportApproximation_finiteComponent,
    ite_eq_left hv]

@[simp]
theorem artinFiniteSupportApproximation_finiteComponent_of_notMem
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉ globalArtinFiniteSupport
        (K := K) (L := L) a) :
    IdeleGroup.finiteComponent v
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) =
      1 := by
  rw [artinFiniteSupportApproximation_finiteComponent,
    ite_eq_right hv]

theorem
    artinFiniteSupportApproximation_remainder_mem_relativeIdeleNorm_range
    (a : IdeleGroup K) :
    a * (artinFiniteSupportApproximation
        (K := K) (L := L) a)⁻¹ ∈
      (RelativeIdeleGroup.norm K L).range := by
  rw [
    GlobalClassFieldTheory.ClassFieldAxiom.relativeIdeleNorm_range_eq_allPlaceLocalNormCondition]
  constructor
  · rw [GlobalClassFieldTheory.ClassFieldAxiom.allFinitePlaceLocalNormCondition]
    apply Subgroup.mem_iInf.mpr
    intro v
    change
      IdeleGroup.finiteComponent v
          (a * (artinFiniteSupportApproximation
            (K := K) (L := L) a)⁻¹) ∈
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v
    by_cases hv :
        v ∈ globalArtinFiniteSupport
          (K := K) (L := L) a
    · rw [map_mul, map_inv,
        artinFiniteSupportApproximation_finiteComponent_of_mem
          (K := K) (L := L) a v hv,
        mul_inv_cancel]
      exact Subgroup.one_mem _
    · have hArtin :
          chosenFinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (IdeleGroup.finiteComponent v a) =
            1 := by
        by_contra hne
        exact hv
          ((mem_globalArtinFiniteSupport_iff
            (K := K) (L := L) a v).2 hne)
      have hLocalNorm :
          IdeleGroup.finiteComponent v a ∈
            chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := L) v := by
        rw [← chosenFinitePlaceArtinMonoidHom_ker
          (K := K) (L := L) v]
        exact MonoidHom.mem_ker.mpr hArtin
      simpa only [map_mul, map_inv,
        artinFiniteSupportApproximation_finiteComponent_of_notMem
          (K := K) (L := L) a v hv,
        inv_one, mul_one] using hLocalNorm
  · rw [GlobalClassFieldTheory.ClassFieldAxiom.allInfinitePlaceLocalNormCondition]
    apply Subgroup.mem_iInf.mpr
    intro v
    change
      IdeleGroup.infiniteComponent v
          (a * (artinFiniteSupportApproximation
            (K := K) (L := L) a)⁻¹) ∈
        (Units.map
          (Algebra.norm v.Completion :
            (v.Completion ⊗[K] L) →* v.Completion)).range
    rw [map_mul, map_inv,
      artinFiniteSupportApproximation_infiniteComponent,
      mul_inv_cancel]
    exact Subgroup.one_mem _

omit [IsAbelianGalois K L] in

@[simp]
theorem globalNormClassFromIdele_relativeIdeleNorm_eq_one
    (z : RelativeIdeleGroup K L) :
    globalNormClassFromIdele K L
        (RelativeIdeleGroup.norm K L z) =
      1 := by
  change
    QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K L).range
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (RelativeIdeleGroup.norm K L z)) =
      1
  apply (QuotientGroup.eq_one_iff _).2
  refine
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z), ?_⟩
  rw [ideleClassNorm_mk,
    IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv]

theorem globalArtinMonoidHom_eq_artinFiniteSupportApproximation
    (a : IdeleGroup K) :
    globalArtinMonoidHom (K := K) (L := L) a =
      globalArtinMonoidHom (K := K) (L := L)
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) := by
  obtain ⟨z, hz⟩ :=
    artinFiniteSupportApproximation_remainder_mem_relativeIdeleNorm_range
      (K := K) (L := L) a
  have hquotient :
      globalArtinMonoidHom (K := K) (L := L)
          (a * (artinFiniteSupportApproximation
            (K := K) (L := L) a)⁻¹) =
        1 := by
    rw [← hz]
    exact
      globalArtinMonoidHom_relativeIdeleNorm_eq_one
        (K := K) (L := L) z
  have hmul :
      globalArtinMonoidHom (K := K) (L := L) a *
          (globalArtinMonoidHom (K := K) (L := L)
            (artinFiniteSupportApproximation
              (K := K) (L := L) a))⁻¹ =
        1 := by
    simpa only [map_mul, map_inv] using hquotient
  exact mul_inv_eq_one.mp hmul

theorem globalNormClassFromIdele_eq_artinFiniteSupportApproximation
    (a : IdeleGroup K) :
    globalNormClassFromIdele K L a =
      globalNormClassFromIdele K L
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) := by
  obtain ⟨z, hz⟩ :=
    artinFiniteSupportApproximation_remainder_mem_relativeIdeleNorm_range
      (K := K) (L := L) a
  have hquotient :
      globalNormClassFromIdele K L
          (a * (artinFiniteSupportApproximation
            (K := K) (L := L) a)⁻¹) =
        1 := by
    rw [← hz]
    exact
      globalNormClassFromIdele_relativeIdeleNorm_eq_one
        (K := K) (L := L) z
  have hmul :
      globalNormClassFromIdele K L a *
          (globalNormClassFromIdele K L
            (artinFiniteSupportApproximation
              (K := K) (L := L) a))⁻¹ =
        1 := by
    simpa only [map_mul, map_inv] using hquotient
  exact mul_inv_eq_one.mp hmul

end Reciprocity
end GlobalClassFieldTheory
end
end


-- Catalan.Density.DegreeBound
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma finrank_dvd_classNumber_of_everywhereUnramified
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (hunram : IsEverywhereUnramified K L) :
    Module.finrank K L ∣ NumberField.classNumber K := by
  let instInfiniteUnramified : IsUnramifiedAtInfinitePlaces K L := hunram.infinitePlaces
  have hram : ramifiedBaseFinitePlaces (K := K) (L := L) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨Q, _, hQ⟩ := (mem_ramifiedBaseFinitePlaces_iff (K := K) (L := L) P).mp hP
    exact hQ (hunram.finitePlaces Q)
  simpa only [← Subgroup.index_eq_card,
    GlobalClassFieldTheory.Reciprocity.ideleClassNorm_index_eq_finrank_abelian K L] using
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormQuotient_card_dvd_classNumber_of_everywhereUnramified
        (K := K) (L := L) hram

lemma unramifiedAbelianQ_finrank_dvd_classNumber (p q : ℕ) (hq : Odd q)
    (J : IntermediateField (F p) Omega) (hJ : UnramifiedAbelianQ p q J) :
    Module.finrank (F p) J ∣ NumberField.classNumber (F p) := by
  let instFiniteJ : FiniteDimensional (F p) J := hJ.1
  let instNumberFieldJ : NumberField J := NumberField.of_module_finite (F p) J
  let instGaloisJ : IsGalois (F p) J := hJ.2.1
  let instAbelianJ : IsAbelianGalois (F p) J := { is_comm.comm := hJ.2.2.1 }
  exact finrank_dvd_classNumber_of_everywhereUnramified (F p) J
    ⟨unramifiedAbelianQ_finitePlaces p q J hJ,
      unramifiedAbelianQ_infinitePlaces p q hq J hJ⟩

end Catalan.A3
end
end


-- Catalan.Density.FiniteH
section
noncomputable section
namespace Catalan.A3

lemma unramifiedAbelianQ_bot (p q : ℕ) :
    UnramifiedAbelianQ p q (⊥ : IntermediateField (F p) Omega) := by
  have hgal : Subsingleton ((⊥ : IntermediateField (F p) Omega) ≃ₐ[F p]
      (⊥ : IntermediateField (F p) Omega)) := by
    refine ⟨fun σ τ => AlgEquiv.ext fun x => ?_⟩
    obtain ⟨a, rfl⟩ := (IntermediateField.botEquiv (F p) Omega).symm.surjective x
    exact (σ.commutes a).trans (τ.commutes a).symm
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro σ τ
    exact Subsingleton.elim _ _
  · intro σ
    exact Subsingleton.elim _ _
  · intro P hP hPbot σ hpres hinertia
    exact Subsingleton.elim _ _

lemma unramifiedAbelianQ_Hsub (p q : ℕ) (hq : Odd q) :
    UnramifiedAbelianQ p q (Hsub p q) := by
  exact Catalan.FieldTower.sSup_mem_of_bounded_finrank (F p) Omega
    {J | UnramifiedAbelianQ p q J} (NumberField.classNumber (F p))
    ⟨⊥, unramifiedAbelianQ_bot p q⟩
    (fun _ hJ => hJ.1)
    (fun J hJ => Nat.le_of_dvd (NumberField.classNumber_pos (F p))
      (unramifiedAbelianQ_finrank_dvd_classNumber p q hq J hJ))
    (fun A hA B hB => unramifiedAbelianQ_sup p q A B hA hB)

lemma finiteDimensional_Hsub (p q : ℕ) (hq : Odd q) :
    FiniteDimensional (F p) (Hsub p q) :=
  (unramifiedAbelianQ_Hsub p q hq).1

lemma numberField_Hsub (p q : ℕ) (hq : Odd q) : NumberField (Hsub p q) := by
  have instFiniteH : FiniteDimensional (F p) (Hsub p q) := finiteDimensional_Hsub p q hq
  exact NumberField.of_module_finite (F p) (Hsub p q)

lemma Hsub_finrank_dvd_classNumber (p q : ℕ) (hq : Odd q) :
    Module.finrank (F p) (Hsub p q) ∣ NumberField.classNumber (F p) :=
  unramifiedAbelianQ_finrank_dvd_classNumber p q hq (Hsub p q)
    (unramifiedAbelianQ_Hsub p q hq)

end Catalan.A3
end
end


-- Catalan.Density.HDisjoint
section
noncomputable section
namespace Catalan.A3

lemma Hsub_finrank_prime_pow (p q : ℕ) [Fact q.Prime] (hq : Odd q) :
    ∃ n : ℕ, Module.finrank (F p) (Hsub p q) = q ^ n := by
  let instFiniteH : FiniteDimensional (F p) (Hsub p q) := finiteDimensional_Hsub p q hq
  let instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  let instFiniteGal : Finite (Hsub p q ≃ₐ[F p] Hsub p q) :=
    @Fintype.finite _ (AlgEquiv.fintype (F p) (Hsub p q))
  have hP : IsPGroup q (Hsub p q ≃ₐ[F p] Hsub p q) := by
    rw [isPGroup_iff_pow_pow_eq_one]
    intro σ
    refine ⟨1, ?_⟩
    simpa using Hsub_gal_pow_eq_one p q σ
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  refine ⟨n, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank]
  exact hn

lemma Hsub_Bsub_linearDisjoint (p q : ℕ) [Fact q.Prime] (hq : Odd q) :
    (Hsub p q).LinearDisjoint (Bsub p q) := by
  obtain ⟨n, hn⟩ := Hsub_finrank_prime_pow p q hq
  apply IntermediateField.LinearDisjoint.of_finrank_coprime
  rw [hn]
  exact (coprime_q_finrank_B p q Fact.out).pow_left n

lemma Hsub_inf_Bsub (p q : ℕ) [Fact q.Prime] (hq : Odd q) :
    Hsub p q ⊓ Bsub p q = ⊥ := by
  exact (Hsub_Bsub_linearDisjoint p q hq).inf_eq_bot

end Catalan.A3
end
end


-- Catalan.Density.FiniteT
section
noncomputable section
namespace Catalan.A3

lemma finiteDimensional_T_over_F (p q : ℕ) (hq : Odd q) :
    FiniteDimensional (F p) (T p q) := by
  have instFiniteH : FiniteDimensional (F p) (Hsub p q) := finiteDimensional_Hsub p q hq
  have instFiniteM : FiniteDimensional (F p) (Msub p q) := finiteDimensional_Msub p q hq.pos
  exact IntermediateField.finiteDimensional_sup (Hsub p q) (Msub p q)

lemma finiteDimensional_T_over_B (p q : ℕ) (hq : Odd q) :
    FiniteDimensional (Bsub p q) (T p q) := by
  have instFiniteT : FiniteDimensional (F p) (T p q) := finiteDimensional_T_over_F p q hq
  exact FiniteDimensional.right (F p) (Bsub p q) (T p q)

lemma numberField_T (p q : ℕ) (hq : Odd q) : NumberField (T p q) := by
  have instFiniteT : FiniteDimensional (F p) (T p q) := finiteDimensional_T_over_F p q hq
  exact NumberField.of_module_finite (F p) (T p q)

end Catalan.A3
end
end


-- Catalan.Density.QPrimeCongruence
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3

lemma q_dvd_ell_sub_one_of_B_frobenius
    (p q : ℕ) [Fact q.Prime] (hq : Odd q)
    (ell : ℕ) (hell : ell.Prime) (hqell : q ≠ ell)
    (P : Ideal (𝓞 (T p q))) (sigmaB : T p q ≃ₐ[Bsub p q] T p q)
    (hfrob : IsArithmeticFrob ell P (sigmaB.restrictScalars ℚ)) : q ∣ ell - 1 := by
  have instNumberFieldT : NumberField (T p q) := numberField_T p q hq
  have instMaxP : P.IsMaximal := hfrob.1
  have hqprime : q.Prime := Fact.out
  let PB : HeightOneSpectrum (𝓞 (Bsub p q)) :=
    ⟨P.under (𝓞 (Bsub p q)), inferInstance, Ideal.under_ne_bot (𝓞 (Bsub p q)) hfrob.2.1⟩
  have hcard : Nat.card (𝓞 (Bsub p q) ⧸ PB.asIdeal) = ell :=
    card_quotient_under_of_arithmeticFrob_fixes (Bsub p q) (T p q) ell hell P
      (sigmaB.restrictScalars ℚ) hfrob (fun x => sigmaB.commutes x)
  obtain ⟨zetaO, hzetaOcoe, _⟩ := Kummer.exists_integralUnit_of_field_root
    (Bsub p q) q hqprime.pos 1 (kummerZeta p q)
    (by simpa using (kummerZeta_spec p q hqprime.pos).pow_eq_one)
  have hzetaF : IsPrimitiveRoot
      (algebraMap (𝓞 (Bsub p q)) (Bsub p q) (zetaO : 𝓞 (Bsub p q))) q := by
    change IsPrimitiveRoot (((zetaO : 𝓞 (Bsub p q)) : Bsub p q)) q
    rw [hzetaOcoe]
    exact kummerZeta_spec p q hqprime.pos
  have hzeta : IsPrimitiveRoot (zetaO : 𝓞 (Bsub p q)) q :=
    hzetaF.of_map_of_injective RingOfIntegers.coe_injective
  exact Kummer.prime_dvd_residue_card_sub_one (Bsub p q) q ell hqprime hell hqell
    PB hcard zetaO hzeta

end Catalan.A3
end
end

