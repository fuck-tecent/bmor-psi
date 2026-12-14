import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book090LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book091LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book093GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicZHatBaseChange
section
noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open scoped Topology
open AlgebraicNumberTheory
open ClassFormation
open KummerTheory

noncomputable instance rationalSeparableClosure_isGalois :
    IsGalois ℚ (SeparableClosure ℚ) := by
  exact @IsSepClosure.isGalois
    ℚ _ (SeparableClosure ℚ) _
    ((separableClosure ℚ (AlgebraicClosure ℚ)).algebra)
    (separableClosure.isSepClosure ℚ (AlgebraicClosure ℚ))

noncomputable instance rationalSeparableClosure_isNormal :
    Normal ℚ (SeparableClosure ℚ) :=
  rationalSeparableClosure_isGalois.to_normal

def rationalCyclotomicZHatField :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  IntermediateField.lift rationalCyclotomicTorsionFixedField

noncomputable instance rationalCyclotomicZHatField_isAbelianGalois :
    IsAbelianGalois ℚ rationalCyclotomicZHatField := by
  exact @IsAbelianGalois.of_algHom
    ℚ rationalCyclotomicZHatField rationalCyclotomicTorsionFixedField
    _ _ _ _ _
    (IntermediateField.liftAlgEquiv
      rationalCyclotomicTorsionFixedField).symm.toAlgHom
    KummerTheory.rationalCyclotomicTorsionFixedField_isAbelianGalois

theorem rationalCyclotomicZHatField_normal :
    @Normal ℚ rationalCyclotomicZHatField _ _
      rationalCyclotomicZHatField.algebra' := by
  exact @IsGalois.to_normal
    ℚ _ rationalCyclotomicZHatField _
      rationalCyclotomicZHatField.algebra'
    (@IsAbelianGalois.of_algHom
      ℚ rationalCyclotomicZHatField rationalCyclotomicTorsionFixedField
      _ _ rationalCyclotomicZHatField.algebra' _ _
      (IntermediateField.liftAlgEquiv
        rationalCyclotomicTorsionFixedField).symm.toAlgHom
      KummerTheory.rationalCyclotomicTorsionFixedField_isAbelianGalois).toIsGalois

noncomputable instance rationalCyclotomicZHatField_isNormal :
    Normal ℚ rationalCyclotomicZHatField :=
  rationalCyclotomicZHatField_isAbelianGalois.toIsGalois.to_normal

noncomputable def rationalCyclotomicZHatFieldGalEquivZHat :
    (rationalCyclotomicZHatField ≃ₐ[ℚ]
      rationalCyclotomicZHatField) ≃ₜ*
        Multiplicative ZHat := by
  let _ : T2Space
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
    krullTopology_t2
  let e :=
    IntermediateField.liftAlgEquiv
      rationalCyclotomicTorsionFixedField
  let c :
      (rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
          rationalCyclotomicTorsionFixedField) ≃ₜ*
        (rationalCyclotomicZHatField ≃ₐ[ℚ]
          rationalCyclotomicZHatField) :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivOfCompactToT2
        (AlgEquiv.autCongr e)
        (continuous_algEquiv_autCongr e)
  exact c.symm.trans
    rationalCyclotomicTorsionFixedFieldGalEquivZHat

noncomputable def rationalCyclotomicFullRestrictionToZHat :
    (KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
        KummerTheory.rationalCyclotomicField) →*
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
  (AlgEquiv.autCongr
      (IntermediateField.liftAlgEquiv
        KummerTheory.rationalCyclotomicTorsionFixedField)).toMonoidHom.comp
    (@AlgEquiv.restrictNormalHom
      ℚ _ KummerTheory.rationalCyclotomicField _ _
      KummerTheory.rationalCyclotomicTorsionFixedField _ _ _ _
      KummerTheory.rationalCyclotomicTorsionFixedField_normal)

@[simp]
theorem rationalCyclotomicZHatFieldGalEquivZHat_fullRestriction
    (σ :
      KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
        KummerTheory.rationalCyclotomicField) :
    rationalCyclotomicZHatFieldGalEquivZHat
        (rationalCyclotomicFullRestrictionToZHat σ) =
      (KummerTheory.zHatUnitsDecomposition
        (KummerTheory.rationalCyclotomicCharacterContinuousMulEquiv
          σ)).1 := by
  let _ : T2Space
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
    krullTopology_t2
  let e :=
    IntermediateField.liftAlgEquiv
      KummerTheory.rationalCyclotomicTorsionFixedField
  let c :
      (KummerTheory.rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
          KummerTheory.rationalCyclotomicTorsionFixedField) ≃ₜ*
        (rationalCyclotomicZHatField ≃ₐ[ℚ]
          rationalCyclotomicZHatField) :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivOfCompactToT2
      (AlgEquiv.autCongr e)
      (continuous_algEquiv_autCongr e)
  change
    rationalCyclotomicTorsionFixedFieldGalEquivZHat
        (c.symm
          (c
            (@AlgEquiv.restrictNormalHom
              ℚ _ KummerTheory.rationalCyclotomicField _ _
              KummerTheory.rationalCyclotomicTorsionFixedField _ _ _ _
              KummerTheory.rationalCyclotomicTorsionFixedField_normal σ))) =
      (KummerTheory.zHatUnitsDecomposition
        (KummerTheory.rationalCyclotomicCharacterContinuousMulEquiv
          σ)).1
  rw [c.symm_apply_apply,
    rationalCyclotomicTorsionFixedFieldGalEquivZHat_restrictNormal]

noncomputable def
    rationalAbsoluteGaloisRestrictionToCyclotomicZHat :
    (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) →ₜ*
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) where
  toMonoidHom :=
    @AlgEquiv.restrictNormalHom
      ℚ _ (SeparableClosure ℚ) _ _
      rationalCyclotomicZHatField _
      rationalCyclotomicZHatField.algebra' _ _
      rationalCyclotomicZHatField_normal
  continuous_toFun := by
    let : @Normal ℚ rationalCyclotomicZHatField _ _
        rationalCyclotomicZHatField.algebra' :=
      rationalCyclotomicZHatField_normal
    exact
      InfiniteGalois.restrictNormalHom_continuous
        rationalCyclotomicZHatField

noncomputable def rationalCyclotomicDegreeData :
    DegreeData
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) where
  degree :=
    (ContinuousMonoidHom.toContinuousMonoidHom
      rationalCyclotomicZHatFieldGalEquivZHat).comp
        rationalAbsoluteGaloisRestrictionToCyclotomicZHat
  degree_surjective :=
    by
      let : @Normal ℚ rationalCyclotomicZHatField _ _
          rationalCyclotomicZHatField.algebra' :=
        rationalCyclotomicZHatField_normal
      exact
        rationalCyclotomicZHatFieldGalEquivZHat.surjective.comp
          (AlgEquiv.restrictNormalHom_surjective
            (F := ℚ)
            (K₁ := rationalCyclotomicZHatField)
            (E := SeparableClosure ℚ))

theorem rationalCyclotomicDegreeData_inertia :
    rationalCyclotomicDegreeData.inertia =
      RamificationTheory.closedFixingSubgroup ℚ (SeparableClosure ℚ)
        rationalCyclotomicZHatField := by
  let : @Normal ℚ rationalCyclotomicZHatField _ _
      rationalCyclotomicZHatField.algebra' :=
    rationalCyclotomicZHatField_normal
  let r := rationalAbsoluteGaloisRestrictionToCyclotomicZHat
  have hrker : r.toMonoidHom.ker =
      rationalCyclotomicZHatField.fixingSubgroup := by
    change
      (@AlgEquiv.restrictNormalHom
        ℚ _ (SeparableClosure ℚ) _ _
        rationalCyclotomicZHatField _
        rationalCyclotomicZHatField.algebra' _ _
        rationalCyclotomicZHatField_normal).ker =
          rationalCyclotomicZHatField.fixingSubgroup
    exact
      @IntermediateField.restrictNormalHom_ker
        ℚ (SeparableClosure ℚ) _ _ _
        rationalCyclotomicZHatField
        rationalCyclotomicZHatField_normal
  ext σ
  change
    σ ∈ rationalCyclotomicDegreeData.inertia ↔
      σ ∈ RamificationTheory.closedFixingSubgroup ℚ (SeparableClosure ℚ)
        rationalCyclotomicZHatField
  rw [rationalCyclotomicDegreeData.mem_inertia_iff]
  change
    rationalCyclotomicZHatFieldGalEquivZHat
        (r σ) =
        1 ↔
      σ ∈ rationalCyclotomicZHatField.fixingSubgroup
  constructor
  · intro hσ
    have hrestrict :
        r σ =
          1 := by
      apply rationalCyclotomicZHatFieldGalEquivZHat.injective
      simpa using hσ
    have hker :
        σ ∈ r.toMonoidHom.ker :=
      hrestrict
    exact hrker ▸ hker
  · intro hσ
    have hker :
        σ ∈ r.toMonoidHom.ker := by
      rw [hrker]
      exact hσ
    change
      rationalCyclotomicZHatFieldGalEquivZHat
          (r σ) =
        1
    have hzero : r σ = 1 :=
      MonoidHom.mem_ker.mp hker
    rw [hzero, map_one]

theorem rationalCyclotomicDegreeData_fixedField_inertia :
    LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ)
        rationalCyclotomicDegreeData.inertia =
      rationalCyclotomicZHatField := by
  rw [rationalCyclotomicDegreeData_inertia]
  exact
    InfiniteGalois.fixedField_fixingSubgroup
      rationalCyclotomicZHatField

theorem
    rationalCyclotomicDegreeData_fixedField_fieldInertia
    (H : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicDegreeData.fieldInertia H) =
      LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H ⊔
        rationalCyclotomicZHatField := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H
  have hsubgroup :
      (rationalCyclotomicDegreeData.fieldInertia H).toSubgroup =
        (F ⊔ rationalCyclotomicZHatField).fixingSubgroup := by
    calc
      (rationalCyclotomicDegreeData.fieldInertia H).toSubgroup =
          H.toSubgroup ⊓
            rationalCyclotomicDegreeData.inertia.toSubgroup :=
        rfl
      _ =
          H.toSubgroup ⊓
            rationalCyclotomicZHatField.fixingSubgroup := by
        rw [rationalCyclotomicDegreeData_inertia] <;> rfl
      _ =
          F.fixingSubgroup ⊓
            rationalCyclotomicZHatField.fixingSubgroup := by
        rw [InfiniteGalois.fixingSubgroup_fixedField H]
      _ =
          (F ⊔ rationalCyclotomicZHatField).fixingSubgroup :=
        IntermediateField.fixingSubgroup_sup.symm
  change
    IntermediateField.fixedField
        (rationalCyclotomicDegreeData.fieldInertia H).toSubgroup =
      F ⊔ rationalCyclotomicZHatField
  rw [hsubgroup]
  exact
    InfiniteGalois.fixedField_fixingSubgroup
      (F ⊔ rationalCyclotomicZHatField)

theorem
    rationalAbsoluteGaloisRestriction_image_eq_intersection_fixingSubgroup
    (H : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    H.toSubgroup.map
        rationalAbsoluteGaloisRestrictionToCyclotomicZHat.toMonoidHom =
      (((LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H) ⊓
        rationalCyclotomicZHatField).restrict
        (show
          LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H ⊓
              rationalCyclotomicZHatField ≤
            rationalCyclotomicZHatField from
          inf_le_right)).fixingSubgroup := by
  let _ : T2Space
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
    krullTopology_t2
  let r := rationalAbsoluteGaloisRestrictionToCyclotomicZHat
  let R : ClosedSubgroup
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
    { toSubgroup := H.toSubgroup.map r
      isClosed' := by
        change IsClosed (r '' H.carrier)
        exact
          (H.isClosed'.isCompact.image
            r.continuous).isClosed }
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H
  let J : IntermediateField ℚ (SeparableClosure ℚ) :=
    F ⊓ rationalCyclotomicZHatField
  let hJT : J ≤ rationalCyclotomicZHatField :=
    inf_le_right
  let E : IntermediateField ℚ rationalCyclotomicZHatField :=
    J.restrict hJT
  have hE :
      E = IntermediateField.fixedField R.toSubgroup := by
    apply
      (IntermediateField.lift_injective
        rationalCyclotomicZHatField)
    calc
      IntermediateField.lift E = J :=
        IntermediateField.lift_restrict hJT
      _ =
          IntermediateField.lift
            (IntermediateField.fixedField R.toSubgroup) := by
        dsimp only [F, J, R, r]
        change
          IntermediateField.fixedField H.toSubgroup ⊓
              rationalCyclotomicZHatField =
            IntermediateField.lift
              (IntermediateField.fixedField
                (Subgroup.map
                  (@AlgEquiv.restrictNormalHom
                    ℚ _ (SeparableClosure ℚ) _ _
                    rationalCyclotomicZHatField _
                    rationalCyclotomicZHatField.algebra' _ _
                    rationalCyclotomicZHatField_normal)
                  H.toSubgroup))
        exact
          @InfiniteGalois.restrict_fixedField
            ℚ (SeparableClosure ℚ) _ _ _ H.toSubgroup
            rationalCyclotomicZHatField
            rationalCyclotomicZHatField_normal
  have hfix :
      E.fixingSubgroup = R.toSubgroup := by
    rw [hE]
    exact InfiniteGalois.fixingSubgroup_fixedField R
  exact hfix.symm

theorem
    rationalCyclotomicDegreeData_fieldImage_eq_intersection_fixingSubgroup :
    ∀ H : ClosedSubgroup
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ),
      rationalCyclotomicDegreeData.fieldImage H =
        (((LocalClassFieldTheory.abstractFixedField
              ℚ (SeparableClosure ℚ) H) ⊓
            rationalCyclotomicZHatField).restrict
          (show
            LocalClassFieldTheory.abstractFixedField
                  ℚ (SeparableClosure ℚ) H ⊓
                rationalCyclotomicZHatField ≤
              rationalCyclotomicZHatField from
            inf_le_right)).fixingSubgroup.map
              rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom := by
  intro H
  rw [rationalCyclotomicDegreeData.fieldImage_eq_map]
  change
    H.toSubgroup.map
        (rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom.comp
          rationalAbsoluteGaloisRestrictionToCyclotomicZHat.toMonoidHom) =
      (((LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H) ⊓
          rationalCyclotomicZHatField).restrict
        (show
          LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H ⊓
              rationalCyclotomicZHatField ≤
            rationalCyclotomicZHatField from
          inf_le_right)).fixingSubgroup.map
        rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom
  rw [← Subgroup.map_map,
    rationalAbsoluteGaloisRestriction_image_eq_intersection_fixingSubgroup]

theorem
    rationalCyclotomicDegreeData_residueDegree_eq_intersection_finrank
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    (H.residueDegree rationalCyclotomicDegreeData : ℕ) =
      Module.finrank ℚ
        ((LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field ⊓
          rationalCyclotomicZHatField :
            IntermediateField ℚ (SeparableClosure ℚ))) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let J : IntermediateField ℚ (SeparableClosure ℚ) :=
    F ⊓ rationalCyclotomicZHatField
  let hJT : J ≤ rationalCyclotomicZHatField :=
    inf_le_right
  let E : IntermediateField ℚ rationalCyclotomicZHatField :=
    J.restrict hJT
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : FiniteDimensional ℚ J :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion
        (show J ≤ F from inf_le_left)).toLinearMap
      (IntermediateField.inclusion
        (show J ≤ F from inf_le_left)).injective
  let : FiniteDimensional ℚ E :=
    ((IntermediateField.restrictAlgEquiv hJT).toLinearEquiv).finiteDimensional
  let HR :=
    H.toFiniteResidueAbstractField
      rationalCyclotomicDegreeData
  let : Finite
      (rationalCyclotomicDegreeData.residueQuotient
        H.field) :=
    HR.finiteResidueQuotient
  have hindex :
      (rationalCyclotomicDegreeData.fieldImage
        H.field).index =
          Module.finrank ℚ J := by
    rw [
      rationalCyclotomicDegreeData_fieldImage_eq_intersection_fixingSubgroup
        H.field]
    change
      (E.fixingSubgroup.map
        rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom).index =
          Module.finrank ℚ J
    calc
      (E.fixingSubgroup.map
          rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom).index =
          E.fixingSubgroup.index :=
        Subgroup.index_map_equiv E.fixingSubgroup
          rationalCyclotomicZHatFieldGalEquivZHat.toMulEquiv
      _ = Module.finrank ℚ E :=
        (IntermediateField.finrank_eq_fixingSubgroup_index rationalCyclotomicZHatField E).symm
      _ = Module.finrank ℚ J := by
        change Module.finrank ℚ (J.restrict hJT) = Module.finrank ℚ J
        exact
          ((IntermediateField.restrictAlgEquiv hJT).toLinearEquiv).finrank_eq.symm
  let :
      (rationalCyclotomicDegreeData.fieldImage
        HR.field).IsFiniteRelIndex
          (⊤ : Subgroup ZHatMul) :=
    ⟨by
      change
        (rationalCyclotomicDegreeData.fieldImage H.field).relIndex
            (⊤ : Subgroup ZHatMul) ≠ 0
      rw [Subgroup.relIndex_top_right, hindex]
      exact Module.finrank_pos.ne'⟩
  apply Nat.cast_injective (R := Cardinal)
  change
    ((H.residueDegree
      rationalCyclotomicDegreeData : ℕ) : Cardinal) =
        (Module.finrank ℚ J : Cardinal)
  rw [show
      H.residueDegree rationalCyclotomicDegreeData =
        HR.residueDegree from rfl,
    ← HR.residueDegreeCardinal_eq_coe,
    DegreeData.residueDegreeCardinal,
    relativeIndexCardinal_eq_index_of_finite
      (show rationalCyclotomicDegreeData.fieldImage HR.field ≤
        (⊤ : Subgroup ZHatMul) from le_top)]
  norm_cast
  simpa only [HR, FiniteAbstractField.toFiniteResidueAbstractField,
    Subgroup.relIndex_top_right] using hindex

theorem
    abstractFixedFieldCyclotomicZHatIntersection_finrank_eq_of_embedding
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (ι :
      LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field →ₐ[ℚ]
        SeparableClosure ℚ) :
    Module.finrank ℚ
        ((ι.fieldRange ⊓ rationalCyclotomicZHatField :
          IntermediateField ℚ (SeparableClosure ℚ))) =
      Module.finrank ℚ
        ((LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field ⊓
          rationalCyclotomicZHatField :
            IntermediateField ℚ (SeparableClosure ℚ))) := by
  let K :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let T := rationalCyclotomicZHatField
  let J : IntermediateField ℚ (SeparableClosure ℚ) :=
    K ⊓ T
  let Jι : IntermediateField ℚ (SeparableClosure ℚ) :=
    ι.fieldRange ⊓ T
  let : FiniteDimensional ℚ K :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : FiniteDimensional ℚ J :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion
        (show J ≤ K from inf_le_left)).toLinearMap
      (IntermediateField.inclusion
        (show J ≤ K from inf_le_left)).injective
  let : FiniteDimensional ℚ ι.fieldRange :=
    (ι.equivFieldRange.toLinearEquiv).finiteDimensional
  let : FiniteDimensional ℚ Jι :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion
        (show Jι ≤ ι.fieldRange from inf_le_left)).toLinearMap
      (IntermediateField.inclusion
        (show Jι ≤ ι.fieldRange from inf_le_left)).injective
  let σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ :=
    AlgEquiv.ofBijective
      (ι.liftNormal (SeparableClosure ℚ))
      (AlgHom.normal_bijective
        ℚ (SeparableClosure ℚ) (SeparableClosure ℚ) _)
  have hσK (x : K) :
      σ (x : SeparableClosure ℚ) = ι x := by
    dsimp only [σ]
    rw [AlgEquiv.ofBijective_apply]
    simpa only [IntermediateField.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply] using
      ι.liftNormal_commutes (SeparableClosure ℚ) x
  have hmapK :
      K.map σ.toAlgHom = ι.fieldRange := by
    ext y
    constructor
    · rw [IntermediateField.mem_map]
      rintro ⟨x, hx, hxy⟩
      rw [AlgHom.mem_fieldRange]
      exact
        ⟨⟨x, hx⟩,
          (hσK ⟨x, hx⟩).symm.trans hxy⟩
    · rw [AlgHom.mem_fieldRange]
      rintro ⟨x, hxy⟩
      rw [IntermediateField.mem_map]
      exact
        ⟨(x : SeparableClosure ℚ), x.property,
          (hσK x).trans hxy⟩
  have hmapT :
      T.map σ.toAlgHom = T :=
    (IntermediateField.normal_iff_forall_map_eq'.1
      (by
        simpa only [T] using rationalCyclotomicZHatField_normal)) σ
  have hmapJ :
      J.map σ.toAlgHom = Jι := by
    dsimp only [J, Jι]
    rw [IntermediateField.map_inf, hmapK, hmapT]
  let e : J ≃ₐ[ℚ] Jι :=
    (IntermediateField.equivMap J σ.toAlgHom).trans
      (IntermediateField.equivOfEq hmapJ)
  exact e.toLinearEquiv.finrank_eq.symm

noncomputable instance rationalCyclotomicZHatFieldGal_isMulTorsionFree :
    IsMulTorsionFree
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
  Function.Injective.isMulTorsionFree
    rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom
    rationalCyclotomicZHatFieldGalEquivZHat.injective

variable (K : Type*) [Field K] [NumberField K]

def numberFieldCyclotomicZHatIntersection :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  numberFieldInRationalSeparableClosure K ⊓
    rationalCyclotomicZHatField

noncomputable def numberFieldCyclotomicZHatIntersectionEmbedding :
    numberFieldCyclotomicZHatIntersection K →ₐ[ℚ] K :=
  (numberFieldSeparableClosureEmbedding K).equivFieldRange.symm.toAlgHom.comp
    (IntermediateField.inclusion inf_le_left)

@[simp]
theorem numberFieldCyclotomicZHatIntersectionEmbedding_commutes
    (x : numberFieldCyclotomicZHatIntersection K) :
    numberFieldSeparableClosureEmbedding K
        (numberFieldCyclotomicZHatIntersectionEmbedding K x) =
      (x : SeparableClosure ℚ) := by
  change
    (((numberFieldSeparableClosureEmbedding K).equivFieldRange
      ((numberFieldSeparableClosureEmbedding K).equivFieldRange.symm
        ((IntermediateField.inclusion inf_le_left) x)) :
        numberFieldInRationalSeparableClosure K) :
      SeparableClosure ℚ) =
        (x : SeparableClosure ℚ)
  rw [AlgEquiv.apply_symm_apply]
  rfl

noncomputable instance
    numberFieldCyclotomicZHatIntersection_finiteDimensional :
    FiniteDimensional ℚ
      (numberFieldCyclotomicZHatIntersection K) := by
  let f :
      numberFieldCyclotomicZHatIntersection K →ₐ[ℚ]
        numberFieldInRationalSeparableClosure K :=
    (IntermediateField.inclusion
      (show
        numberFieldCyclotomicZHatIntersection K ≤
          numberFieldInRationalSeparableClosure K from
        inf_le_left))
  exact FiniteDimensional.of_injective f.toLinearMap f.injective

noncomputable instance
    numberFieldCyclotomicZHatIntersection_numberField :
    NumberField (numberFieldCyclotomicZHatIntersection K) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

noncomputable instance
    numberFieldCyclotomicZHatIntersection_isAbelianGalois :
    IsAbelianGalois ℚ
      (numberFieldCyclotomicZHatIntersection K) := by
  exact @IsAbelianGalois.of_algHom
    ℚ (numberFieldCyclotomicZHatIntersection K)
      rationalCyclotomicZHatField
    _ _ _ _ _
    (IntermediateField.inclusion
      (show
        numberFieldCyclotomicZHatIntersection K ≤
          rationalCyclotomicZHatField from
        inf_le_right))
    rationalCyclotomicZHatField_isAbelianGalois

noncomputable def cyclotomicZHatIntersectionDegree : ℕ :=
  Module.finrank ℚ (numberFieldCyclotomicZHatIntersection K)

theorem
    cyclotomicZHatIntersectionDegree_abstractFixedField_eq_intersection_finrank
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H.field H.finite
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    cyclotomicZHatIntersectionDegree F =
      Module.finrank ℚ
        ((F ⊓ rationalCyclotomicZHatField :
          IntermediateField ℚ (SeparableClosure ℚ))) := by
  dsimp only
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  change
    Module.finrank ℚ
        (numberFieldCyclotomicZHatIntersection F) =
      Module.finrank ℚ
        ((F ⊓ rationalCyclotomicZHatField :
          IntermediateField ℚ (SeparableClosure ℚ)))
  change
    Module.finrank ℚ
        (((numberFieldSeparableClosureEmbedding F).fieldRange ⊓
          rationalCyclotomicZHatField :
          IntermediateField ℚ (SeparableClosure ℚ))) =
      Module.finrank ℚ
        ((LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field ⊓ rationalCyclotomicZHatField :
          IntermediateField ℚ (SeparableClosure ℚ)))
  exact
    abstractFixedFieldCyclotomicZHatIntersection_finrank_eq_of_embedding
      H (numberFieldSeparableClosureEmbedding F)

theorem
    cyclotomicZHatIntersectionDegree_abstractFixedField_eq_residueDegree
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H.field H.finite
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    cyclotomicZHatIntersectionDegree F =
      (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
  exact
    (cyclotomicZHatIntersectionDegree_abstractFixedField_eq_intersection_finrank
      H).trans
      (rationalCyclotomicDegreeData_residueDegree_eq_intersection_finrank
        H).symm

theorem cyclotomicZHatIntersectionDegree_pos :
    0 < cyclotomicZHatIntersectionDegree K :=
  Module.finrank_pos

theorem cyclotomicZHatIntersectionDegree_dvd_finrank :
    cyclotomicZHatIntersectionDegree K ∣
      Module.finrank ℚ K := by
  have h :
      Module.finrank ℚ
          (numberFieldCyclotomicZHatIntersection K) ∣
        Module.finrank ℚ
          (numberFieldInRationalSeparableClosure K) :=
    IntermediateField.finrank_dvd_of_le_right
      (show
        numberFieldCyclotomicZHatIntersection K ≤
          numberFieldInRationalSeparableClosure K from
        inf_le_left)
  rw [numberFieldInRationalSeparableClosure] at h
  rw [←
    ((numberFieldSeparableClosureEmbedding K).equivFieldRange.toLinearEquiv).finrank_eq] at h
  simpa only [cyclotomicZHatIntersectionDegree] using h

theorem
    rationalCyclotomicZHatFieldGal_fixingSubgroup_image_eq_mulNat_range :
    (((numberFieldCyclotomicZHatIntersection K).restrict
          (show
            numberFieldCyclotomicZHatIntersection K ≤
              rationalCyclotomicZHatField from
            inf_le_right)).fixingSubgroup.map
        rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom).toAddSubgroup' =
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let E : IntermediateField ℚ rationalCyclotomicZHatField :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  let e :=
    rationalCyclotomicZHatFieldGalEquivZHat
  change
    (E.fixingSubgroup.map
      e.toMonoidHom).toAddSubgroup' =
        (zHatMulNat
          (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range
  refine
    zHatAddSubgroup_eq_mulNat_range_of_index_eq
      (E.fixingSubgroup.map
        e.toMonoidHom).toAddSubgroup'
      (cyclotomicZHatIntersectionDegree_pos K) ?_
  change
    (E.fixingSubgroup.map e.toMonoidHom).index =
      cyclotomicZHatIntersectionDegree K
  calc
    (E.fixingSubgroup.map e.toMonoidHom).index = E.fixingSubgroup.index :=
      Subgroup.index_map_equiv E.fixingSubgroup e.toMulEquiv
    _ = Module.finrank ℚ E :=
      (IntermediateField.finrank_eq_fixingSubgroup_index rationalCyclotomicZHatField E).symm
    _ = cyclotomicZHatIntersectionDegree K := by
      change
        Module.finrank ℚ
            ((numberFieldCyclotomicZHatIntersection K).restrict hle) =
          Module.finrank ℚ (numberFieldCyclotomicZHatIntersection K)
      exact
        ((IntermediateField.restrictAlgEquiv hle).toLinearEquiv).finrank_eq.symm

def numberFieldCyclotomicZHatFiniteCompositum
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  numberFieldInRationalSeparableClosure K ⊔
    IntermediateField.lift E.toIntermediateField

noncomputable instance
    numberFieldCyclotomicZHatFiniteCompositum_finiteDimensional
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    FiniteDimensional ℚ
      (numberFieldCyclotomicZHatFiniteCompositum K E) := by
  let : FiniteDimensional ℚ (IntermediateField.lift E.toIntermediateField) :=
    ((IntermediateField.liftAlgEquiv E.toIntermediateField).toLinearEquiv).finiteDimensional
  exact
    IntermediateField.finiteDimensional_sup
      (numberFieldInRationalSeparableClosure K)
      (IntermediateField.lift E.toIntermediateField)

noncomputable instance
    numberFieldCyclotomicZHatFiniteCompositum_numberField
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
  NumberField.of_module_finite ℚ
    (numberFieldCyclotomicZHatFiniteCompositum K E)

noncomputable def
    numberFieldCyclotomicZHatFiniteCompositumEmbedding
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    K →ₐ[ℚ] numberFieldCyclotomicZHatFiniteCompositum K E :=
  (numberFieldSeparableClosureEmbedding K).codRestrict
    (numberFieldCyclotomicZHatFiniteCompositum K E).toSubalgebra
    (fun x =>
      (show numberFieldInRationalSeparableClosure K ≤
          numberFieldCyclotomicZHatFiniteCompositum K E from
        le_sup_left)
        (show numberFieldSeparableClosureEmbedding K x ∈
            numberFieldInRationalSeparableClosure K from
          (AlgHom.mem_fieldRange).mpr ⟨x, rfl⟩))

noncomputable def
    rationalCyclotomicZHatFiniteLayerCompositumEmbedding
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    E →ₐ[ℚ] numberFieldCyclotomicZHatFiniteCompositum K E :=
  (IntermediateField.inclusion le_sup_right).comp
    (IntermediateField.liftAlgEquiv E.toIntermediateField).toAlgHom

noncomputable instance
    numberFieldCyclotomicZHatFiniteCompositum_algebra
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra K
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
  (numberFieldCyclotomicZHatFiniteCompositumEmbedding K E).toRingHom.toAlgebra

noncomputable instance
    rationalCyclotomicZHatFiniteLayerCompositum_algebra
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra E
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
  (rationalCyclotomicZHatFiniteLayerCompositumEmbedding K E).toRingHom.toAlgebra

noncomputable instance
    rationalCyclotomicZHatFiniteLayerCompositum_smul
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    SMul E
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
  (rationalCyclotomicZHatFiniteLayerCompositum_algebra K E).toSMul

def numberFieldCyclotomicZHatFiniteIntersection
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IntermediateField ℚ E :=
  IntermediateField.comap
    (rationalCyclotomicZHatFiniteLayerCompositumEmbedding K E)
    (numberFieldCyclotomicZHatFiniteCompositumEmbedding K E).fieldRange

theorem
    numberFieldCyclotomicZHatFiniteIntersection_coe_mem_intersection
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (x : E)
    (hx :
      x ∈ numberFieldCyclotomicZHatFiniteIntersection K E) :
    ((((x : E) : rationalCyclotomicZHatField) :
        SeparableClosure ℚ)) ∈
      numberFieldCyclotomicZHatIntersection K := by
  let C :=
    numberFieldCyclotomicZHatFiniteCompositum K E
  let eK : K →ₐ[ℚ] C :=
    numberFieldCyclotomicZHatFiniteCompositumEmbedding K E
  let eE : E →ₐ[ℚ] C :=
    rationalCyclotomicZHatFiniteLayerCompositumEmbedding K E
  change eE x ∈ eK.fieldRange at hx
  rw [AlgHom.mem_fieldRange] at hx
  obtain ⟨k, hk⟩ := hx
  have hkΩ :
      numberFieldSeparableClosureEmbedding K k =
        ((((x : E) : rationalCyclotomicZHatField) :
          SeparableClosure ℚ)) := by
    have h := congrArg (fun y : C => y.1) hk
    change numberFieldSeparableClosureEmbedding K k =
      ((((x : E) : rationalCyclotomicZHatField) :
        SeparableClosure ℚ)) at h
    exact h
  constructor
  · exact ⟨k, hkΩ⟩
  · exact ((x : E) : rationalCyclotomicZHatField).property

instance
    numberFieldCyclotomicZHatFiniteCompositum_scalarTower
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ K
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
  IsScalarTower.of_algebraMap_eq'
    ((numberFieldCyclotomicZHatFiniteCompositumEmbedding K E).comp_algebraMap.symm)

instance
    rationalCyclotomicZHatFiniteLayerCompositum_scalarTower
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ E
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
  IsScalarTower.of_algebraMap_eq'
    ((rationalCyclotomicZHatFiniteLayerCompositumEmbedding K E).comp_algebraMap.symm)

noncomputable instance
    numberFieldCyclotomicZHatFiniteCompositum_finiteDimensional_over_K
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    FiniteDimensional K
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
  FiniteDimensional.right ℚ K
    (numberFieldCyclotomicZHatFiniteCompositum K E)

noncomputable local instance rationalCyclotomicLayerCompositumModule
    (E : FiniteGaloisIntermediateField ℚ rationalCyclotomicZHatField) :
    Module E (numberFieldCyclotomicZHatFiniteCompositum K E) := by
  let : Algebra E (numberFieldCyclotomicZHatFiniteCompositum K E) :=
    rationalCyclotomicZHatFiniteLayerCompositum_algebra K E
  exact Algebra.toModule

noncomputable instance
    numberFieldCyclotomicZHatFiniteCompositum_finiteDimensional_over_layer
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    FiniteDimensional E
      (numberFieldCyclotomicZHatFiniteCompositum K E) := by
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : Algebra E
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
    ((rationalCyclotomicZHatFiniteLayerCompositumEmbedding K E).toRingHom).toAlgebra
  let : Module E
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
    Algebra.toModule
  let : IsScalarTower ℚ E
      (numberFieldCyclotomicZHatFiniteCompositum K E) :=
    rationalCyclotomicZHatFiniteLayerCompositum_scalarTower K E
  exact
    FiniteDimensional.right ℚ E
      (numberFieldCyclotomicZHatFiniteCompositum K E)

noncomputable instance
    numberFieldCyclotomicZHatFiniteCompositum_isGalois
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsGalois K
      (numberFieldCyclotomicZHatFiniteCompositum K E) := by
  let C :=
    numberFieldCyclotomicZHatFiniteCompositum K E
  let : Algebra ℚ C := C.algebra'
  let A : IntermediateField ℚ C :=
    (numberFieldInRationalSeparableClosure K).restrict
      (show
        numberFieldInRationalSeparableClosure K ≤ C from
        le_sup_left)
  let B : IntermediateField ℚ C :=
    (IntermediateField.lift E.toIntermediateField).restrict
      (show IntermediateField.lift E.toIntermediateField ≤ C from le_sup_right)
  let : Algebra ℚ B := B.algebra'
  let eK : K ≃ₐ[ℚ] A :=
    (numberFieldSeparableClosureEmbedding K).equivFieldRange.trans
      (IntermediateField.restrictAlgEquiv le_sup_left)
  let eE : E ≃ₐ[ℚ] B :=
    (IntermediateField.liftAlgEquiv E.toIntermediateField).trans
      (IntermediateField.restrictAlgEquiv le_sup_right)
  let hE : IsGalois ℚ E := E.isGalois
  let : IsGalois ℚ E := hE
  let hfiniteB : FiniteDimensional ℚ B :=
    eE.toLinearEquiv.finiteDimensional
  let hB : IsGalois ℚ B :=
    @IsGalois.of_algEquiv ℚ E _ _ B _ _ _ hE eE
  let : FiniteDimensional ℚ B := hfiniteB
  let : IsGalois ℚ B := hB
  have hsup : B ⊔ A = ⊤ := by
    apply IntermediateField.lift_injective C
    rw [IntermediateField.lift_sup,
      IntermediateField.lift_restrict,
      IntermediateField.lift_restrict,
      IntermediateField.lift_top]
    exact sup_comm _ _
  let : IsGalois A C :=
    @IsGalois.sup_right ℚ _ C _ _ B A hB hfiniteB hsup
  refine
    @IsGalois.of_equiv_equiv A C _ _ _ K C _ _ _ (by infer_instance)
      eK.symm.toRingEquiv (RingEquiv.refl C) ?_
  ext x
  have heK (y : K) :
      algebraMap K C y = algebraMap A C (eK y) := by
    apply Subtype.ext
    rfl
  simpa using
    congrArg (fun z : C => (z : SeparableClosure ℚ)) (heK (eK.symm x))

noncomputable instance
    numberFieldCyclotomicZHatFiniteCompositum_isAbelianGalois
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsAbelianGalois K
      (numberFieldCyclotomicZHatFiniteCompositum K E) := by
  let C :=
    numberFieldCyclotomicZHatFiniteCompositum K E
  let : Algebra ℚ C := C.algebra'
  let A : IntermediateField ℚ C :=
    (numberFieldInRationalSeparableClosure K).restrict
      (show
        numberFieldInRationalSeparableClosure K ≤ C from
        le_sup_left)
  let B : IntermediateField ℚ C :=
    (IntermediateField.lift E.toIntermediateField).restrict
      (show IntermediateField.lift E.toIntermediateField ≤ C from le_sup_right)
  let : Algebra ℚ B := B.algebra'
  let eK : K ≃ₐ[ℚ] A :=
    (numberFieldSeparableClosureEmbedding K).equivFieldRange.trans
      (IntermediateField.restrictAlgEquiv le_sup_left)
  let eE : E ≃ₐ[ℚ] B :=
    (IntermediateField.liftAlgEquiv E.toIntermediateField).trans
      (IntermediateField.restrictAlgEquiv le_sup_right)
  let hE : IsGalois ℚ E := E.isGalois
  let : IsGalois ℚ E := hE
  let hfiniteB : FiniteDimensional ℚ B :=
    eE.toLinearEquiv.finiteDimensional
  let : IsAbelianGalois ℚ E :=
    IsAbelianGalois.tower_bot ℚ E rationalCyclotomicZHatField
  let hB : IsAbelianGalois ℚ B :=
    @IsAbelianGalois.of_algHom ℚ B E _ _ _ _ _ eE.symm.toAlgHom
      (IsAbelianGalois.tower_bot ℚ E rationalCyclotomicZHatField)
  let : FiniteDimensional ℚ B := hfiniteB
  let : IsAbelianGalois ℚ B := hB
  have hsup : B ⊔ A = ⊤ := by
    apply IntermediateField.lift_injective C
    rw [IntermediateField.lift_sup,
      IntermediateField.lift_restrict,
      IntermediateField.lift_restrict,
      IntermediateField.lift_top]
    exact sup_comm _ _
  let : IsGalois A C :=
    @IsGalois.sup_right ℚ _ C _ _ B A hB.toIsGalois hfiniteB hsup
  let r :
      (C ≃ₐ[A] C) →* (B ≃ₐ[ℚ] B) :=
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ B A C
  have hr : Function.Injective r :=
    IntermediateField.restrictRestrictAlgEquivMapHom_injective B A hsup
  let : IsAbelianGalois A C :=
    { is_comm.comm := fun σ τ => by
        apply hr
        calc
          r (σ * τ) = r σ * r τ := r.map_mul σ τ
          _ = r τ * r σ := IsMulCommutative.is_comm.comm _ _
          _ = r (τ * σ) := (r.map_mul τ σ).symm }
  have heK (x : K) :
      algebraMap K C x =
        algebraMap A C (eK x) := by
    apply Subtype.ext
    rfl
  let changeBase :
      (C ≃ₐ[K] C) →* (C ≃ₐ[A] C) :=
    { toFun := fun σ =>
        { σ.toRingEquiv with
          commutes' := by
            intro y
            have hy :
                algebraMap K C (eK.symm y) =
                  algebraMap A C y := by
              simpa using heK (eK.symm y)
            rw [← hy]
            change σ (algebraMap K C (eK.symm y)) =
              algebraMap K C (eK.symm y)
            exact σ.commutes _ }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hchangeBase :
      Function.Injective changeBase := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro x
    exact
      congrArg
        (fun f : C ≃ₐ[A] C => f x)
        hστ
  exact
    { is_comm.comm := fun σ τ => by
        apply hchangeBase
        calc
          changeBase (σ * τ) = changeBase σ * changeBase τ :=
            changeBase.map_mul σ τ
          _ = changeBase τ * changeBase σ := IsMulCommutative.is_comm.comm _ _
          _ = changeBase (τ * σ) := (changeBase.map_mul τ σ).symm }

theorem
    numberFieldCyclotomicZHatFiniteCompositum_restriction_range
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : Normal ℚ E := E.isGalois.to_normal
    let C :=
      numberFieldCyclotomicZHatFiniteCompositum K E
    (IntermediateField.restrictRestrictAlgEquivMapHom
        ℚ E K C).range =
      (numberFieldCyclotomicZHatFiniteIntersection K E).fixingSubgroup := by
  let : Normal ℚ E := E.isGalois.to_normal
  let C :=
    numberFieldCyclotomicZHatFiniteCompositum K E
  let : Algebra ℚ C := C.algebra'
  let : Algebra K C :=
    numberFieldCyclotomicZHatFiniteCompositum_algebra K E
  let : IsScalarTower ℚ K C :=
    numberFieldCyclotomicZHatFiniteCompositum_scalarTower K E
  let : Algebra E C :=
    rationalCyclotomicZHatFiniteLayerCompositum_algebra K E
  let : IsScalarTower ℚ E C :=
    rationalCyclotomicZHatFiniteLayerCompositum_scalarTower K E
  let eK : K →ₐ[ℚ] C :=
    numberFieldCyclotomicZHatFiniteCompositumEmbedding K E
  let eE : E →ₐ[ℚ] C :=
    rationalCyclotomicZHatFiniteLayerCompositumEmbedding K E
  let r :
      (C ≃ₐ[K] C) →* (E ≃ₐ[ℚ] E) :=
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ E K C
  let J : IntermediateField ℚ E :=
    numberFieldCyclotomicZHatFiniteIntersection K E
  have restriction_commutes
      (τ : C ≃ₐ[K] C) (x : E) :
      eE (r τ x) = τ (eE x) := by
    change algebraMap E C (r τ x) = τ (algebraMap E C x)
    change
      algebraMap E C
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ C τ) E) x) =
        (MulSemiringAction.toAlgEquiv ℚ C τ) (algebraMap E C x)
    exact AlgEquiv.restrictNormal_commutes
      (MulSemiringAction.toAlgEquiv ℚ C τ) E x
  have hfixedField :
      IntermediateField.fixedField r.range = J := by
    ext x
    rw [IntermediateField.mem_fixedField_iff]
    change
      (∀ σ, σ ∈ r.range → σ x = x) ↔
        eE x ∈ eK.fieldRange
    constructor
    · intro hx
      have hfixed :
          ∀ τ : C ≃ₐ[K] C, τ (eE x) = eE x := by
        intro τ
        have hxτ :
            r τ x = x :=
          hx (r τ) ⟨τ, rfl⟩
        have hrestrict :
            eE (r τ x) = τ (eE x) := by
          exact restriction_commutes τ x
        exact hrestrict.symm.trans (congrArg eE hxτ)
      have hmem :
          eE x ∈ Set.range (algebraMap K C) :=
        (IsGalois.mem_range_algebraMap_iff_fixed
          (eE x)).2 hfixed
      rw [AlgHom.mem_fieldRange]
      obtain ⟨k, hk⟩ := hmem
      refine ⟨k, ?_⟩
      change algebraMap K C k = eE x
      exact hk
    · intro hx σ hσ
      obtain ⟨τ, rfl⟩ := hσ
      rw [AlgHom.mem_fieldRange] at hx
      obtain ⟨k, hk⟩ := hx
      apply eE.injective
      change eE (r τ x) = eE x
      have hrestrict :
          eE (r τ x) = τ (eE x) := by
        exact restriction_commutes τ x
      rw [hrestrict, ← hk]
      change τ (algebraMap K C k) = algebraMap K C k
      exact τ.commutes k
  calc
    r.range =
        (IntermediateField.fixedField r.range).fixingSubgroup :=
      (IntermediateField.fixingSubgroup_fixedField
        r.range).symm
    _ = J.fixingSubgroup := by rw [hfixedField]

def numberFieldCyclotomicZHatCompositum :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  numberFieldInRationalSeparableClosure K ⊔
    rationalCyclotomicZHatField

noncomputable def numberFieldCyclotomicZHatCompositumEmbedding :
    K →ₐ[ℚ] numberFieldCyclotomicZHatCompositum K :=
  (numberFieldSeparableClosureEmbedding K).codRestrict
    (numberFieldCyclotomicZHatCompositum K).toSubalgebra
    (fun x =>
      (show numberFieldInRationalSeparableClosure K ≤
          numberFieldCyclotomicZHatCompositum K from
        le_sup_left)
        (show numberFieldSeparableClosureEmbedding K x ∈
            numberFieldInRationalSeparableClosure K from
          (AlgHom.mem_fieldRange).mpr ⟨x, rfl⟩))

noncomputable def rationalCyclotomicZHatCompositumEmbedding :
    rationalCyclotomicZHatField →ₐ[ℚ]
      numberFieldCyclotomicZHatCompositum K :=
  IntermediateField.inclusion le_sup_right

noncomputable instance numberFieldCyclotomicZHatCompositum_algebra :
    Algebra K (numberFieldCyclotomicZHatCompositum K) :=
  ((numberFieldCyclotomicZHatCompositumEmbedding K).toRingHom).toAlgebra

noncomputable instance rationalCyclotomicZHatCompositum_algebra :
    Algebra rationalCyclotomicZHatField
      (numberFieldCyclotomicZHatCompositum K) :=
  ((rationalCyclotomicZHatCompositumEmbedding K).toRingHom).toAlgebra

instance numberFieldCyclotomicZHatCompositum_scalarTower :
    IsScalarTower ℚ K
      (numberFieldCyclotomicZHatCompositum K) :=
  IsScalarTower.of_algebraMap_eq'
    ((numberFieldCyclotomicZHatCompositumEmbedding K).comp_algebraMap.symm)

instance rationalCyclotomicZHatCompositum_scalarTower :
    IsScalarTower ℚ rationalCyclotomicZHatField
      (numberFieldCyclotomicZHatCompositum K) :=
  IsScalarTower.of_algebraMap_eq'
    ((rationalCyclotomicZHatCompositumEmbedding K).comp_algebraMap.symm)

noncomputable instance
    numberFieldCyclotomicZHatCompositum_isGalois :
    IsGalois K (numberFieldCyclotomicZHatCompositum K) := by
  let A : IntermediateField ℚ (SeparableClosure ℚ) :=
    numberFieldInRationalSeparableClosure K
  let : Algebra A (SeparableClosure ℚ) := A.val.toAlgebra
  let rationalCyclotomicZHatFieldIsGalois :
      IsGalois ℚ rationalCyclotomicZHatField :=
    rationalCyclotomicZHatField_isAbelianGalois.toIsGalois
  let C := numberFieldCyclotomicZHatCompositum K
  let eK : K ≃ₐ[ℚ] A :=
    (numberFieldSeparableClosureEmbedding K).equivFieldRange
  have hG :
      ∀ E : FiniteGaloisIntermediateField ℚ rationalCyclotomicZHatField,
        IsGalois A
          (IntermediateField.extendScalars (F := A)
            (E := A ⊔ IntermediateField.lift E.toIntermediateField)
            le_sup_left) := by
    intro E
    let D := numberFieldCyclotomicZHatFiniteCompositum K E
    let hAD : A ≤ D := by
      dsimp only [A, D, numberFieldCyclotomicZHatFiniteCompositum]
      exact le_sup_left
    let : Algebra A D := (IntermediateField.inclusion hAD).toAlgebra
    change IsGalois A (IntermediateField.extendScalars hAD)
    have hcompat (x : K) :
        algebraMap K D x = IntermediateField.inclusion hAD (eK x) := by
      apply Subtype.ext
      rfl
    refine
      IsGalois.of_equiv_equiv
        (F := K) (E := D) (M := A) (N := D)
        (h := by infer_instance)
        (f := eK.toRingEquiv) (g := RingEquiv.refl D) ?_
    apply RingHom.ext
    intro x
    have hADmap (y : A) :
        algebraMap A D y = IntermediateField.inclusion hAD y := by
      rfl
    change algebraMap A D (eK x) = algebraMap K D x
    exact (hADmap (eK x)).trans (hcompat x).symm
  let hAC : A ≤ C := by
    dsimp only [A, C, numberFieldCyclotomicZHatCompositum]
    exact le_sup_left
  let full : IntermediateField A (SeparableClosure ℚ) :=
    IntermediateField.extendScalars hAC
  have hfull0 : IsGalois A
      (IntermediateField.extendScalars (F := A)
        (E := A ⊔ rationalCyclotomicZHatField) le_sup_left) :=
    @IntermediateField.isGalois_extendScalars_sup_of_forall_finiteGalois
      ℚ (SeparableClosure ℚ) _ _ _ A rationalCyclotomicZHatField
      rationalCyclotomicZHatFieldIsGalois hG
  have hfull_eq : full =
      IntermediateField.extendScalars (F := A)
        (E := A ⊔ rationalCyclotomicZHatField) le_sup_left := by
    dsimp only [full, hAC, C, numberFieldCyclotomicZHatCompositum]
  have hfull : IsGalois A full := by
    change IsGalois A
      (IntermediateField.extendScalars (F := A)
        (E := A ⊔ rationalCyclotomicZHatField) le_sup_left)
    exact hfull0
  let : Algebra A C := (IntermediateField.inclusion hAC).toAlgebra
  have hfull' := hfull
  change IsGalois A C at hfull'
  let : IsGalois A C := hfull'
  have hcompat (x : K) :
      algebraMap K C x =
        IntermediateField.inclusion hAC (eK x) := by
    apply Subtype.ext
    rfl
  refine
    IsGalois.of_equiv_equiv
      (F := A) (E := C) (M := K) (N := C)
      (h := hfull')
      (f := eK.symm.toRingEquiv) (g := RingEquiv.refl C) ?_
  apply RingHom.ext
  intro x
  have hACmap (y : A) :
      algebraMap A C y = IntermediateField.inclusion hAC y := by
    rfl
  have hEq : algebraMap K C (eK.symm x) = algebraMap A C x := by
    refine (hcompat (eK.symm x)).trans ?_
    rw [eK.apply_symm_apply]
    exact (hACmap x).symm
  exact hEq

noncomputable instance
    numberFieldCyclotomicZHatCompositum_isAbelianGalois :
    IsAbelianGalois K
      (numberFieldCyclotomicZHatCompositum K) := by
  let C := numberFieldCyclotomicZHatCompositum K
  let : Algebra ℚ C := C.algebra'
  let A : IntermediateField ℚ C :=
    (numberFieldInRationalSeparableClosure K).restrict
      (show
        numberFieldInRationalSeparableClosure K ≤ C from
        le_sup_left)
  let B : IntermediateField ℚ C :=
    rationalCyclotomicZHatField.restrict
      (show rationalCyclotomicZHatField ≤ C from le_sup_right)
  let : Algebra ℚ B := B.algebra'
  let eK : K ≃ₐ[ℚ] A :=
    (numberFieldSeparableClosureEmbedding K).equivFieldRange.trans
      (IntermediateField.restrictAlgEquiv le_sup_left)
  let eT : rationalCyclotomicZHatField ≃ₐ[ℚ] B :=
    IntermediateField.restrictAlgEquiv le_sup_right
  let hB : IsAbelianGalois ℚ B :=
    @IsAbelianGalois.of_algHom ℚ B rationalCyclotomicZHatField
      _ _ _ _ _ eT.symm.toAlgHom
      rationalCyclotomicZHatField_isAbelianGalois
  let : IsAbelianGalois ℚ B := hB
  have hsup : B ⊔ A = ⊤ := by
    apply IntermediateField.lift_injective C
    rw [IntermediateField.lift_sup,
      IntermediateField.lift_restrict,
      IntermediateField.lift_restrict,
      IntermediateField.lift_top]
    exact sup_comm _ _
  have heK (x : K) :
      algebraMap K C x =
        algebraMap A C (eK x) := by
    apply Subtype.ext
    rfl
  let hAC : IsGalois A C := by
    refine
      @IsGalois.of_equiv_equiv K C _ _ _ A C _ _ _ (by infer_instance)
        eK.toRingEquiv (RingEquiv.refl C) ?_
    ext x
    simpa using
      congrArg (fun z : C => (z : SeparableClosure ℚ)) (heK x).symm
  let : IsGalois A C := hAC
  let r :
      (C ≃ₐ[A] C) →* (B ≃ₐ[ℚ] B) :=
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ B A C
  have hr : Function.Injective r :=
    IntermediateField.restrictRestrictAlgEquivMapHom_injective
      B A hsup
  let : IsAbelianGalois A C :=
    { is_comm.comm := fun σ τ => by
        apply hr
        calc
          r (σ * τ) = r σ * r τ := r.map_mul σ τ
          _ = r τ * r σ := IsMulCommutative.is_comm.comm _ _
          _ = r (τ * σ) := (r.map_mul τ σ).symm }
  let changeBase :
      (C ≃ₐ[K] C) →* (C ≃ₐ[A] C) :=
    { toFun := fun σ =>
        { σ.toRingEquiv with
          commutes' := by
            intro y
            have hy :
                algebraMap K C (eK.symm y) =
                  algebraMap A C y := by
              simpa using heK (eK.symm y)
            rw [← hy]
            change σ (algebraMap K C (eK.symm y)) =
              algebraMap K C (eK.symm y)
            exact σ.commutes _ }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hchangeBase :
      Function.Injective changeBase := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro x
    exact
      congrArg
        (fun f : C ≃ₐ[A] C => f x)
        hστ
  exact
    { is_comm.comm := fun σ τ => by
        apply hchangeBase
        calc
          changeBase (σ * τ) = changeBase σ * changeBase τ :=
            changeBase.map_mul σ τ
          _ = changeBase τ * changeBase σ := IsMulCommutative.is_comm.comm _ _
          _ = changeBase (τ * σ) :=
            (changeBase.map_mul τ σ).symm }

noncomputable def
    numberFieldCyclotomicZHatFiniteCompositumInclusion
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    numberFieldCyclotomicZHatFiniteCompositum K E →ₐ[ℚ]
      numberFieldCyclotomicZHatCompositum K :=
  IntermediateField.inclusion
    (sup_le_sup le_rfl
      (IntermediateField.lift_le E.toIntermediateField))

noncomputable def
    numberFieldCyclotomicZHatFiniteCompositumInclusionOverBase
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    numberFieldCyclotomicZHatFiniteCompositum K E →ₐ[K]
      numberFieldCyclotomicZHatCompositum K := by
  let f :=
    numberFieldCyclotomicZHatFiniteCompositumInclusion K E
  exact
    { f.toRingHom with
      commutes' := by
        intro x
        rfl }

noncomputable def
    numberFieldCyclotomicZHatFiniteLayerInCompositum
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IntermediateField K
      (numberFieldCyclotomicZHatCompositum K) :=
  (numberFieldCyclotomicZHatFiniteCompositumInclusionOverBase K E).fieldRange

noncomputable instance
    numberFieldCyclotomicZHatFiniteLayerInCompositum_finiteDimensional
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    FiniteDimensional K
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  (AlgEquiv.toLinearEquiv
    (AlgHom.equivFieldRange
      (numberFieldCyclotomicZHatFiniteCompositumInclusionOverBase K E))).finiteDimensional

noncomputable instance
    numberFieldCyclotomicZHatFiniteLayerInCompositum_isAbelianGalois
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsAbelianGalois K
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  IsAbelianGalois.of_algHom
    (AlgEquiv.toAlgHom
      (AlgEquiv.symm
        (AlgHom.equivFieldRange
          (numberFieldCyclotomicZHatFiniteCompositumInclusionOverBase K E))))

noncomputable instance
    numberFieldCyclotomicZHatFiniteLayerInCompositum_numberField
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  NumberField.of_module_finite K
    (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)

instance
    numberFieldCyclotomicZHatFiniteLayerInCompositum_scalarTower
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ K
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  apply Subtype.ext
  change algebraMap ℚ (numberFieldCyclotomicZHatCompositum K) x =
    algebraMap K (numberFieldCyclotomicZHatCompositum K)
      (algebraMap ℚ K x)
  exact
    IsScalarTower.algebraMap_apply
      ℚ K (numberFieldCyclotomicZHatCompositum K) x

noncomputable def
    rationalCyclotomicZHatFiniteLayerInCompositumEmbedding
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    E →ₐ[ℚ]
      numberFieldCyclotomicZHatFiniteLayerInCompositum K E := by
  exact
    (AlgEquiv.toAlgHom
      (AlgEquiv.restrictScalars ℚ
        (AlgHom.equivFieldRange
          (numberFieldCyclotomicZHatFiniteCompositumInclusionOverBase K E)))).comp
      (rationalCyclotomicZHatFiniteLayerCompositumEmbedding K E)

noncomputable instance
    rationalCyclotomicZHatFiniteLayerInCompositum_algebra
  (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Algebra E
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  RingHom.toAlgebra
    (AlgHom.toRingHom
      (rationalCyclotomicZHatFiniteLayerInCompositumEmbedding K E))

noncomputable instance
    rationalCyclotomicZHatFiniteLayerInCompositum_smul
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    SMul E
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  Algebra.toSMul
    (self := rationalCyclotomicZHatFiniteLayerInCompositum_algebra K E)

instance
    rationalCyclotomicZHatFiniteLayerInCompositum_scalarTower
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IsScalarTower ℚ E
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  IsScalarTower.of_algebraMap_eq'
    (AlgHom.comp_algebraMap
      (rationalCyclotomicZHatFiniteLayerInCompositumEmbedding K E)).symm

noncomputable def
    numberFieldCyclotomicZHatFiniteGaloisLayerInCompositum
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    FiniteGaloisIntermediateField K
      (numberFieldCyclotomicZHatCompositum K) where
  toIntermediateField :=
    numberFieldCyclotomicZHatFiniteLayerInCompositum K E
  finiteDimensional := inferInstance
  isGalois := inferInstance

noncomputable def numberFieldCyclotomicZHatCompositumRestriction :
    Gal((numberFieldCyclotomicZHatCompositum K)/K) →*
      Gal(rationalCyclotomicZHatField/ℚ) :=
  IntermediateField.restrictRestrictAlgEquivMapHom
    ℚ rationalCyclotomicZHatField K
      (numberFieldCyclotomicZHatCompositum K)

theorem numberFieldCyclotomicZHatCompositumRestriction_injective :
    Function.Injective
      (numberFieldCyclotomicZHatCompositumRestriction K) := by
  let C := numberFieldCyclotomicZHatCompositum K
  let : Algebra ℚ C := C.algebra'
  let : Algebra K C := numberFieldCyclotomicZHatCompositum_algebra K
  let : IsScalarTower ℚ K C :=
    numberFieldCyclotomicZHatCompositum_scalarTower K
  let : Algebra rationalCyclotomicZHatField C :=
    rationalCyclotomicZHatCompositum_algebra K
  let : IsScalarTower ℚ rationalCyclotomicZHatField C :=
    rationalCyclotomicZHatCompositum_scalarTower K
  let A : IntermediateField ℚ C :=
    (numberFieldInRationalSeparableClosure K).restrict
      (show
        numberFieldInRationalSeparableClosure K ≤ C from
        le_sup_left)
  let B : IntermediateField ℚ C :=
    rationalCyclotomicZHatField.restrict
      (show rationalCyclotomicZHatField ≤ C from le_sup_right)
  let : Algebra ℚ B := B.algebra'
  let eK : K ≃ₐ[ℚ] A :=
    (numberFieldSeparableClosureEmbedding K).equivFieldRange.trans
      (IntermediateField.restrictAlgEquiv le_sup_left)
  let eT : rationalCyclotomicZHatField ≃ₐ[ℚ] B :=
    IntermediateField.restrictAlgEquiv le_sup_right
  let hB : IsAbelianGalois ℚ B :=
    @IsAbelianGalois.of_algHom ℚ B rationalCyclotomicZHatField
      _ _ _ _ _ eT.symm.toAlgHom
      rationalCyclotomicZHatField_isAbelianGalois
  let : IsAbelianGalois ℚ B := hB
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
    IntermediateField.restrictRestrictAlgEquivMapHom_injective B A hsup
  have heK (x : K) :
      algebraMap K C x = algebraMap A C (eK x) := by
    apply Subtype.ext
    rfl
  let changeBase :
      (C ≃ₐ[K] C) →* (C ≃ₐ[A] C) :=
    { toFun := fun σ =>
        { σ.toRingEquiv with
          commutes' := by
            intro y
            have hy :
                algebraMap K C (eK.symm y) =
                  algebraMap A C y := by
              simpa using heK (eK.symm y)
            rw [← hy]
            change σ (algebraMap K C (eK.symm y)) =
              algebraMap K C (eK.symm y)
            exact σ.commutes _ }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hchangeBase : Function.Injective changeBase := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun f : C ≃ₐ[A] C => f x) hστ
  let transportT :
      Gal(rationalCyclotomicZHatField/ℚ) →*
        (B ≃ₐ[ℚ] B) :=
    (AlgEquiv.autCongr eT).toMonoidHom
  have raw_restriction_commutes
      (σ : C ≃ₐ[K] C) (x : rationalCyclotomicZHatField) :
      (eT ((numberFieldCyclotomicZHatCompositumRestriction K σ) x) : C) =
        σ (eT x : C) := by
    change
      algebraMap rationalCyclotomicZHatField C
          (numberFieldCyclotomicZHatCompositumRestriction K σ x) =
        σ (algebraMap rationalCyclotomicZHatField C x)
    change
      algebraMap rationalCyclotomicZHatField C
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ C σ)
            rationalCyclotomicZHatField) x) =
        (MulSemiringAction.toAlgEquiv ℚ C σ)
          (algebraMap rationalCyclotomicZHatField C x)
    exact AlgEquiv.restrictNormal_commutes
      (MulSemiringAction.toAlgEquiv ℚ C σ)
      rationalCyclotomicZHatField x
  have hcomm (σ : C ≃ₐ[K] C) :
      transportT (numberFieldCyclotomicZHatCompositumRestriction K σ) =
        rB (changeBase σ) := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := eT.surjective x
    apply Subtype.ext
    have hBrestrict :
        (rB (changeBase σ) (eT y) : C) =
          changeBase σ (eT y : C) := by
      exact IntermediateField.restrictRestrictAlgEquivMapHom_apply
        B A (changeBase σ) (eT y)
    calc
      (transportT (numberFieldCyclotomicZHatCompositumRestriction K σ)
          (eT y) : C) =
          (eT (numberFieldCyclotomicZHatCompositumRestriction K σ y) : C) := by
            change
              ((eT.symm.trans
                ((numberFieldCyclotomicZHatCompositumRestriction K σ).trans eT))
                  (eT y) : C) =
                (eT ((numberFieldCyclotomicZHatCompositumRestriction K σ) y) : C)
            simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
      _ = σ (eT y : C) := raw_restriction_commutes σ y
      _ = changeBase σ (eT y : C) := rfl
      _ = (rB (changeBase σ) (eT y) : C) := hBrestrict.symm
  intro σ τ hστ
  apply hchangeBase
  apply hrB
  rw [← hcomm σ, ← hcomm τ, hστ]

theorem
    restrictNormalHom_numberFieldCyclotomicZHatCompositumRestriction
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (σ :
      Gal((numberFieldCyclotomicZHatCompositum K)/K)) :
    letI : Algebra ℚ (numberFieldCyclotomicZHatCompositum K) :=
      (numberFieldCyclotomicZHatCompositum K).algebra'
    letI : Algebra K (numberFieldCyclotomicZHatCompositum K) :=
      numberFieldCyclotomicZHatCompositum_algebra K
    letI : IsScalarTower ℚ K (numberFieldCyclotomicZHatCompositum K) :=
      numberFieldCyclotomicZHatCompositum_scalarTower K
    letI : Normal ℚ E := E.isGalois.to_normal
    letI : Normal K
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) := by
      let : IsAbelianGalois K
          (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
        numberFieldCyclotomicZHatFiniteLayerInCompositum_isAbelianGalois K E
      exact IsGalois.to_normal
    letI : IsScalarTower K
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (numberFieldCyclotomicZHatCompositum K) := by
      exact IntermediateField.isScalarTower_mid
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
    AlgEquiv.restrictNormalHom E
        (numberFieldCyclotomicZHatCompositumRestriction K σ) =
      IntermediateField.restrictRestrictAlgEquivMapHom
          ℚ E K
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (AlgEquiv.restrictNormalHom
          (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          σ) := by
  let : Normal ℚ E := E.isGalois.to_normal
  let : Algebra ℚ (numberFieldCyclotomicZHatCompositum K) :=
    (numberFieldCyclotomicZHatCompositum K).algebra'
  let : Algebra K (numberFieldCyclotomicZHatCompositum K) :=
    numberFieldCyclotomicZHatCompositum_algebra K
  let : IsScalarTower ℚ K (numberFieldCyclotomicZHatCompositum K) :=
    numberFieldCyclotomicZHatCompositum_scalarTower K
  let : Normal K
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) := by
    let : IsAbelianGalois K
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
      numberFieldCyclotomicZHatFiniteLayerInCompositum_isAbelianGalois K E
    exact IsGalois.to_normal
  let : IsScalarTower K
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
      (numberFieldCyclotomicZHatCompositum K) := by
    exact IntermediateField.isScalarTower_mid
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
  let C := numberFieldCyclotomicZHatCompositum K
  let T := rationalCyclotomicZHatField
  let P : IntermediateField K C :=
    numberFieldCyclotomicZHatFiniteLayerInCompositum K E
  let : Algebra T C := rationalCyclotomicZHatCompositum_algebra K
  let : IsScalarTower ℚ T C :=
    rationalCyclotomicZHatCompositum_scalarTower K
  let : Algebra E P :=
    rationalCyclotomicZHatFiniteLayerInCompositum_algebra K E
  let : IsScalarTower ℚ E P :=
    rationalCyclotomicZHatFiniteLayerInCompositum_scalarTower K E
  let : IsAbelianGalois K P := by
    change IsAbelianGalois K
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
    exact numberFieldCyclotomicZHatFiniteLayerInCompositum_isAbelianGalois K E
  let : Normal K P := IsGalois.to_normal
  let eEP : E →ₐ[ℚ] P :=
    rationalCyclotomicZHatFiniteLayerInCompositumEmbedding K E
  let iP : P →ₐ[K] C := IntermediateField.val P
  let iT : T →ₐ[ℚ] C := rationalCyclotomicZHatCompositumEmbedding K
  have hEmbedding (z : E) :
      iP (eEP z) = iT (z : T) := by
    apply Subtype.ext
    rfl
  have hL (z : E) :
      ((AlgEquiv.restrictNormalHom E
        (numberFieldCyclotomicZHatCompositumRestriction K σ)) z : T) =
        (numberFieldCyclotomicZHatCompositumRestriction K σ) (z : T) := by
    change
      algebraMap E T
          ((AlgEquiv.restrictNormalHom E
            (numberFieldCyclotomicZHatCompositumRestriction K σ)) z) =
        (numberFieldCyclotomicZHatCompositumRestriction K σ)
          (algebraMap E T z)
    change
      algebraMap E T
          ((AlgEquiv.restrictNormal
            (numberFieldCyclotomicZHatCompositumRestriction K σ) E) z) =
        (numberFieldCyclotomicZHatCompositumRestriction K σ)
          (algebraMap E T z)
    exact AlgEquiv.restrictNormal_commutes
      (numberFieldCyclotomicZHatCompositumRestriction K σ) E z
  have hRaw (z : T) :
      iT (numberFieldCyclotomicZHatCompositumRestriction K σ z) =
        σ (iT z) := by
    change
      algebraMap T C
          (numberFieldCyclotomicZHatCompositumRestriction K σ z) =
        σ (algebraMap T C z)
    change
      algebraMap T C
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ C σ) T) z) =
        (MulSemiringAction.toAlgEquiv ℚ C σ) (algebraMap T C z)
    exact AlgEquiv.restrictNormal_commutes
      (MulSemiringAction.toAlgEquiv ℚ C σ) T z
  have hP (z : P) :
      iP (AlgEquiv.restrictNormalHom P σ z) = σ (iP z) := by
    change
      algebraMap P C (AlgEquiv.restrictNormalHom P σ z) =
        σ (algebraMap P C z)
    change
      algebraMap P C
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv K C σ) P) z) =
        (MulSemiringAction.toAlgEquiv K C σ) (algebraMap P C z)
    exact AlgEquiv.restrictNormal_commutes
      (MulSemiringAction.toAlgEquiv K C σ) P z
  have hQ (z : E) :
      eEP
          (IntermediateField.restrictRestrictAlgEquivMapHom
            ℚ E K P (AlgEquiv.restrictNormalHom P σ) z) =
        (AlgEquiv.restrictNormalHom P σ) (eEP z) := by
    change
      algebraMap E P
          (IntermediateField.restrictRestrictAlgEquivMapHom
            ℚ E K P (AlgEquiv.restrictNormalHom P σ) z) =
        (AlgEquiv.restrictNormalHom P σ) (algebraMap E P z)
    change
      algebraMap E P
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ P
              (AlgEquiv.restrictNormalHom P σ)) E) z) =
        (MulSemiringAction.toAlgEquiv ℚ P
          (AlgEquiv.restrictNormalHom P σ)) (algebraMap E P z)
    exact AlgEquiv.restrictNormal_commutes
      (MulSemiringAction.toAlgEquiv ℚ P
        (AlgEquiv.restrictNormalHom P σ)) E z
  apply AlgEquiv.ext
  intro x
  apply eEP.injective
  apply iP.injective
  calc
    iP (eEP
        (AlgEquiv.restrictNormalHom E
          (numberFieldCyclotomicZHatCompositumRestriction K σ) x)) =
        iT (((AlgEquiv.restrictNormalHom E
          (numberFieldCyclotomicZHatCompositumRestriction K σ) x) : T)) :=
      hEmbedding _
    _ = iT
        (numberFieldCyclotomicZHatCompositumRestriction K σ (x : T)) :=
      congrArg iT (hL x)
    _ = σ (iT (x : T)) := hRaw (x : T)
    _ = σ (iP (eEP x)) := congrArg σ (hEmbedding x).symm
    _ = iP (AlgEquiv.restrictNormalHom P σ (eEP x)) := (hP (eEP x)).symm
    _ = iP (eEP
        (IntermediateField.restrictRestrictAlgEquivMapHom
          ℚ E K P (AlgEquiv.restrictNormalHom P σ) x)) :=
      congrArg iP (hQ x).symm

theorem numberFieldCyclotomicZHatCompositumRestriction_continuous :
    Continuous
      (numberFieldCyclotomicZHatCompositumRestriction K) := by
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def, map_one]
  intro U hU
  rw [krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨M, hMfinite, hMU⟩ := hU
  let : FiniteDimensional ℚ M := hMfinite
  let E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField :=
    { toIntermediateField :=
        IntermediateField.normalClosure
          ℚ M rationalCyclotomicZHatField
      finiteDimensional :=
        normalClosure.is_finiteDimensional
          ℚ M rationalCyclotomicZHatField
      isGalois :=
        IsGalois.normalClosure
          ℚ M rationalCyclotomicZHatField }
  let : Normal ℚ E := E.isGalois.to_normal
  let P :=
    numberFieldCyclotomicZHatFiniteLayerInCompositum K E
  let : IsAbelianGalois K P :=
    numberFieldCyclotomicZHatFiniteLayerInCompositum_isAbelianGalois K E
  let : Normal K P := IsGalois.to_normal
  let : IsScalarTower K P
      (numberFieldCyclotomicZHatCompositum K) :=
    IntermediateField.isScalarTower_mid P
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨P, inferInstance, ?_⟩
  intro σ hσ
  have hfixP :
      AlgEquiv.restrictNormalHom
          P
          σ =
        1 := by
    have hker : σ ∈ (AlgEquiv.restrictNormalHom P).ker := by
      rw [IntermediateField.restrictNormalHom_ker]
      exact hσ
    exact hker
  have hkerE :
      AlgEquiv.restrictNormalHom E
          (numberFieldCyclotomicZHatCompositumRestriction K σ) = 1 := by
    rw [
      restrictNormalHom_numberFieldCyclotomicZHatCompositumRestriction,
      hfixP,
      map_one]
  have hfixE :
      (numberFieldCyclotomicZHatCompositumRestriction K σ) ∈
        (E : IntermediateField ℚ rationalCyclotomicZHatField).fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker]
    exact hkerE
  apply hMU
  exact IntermediateField.fixingSubgroup_antitone
    (IntermediateField.le_normalClosure M) hfixE

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalPrincipalLocalUnit
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open LocalFieldTheory.DiscreteValuationField.Examples.Qp

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

theorem rationalPrimeUnit_heightOneValuation_eq_one
    (x : ℚˣ) (p : Nat.Primes) :
    (RayClass.rationalPrime p).valuation ℚ
        (rationalPrimeUnit x p : ℚ) =
      1 := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    RayClass.rationalPrime p
  have hequiv :=
    Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
  apply hequiv.eq_one_iff_eq_one.mpr
  have hv :
      Rat.HeightOneSpectrum.primesEquiv v = p := by
    simp only [v, RayClass.rationalPrime, Equiv.apply_symm_apply]
  rw [hv]
  change
    (if (rationalPrimeUnit x p : ℚ) = 0 then 0
      else WithZero.exp
        (-padicValRat p.1 (rationalPrimeUnit x p : ℚ))) =
      1
  rw [ite_eq_right (Units.ne_zero _), padicValRat_rationalPrimeUnit]
  rfl

def rationalPrimeUnitValuationSubringUnit
    (x : ℚˣ) (p : Nat.Primes) :
    (padicLocalField p.1).valuationSubringˣ :=
  Units.map
      (padicIntEquivValuationSubring
        p.1).toMonoidHom
    (padicIntUnitOfRat p
      (rationalPrimeUnit x p : ℚ)
      (Units.ne_zero _)
      (padicValRat_rationalPrimeUnit x p))

@[simp]
theorem rationalPrimeUnitValuationSubringUnit_coe
    (x : ℚˣ) (p : Nat.Primes) :
    ((rationalPrimeUnitValuationSubringUnit x p :
        (padicLocalField p.1).valuationSubring) :
      ℚ_[p.1]) =
        ((rationalPrimeUnit x p : ℚ) : ℚ_[p.1]) := by
  change
    ((padicIntEquivValuationSubring p.1
        (padicIntUnitOfRat p
          (rationalPrimeUnit x p : ℚ)
          (Units.ne_zero _)
          (padicValRat_rationalPrimeUnit x p)) :
        (padicLocalField p.1).valuationSubring) :
      ℚ_[p.1]) =
        ((rationalPrimeUnit x p : ℚ) : ℚ_[p.1])
  rw [
    padicIntEquivValuationSubring_coe,
    padicIntUnitOfRat_coe]

theorem standardLubinTateUnitFactorFieldUnit_rationalPrimeUnit
    (x : ℚˣ) (p : Nat.Primes) :
    LubinTate.standardLubinTateUnitFactorFieldUnit
        (padicLocalField p.1)
        (rationalPrimeUnitValuationSubringUnit x p) =
      Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom
        (rationalPrimeUnit x p) := by
  apply Units.ext
  change
    ((rationalPrimeUnitValuationSubringUnit x p :
        (padicLocalField p.1).valuationSubring) :
      ℚ_[p.1]) =
        algebraMap ℚ ℚ_[p.1] (rationalPrimeUnit x p : ℚ)
  exact rationalPrimeUnitValuationSubringUnit_coe x p

theorem standardLubinTateBaseUniformizerUnit_eq_rationalPrimeGenerator
    (p : Nat.Primes) :
    LubinTate.standardLubinTateBaseUniformizerUnit
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1) =
      Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom
        (Units.mk0 (p.1 : ℚ) (by
          exact_mod_cast p.2.ne_zero)) := by
  apply Units.ext
  change
    ((padicIntEquivValuationSubring
        p.1 (p.1 : ℤ_[p.1]) :
      (padicLocalField p.1).valuationSubring) :
        ℚ_[p.1]) =
      algebraMap ℚ ℚ_[p.1] (p.1 : ℚ)
  rw [padicIntEquivValuationSubring_coe]
  simp

theorem rationalPrimeUnit_mul_primeGenerator_zpow
    (x : ℚˣ) (p : Nat.Primes) :
    rationalPrimeUnit x p *
        (Units.mk0 (p.1 : ℚ) (by
          exact_mod_cast p.2.ne_zero)) ^
          padicValRat p.1 (x : ℚ) =
      x := by
  rw [rationalPrimeUnit]
  calc
    ((Units.mk0 (p.1 : ℚ) (by
          exact_mod_cast p.2.ne_zero)) ^
        (-padicValRat p.1 (x : ℚ)) * x) *
          (Units.mk0 (p.1 : ℚ) (by
            exact_mod_cast p.2.ne_zero)) ^
            padicValRat p.1 (x : ℚ) =
        x * ((Units.mk0 (p.1 : ℚ) (by
              exact_mod_cast p.2.ne_zero)) ^
            (-padicValRat p.1 (x : ℚ)) *
          (Units.mk0 (p.1 : ℚ) (by
              exact_mod_cast p.2.ne_zero)) ^
            padicValRat p.1 (x : ℚ)) := by
      ac_rfl
    _ = x := by
      rw [← zpow_add]
      simp

theorem rationalPadicFieldUnit_eq_unitFactor_mul_baseUniformizer_zpow
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x =
      LubinTate.standardLubinTateUnitFactorFieldUnit
          (padicLocalField p.1)
          (rationalPrimeUnitValuationSubringUnit x p) *
        LubinTate.standardLubinTateBaseUniformizerUnit
            (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
              p.1) ^
          padicValRat p.1 (x : ℚ) := by
  rw [
    standardLubinTateUnitFactorFieldUnit_rationalPrimeUnit,
    standardLubinTateBaseUniformizerUnit_eq_rationalPrimeGenerator,
    ← map_zpow,
    ← map_mul,
    rationalPrimeUnit_mul_primeGenerator_zpow]

theorem rationalPadicFieldUnit_uniformizerValueExponent
    (x : ℚˣ) (p : Nat.Primes) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent
        (padicLocalField p.1).toCompleteDVF)
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1)
        (Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x) =
      padicValRat p.1 (x : ℚ) := by
  let F := padicLocalField p.1
  let hπ :=
    LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
      p.1
  let X : ℚ_[p.1]ˣ :=
    Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x
  let u : F.valuationSubringˣ :=
    rationalPrimeUnitValuationSubringUnit x p
  let ϖ : ℚ_[p.1]ˣ :=
    LubinTate.standardLubinTateBaseUniformizerUnit hπ
  let V :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer
      F.toCompleteDVF) hπ
  have hfactor :
      X =
        LubinTate.standardLubinTateUnitFactorFieldUnit F u *
          ϖ ^ padicValRat p.1 (x : ℚ) := by
    simpa only [F, hπ, X, u, ϖ] using
      rationalPadicFieldUnit_eq_unitFactor_mul_baseUniformizer_zpow
        x p
  have huMem :
      LubinTate.standardLubinTateUnitFactorFieldUnit F u ∈
        F.valuation.valuationSubring.unitGroup := by
    simpa only [
      LubinTate.standardLubinTateUnitFactorFieldUnit] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits_mem_unitGroup
        F.toCompleteDVF u)
  have hzero :
      V.zeroSubgroup =
        F.valuation.valuationSubring.unitGroup := by
    simpa only [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup
        F.toCompleteDVF hπ)
  have huZero :
      V.val
          (LubinTate.standardLubinTateUnitFactorFieldUnit F u) =
        0 := by
    apply (V.mem_zeroSubgroup_iff _).1
    rw [hzero]
    exact huMem
  have hϖeq :
      ϖ =
        Units.mk0
          ((padicIntEquivValuationSubring
              p.1 (p.1 : ℤ_[p.1]) :
            (padicLocalField p.1).valuationSubring) :
            ℚ_[p.1])
          hπ.ne_zero := by
    apply Units.ext
    change
      (ϖ : ℚ_[p.1]) =
        ((padicIntEquivValuationSubring
            p.1 (p.1 : ℤ_[p.1]) :
          (padicLocalField p.1).valuationSubring) :
          ℚ_[p.1])
    simpa only [ϖ] using
      LubinTate.standardLubinTateBaseUniformizerUnit_coe hπ
  have hϖ : V.IsUniformizer ϖ := by
    rw [hϖeq]
    simpa only [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer
        F.toCompleteDVF hπ)
  change V.val X = padicValRat p.1 (x : ℚ)
  rw [
    hfactor,
    V.val_mul,
    V.val_uniformizer_zpow hϖ,
    huZero,
    zero_add]

theorem rationalPadicFieldUnit_uniformizerUnitPart
    (x : ℚˣ) (p : Nat.Primes) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitUniformizerUnitPart
        (padicLocalField p.1).toCompleteDVF
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1)
        (Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x) =
      rationalPrimeUnitValuationSubringUnit x p := by
  let F := padicLocalField p.1
  let hπ :=
    LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
      p.1
  let X : ℚ_[p.1]ˣ :=
    Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x
  let u : F.valuationSubringˣ :=
    rationalPrimeUnitValuationSubringUnit x p
  let ϖ : ℚ_[p.1]ˣ :=
    LubinTate.standardLubinTateBaseUniformizerUnit hπ
  apply
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom_injective
  refine
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom_fieldUnitUniformizerUnitPart
      F.toCompleteDVF hπ X).trans ?_
  change
    X * ϖ ^
        (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent
          F.toCompleteDVF) hπ X)) =
      LubinTate.standardLubinTateUnitFactorFieldUnit F u
  rw [
    show
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent
          F.toCompleteDVF) hπ X =
        padicValRat p.1 (x : ℚ) by
        simpa only [F, hπ, X] using
          rationalPadicFieldUnit_uniformizerValueExponent x p,
    show
      X =
        LubinTate.standardLubinTateUnitFactorFieldUnit F u *
          ϖ ^ padicValRat p.1 (x : ℚ) by
        simpa only [F, hπ, X, u, ϖ] using
          rationalPadicFieldUnit_eq_unitFactor_mul_baseUniformizer_zpow
            x p]
  rw [mul_assoc, ← zpow_add]
  simp

noncomputable local instance (priority := 2000) rationalPrincipalAdicAlgebra
    (v : HeightOneSpectrum (𝓞 ℚ)) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

theorem padicCompletionEquiv_principalFiniteComponent_rationalPrimeUnit
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ
            (rationalPrimeUnit x p))) =
      Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom
        (rationalPrimeUnit x p) := by
  apply Units.ext
  change
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm
        (((IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ
            (rationalPrimeUnit x p)) :
              ((RayClass.rationalPrime p).adicCompletion ℚ)ˣ) :
            (RayClass.rationalPrime p).adicCompletion ℚ)) =
      algebraMap ℚ ℚ_[p.1] (rationalPrimeUnit x p : ℚ)
  rw [IdeleGroup.finiteComponent_principalIdele]
  exact
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.commutes
      (rationalPrimeUnit x p : ℚ)

theorem padicCompletionEquiv_principalFiniteComponent
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ x)) =
      Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x := by
  apply Units.ext
  change
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm
        (((IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ x) :
              ((RayClass.rationalPrime p).adicCompletion ℚ)ˣ) :
            (RayClass.rationalPrime p).adicCompletion ℚ)) =
      algebraMap ℚ ℚ_[p.1] (x : ℚ)
  rw [IdeleGroup.finiteComponent_principalIdele]
  exact
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.commutes
      (x : ℚ)

theorem padicCompletionEquiv_principalFiniteComponent_factorization
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ x)) =
      LubinTate.standardLubinTateUnitFactorFieldUnit
          (padicLocalField p.1)
          (rationalPrimeUnitValuationSubringUnit x p) *
        LubinTate.standardLubinTateBaseUniformizerUnit
            (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
              p.1) ^
          padicValRat p.1 (x : ℚ) := by
  rw [
    padicCompletionEquiv_principalFiniteComponent,
    rationalPadicFieldUnit_eq_unitFactor_mul_baseUniformizer_zpow]

theorem
    padicCompletionEquiv_principalFiniteComponent_uniformizerUnitPart
    (x : ℚˣ) (p : Nat.Primes) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitUniformizerUnitPart
        (padicLocalField p.1).toCompleteDVF
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1)
        (Units.map
          (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
          (IdeleGroup.finiteComponent
            (RayClass.rationalPrime p)
            (IdeleGroup.principalIdele ℚ x))) =
      rationalPrimeUnitValuationSubringUnit x p := by
  rw [padicCompletionEquiv_principalFiniteComponent]
  exact rationalPadicFieldUnit_uniformizerUnitPart x p

theorem
    padicCompletionEquiv_principalFiniteComponent_rationalPrimeGenerator
    (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ
            (Units.mk0 (p.1 : ℚ) (by
              exact_mod_cast p.2.ne_zero)))) =
      LubinTate.standardLubinTateBaseUniformizerUnit
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1) := by
  rw [
    padicCompletionEquiv_principalFiniteComponent,
    standardLubinTateBaseUniformizerUnit_eq_rationalPrimeGenerator]

theorem
    padicCompletionEquiv_principalFiniteComponent_eq_lubinTateUnitFactor
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ
            (rationalPrimeUnit x p))) =
      LubinTate.standardLubinTateUnitFactorFieldUnit
        (padicLocalField p.1)
        (rationalPrimeUnitValuationSubringUnit x p) := by
  rw [
    padicCompletionEquiv_principalFiniteComponent_rationalPrimeUnit,
    standardLubinTateUnitFactorFieldUnit_rationalPrimeUnit]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicFinitePlace
section
open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (q : Nat.Primes) : Fact q.1.Prime :=
  ⟨q.2⟩

theorem rationalPrime_liesOver_integerSpan
    (q : Nat.Primes) :
    (RayClass.rationalPrime q).asIdeal.LiesOver
      (Ideal.span {(q.1 : ℤ)}) := by
  constructor
  change
    Ideal.span {(q.1 : ℤ)} =
      (RayClass.rationalPrime q).asIdeal.comap
        (algebraMap ℤ (𝓞 ℚ))
  rw [← RayClass.natGenerator_rationalPrime q,
    Rat.HeightOneSpectrum.span_natGenerator]
  have hAlgebraMap :
      (algebraMap ℤ (𝓞 ℚ)) =
        (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom :=
    Subsingleton.elim _ _
  rw [hAlgebraMap]
  exact Ideal.map_comap_of_equiv _

theorem rationalCyclotomicLevel_isUnramifiedAt_chosenFinitePlaceCentre
    (m : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (m : ℕ)) :
    Algebra.IsUnramifiedAt (𝓞 ℚ)
      (finitePlaceExtensionCentre
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel m)
        (RayClass.rationalPrime q)
        (chosenFinitePlaceExtension
          (L := KummerTheory.rationalCyclotomicLevel m)
          (RayClass.rationalPrime q))).asIdeal := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    RayClass.rationalPrime q
  let L :=
    KummerTheory.rationalCyclotomicLevel m
  let W :=
    finitePlaceExtensionCentre
      (K := ℚ) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)
  change Algebra.IsUnramifiedAt (𝓞 ℚ) W.asIdeal
  let hWv : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := ℚ) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)
  let hvq :
      v.asIdeal.LiesOver (Ideal.span {(q.1 : ℤ)}) := by
    dsimp only [v]
    exact rationalPrime_liesOver_integerSpan q
  let hWq :
      W.asIdeal.LiesOver (Ideal.span {(q.1 : ℤ)}) :=
    Ideal.LiesOver.trans W.asIdeal v.asIdeal
      (Ideal.span {(q.1 : ℤ)})
  have hAbsolute :
      W.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd
      q.1 L W.asIdeal hq
  have hTower :
      W.asIdeal.ramificationIdx ℤ =
        v.asIdeal.ramificationIdx ℤ *
          W.asIdeal.ramificationIdx (𝓞 ℚ) :=
    Ideal.ramificationIdx_tower
      (R := ℤ) v.asIdeal W.asIdeal
  have hRelative :
      W.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    Nat.eq_one_of_mul_eq_one_left
      (hTower.symm.trans hAbsolute)
  exact Ideal.ramificationIdx_eq_one_iff.mp hRelative

theorem rationalCyclotomicLevel_chosenFinitePlaceIsUnramified
    (m : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (m : ℕ)) :
    ChosenFinitePlaceIsUnramified
      (K := ℚ)
      (L := KummerTheory.rationalCyclotomicLevel m)
      (RayClass.rationalPrime q) := by
  apply chosenFinitePlaceIsUnramified_of_isUnramifiedAt
  exact
    rationalCyclotomicLevel_isUnramifiedAt_chosenFinitePlaceCentre
      m q hq

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.ArchimedeanPowerIndex
section
open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

def ideleClassPowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleClassGroup K) :=
  (idelePowerLocalUnitSubgroup (K := K) n S T).map
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))

theorem mem_ideleClassPowerLocalUnitSubgroup_iff
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (c : IdeleClassGroup K) :
    c ∈ ideleClassPowerLocalUnitSubgroup (K := K) n S T ↔
      ∃ a : IdeleGroup K,
        a ∈ idelePowerLocalUnitSubgroup (K := K) n S T ∧
          QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a = c := by
  rfl

abbrev IdeleClassPowerLocalUnitQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :=
  IdeleClassGroup K ⧸
    ideleClassPowerLocalUnitSubgroup (K := K) n S T

omit [NumberField K] in

theorem nthPowerSubgroup_le_infinitePositiveSubgroup
    (n : ℕ+)
    (w : InfinitePlace K)
    (harch : Even (n : ℕ) ∨ ¬ w.IsReal) :
    (powMonoidHom (n : ℕ) :
        w.Completionˣ →* w.Completionˣ).range ≤
      RayClass.infinitePositiveSubgroup w := by
  intro x hx
  obtain ⟨y, hy⟩ :=
    (MonoidHom.mem_range
      (G := w.Completionˣ)).mp hx
  rw [powMonoidHom_apply] at hy
  subst x
  rw [RayClass.mem_infinitePositiveSubgroup_iff]
  intro hw
  rcases harch with hnEven | hwNotReal
  · rcases hnEven with ⟨m, hm⟩
    let emb :=
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
    have hyne : emb (y : w.Completion) ≠ 0 := by
      intro hzero
      apply y.ne_zero
      apply emb.injective
      simp at hzero
    change 0 < emb (((y ^ (n : ℕ) : w.Completionˣ) : w.Completion))
    rw [Units.val_pow_eq_pow_val, map_pow, hm, pow_add, ← pow_two]
    exact sq_pos_of_ne_zero (pow_ne_zero m hyne)
  · exact False.elim (hwNotReal hw)

def realInfinitePlaceSignHom
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    w.Completionˣ →* SignTypeˣ :=
  (Units.map
      (signHom : ℝ →*₀ SignType).toMonoidHom).comp
    (Units.mapEquiv
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
        hw).toMulEquiv).toMonoidHom

omit [NumberField K] in

theorem realInfinitePlaceSignHom_ker
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    (realInfinitePlaceSignHom w hw).ker =
      RayClass.infinitePositiveSubgroup w := by
  ext x
  change
    realInfinitePlaceSignHom w hw x = 1 ↔
      x ∈ RayClass.infinitePositiveSubgroup w
  rw [RayClass.mem_infinitePositiveSubgroup_iff]
  constructor
  · intro hx hw'
    have hxval := congrArg Units.val hx
    have hxsign :
        SignType.sign
          (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
            hw (x : w.Completion)) =
          1 := by
      simpa [realInfinitePlaceSignHom] using hxval
    have hproof : hw' = hw := Subsingleton.elim _ _
    subst hproof
    exact sign_eq_one_iff.mp hxsign
  · intro hx
    have hxsign :
        SignType.sign
            (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hw (x : w.Completion)) =
          1 :=
      sign_eq_one_iff.mpr (hx hw)
    apply Units.ext
    simpa [realInfinitePlaceSignHom] using hxsign

omit [NumberField K] in

theorem realInfinitePlaceSignHom_surjective
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    Function.Surjective (realInfinitePlaceSignHom w hw) := by
  let eu : w.Completionˣ ≃* ℝˣ :=
    Units.mapEquiv
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
        hw).toMulEquiv
  intro s
  cases hs : (s : SignType) with
  | zero =>
      exact False.elim (s.ne_zero hs)
  | neg =>
      refine ⟨eu.symm (-1), ?_⟩
      apply Units.ext
      simp [realInfinitePlaceSignHom, eu, hs]
  | pos =>
      refine ⟨eu.symm 1, ?_⟩
      apply Units.ext
      simp [realInfinitePlaceSignHom, eu, hs]

noncomputable def realInfinitePositiveQuotientEquivSign
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    w.Completionˣ ⧸ RayClass.infinitePositiveSubgroup w ≃*
      SignTypeˣ := by
  rw [← realInfinitePlaceSignHom_ker w hw]
  exact
    QuotientGroup.quotientKerEquivOfSurjective
      (realInfinitePlaceSignHom w hw)
      (realInfinitePlaceSignHom_surjective w hw)

omit [NumberField K] in

theorem card_realInfinitePositiveQuotient
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    Nat.card
        (w.Completionˣ ⧸
          RayClass.infinitePositiveSubgroup w) =
      2 := by
  calc
    Nat.card
        (w.Completionˣ ⧸
          RayClass.infinitePositiveSubgroup w) =
        Nat.card SignTypeˣ :=
      Nat.card_congr
        (realInfinitePositiveQuotientEquivSign w hw).toEquiv
    _ = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide

omit [NumberField K] in

theorem nthPowerSubgroup_eq_infinitePositiveSubgroup
    (n : ℕ+)
    (w : InfinitePlace K)
    (harch : Even (n : ℕ) ∨ ¬ w.IsReal) :
    (powMonoidHom (n : ℕ) :
        w.Completionˣ →* w.Completionˣ).range =
      RayClass.infinitePositiveSubgroup w := by
  apply le_antisymm
  · exact
      nthPowerSubgroup_le_infinitePositiveSubgroup
        n w harch
  · intro x hx
    obtain ⟨y, hy⟩ :=
      exists_infinitePositiveSubgroup_nthRoot
        w (n : ℕ) n.pos x hx
    exact
      (MonoidHom.mem_range
        (G := w.Completionˣ)).mpr ⟨y, by
          rw [powMonoidHom_apply]
          exact hy⟩

omit [NumberField K] in

theorem nthPowerSubgroup_eq_top_of_real_odd
    (n : ℕ+)
    (w : InfinitePlace K)
    (hw : w.IsReal)
    (hn : Odd (n : ℕ)) :
    (powMonoidHom (n : ℕ) :
        w.Completionˣ →* w.Completionˣ).range =
      ⊤ := by
  apply top_unique
  intro x hx
  apply
    (MonoidHom.mem_range
      (G := w.Completionˣ)).mpr
  let emb :=
    NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
  have hx0 : emb (x : w.Completion) ≠ 0 := by
    intro hzero
    apply x.ne_zero
    simp at hzero
  by_cases hxpos : 0 < emb (x : w.Completion)
  · have hxPositive :
        x ∈ RayClass.infinitePositiveSubgroup w := by
      rw [RayClass.mem_infinitePositiveSubgroup_iff]
      intro hw'
      have hproof : hw' = hw := Subsingleton.elim _ _
      subst hproof
      exact hxpos
    obtain ⟨y, hy⟩ :=
      exists_infinitePositiveSubgroup_nthRoot
        w (n : ℕ) n.pos x hxPositive
    exact ⟨y, by
      rw [powMonoidHom_apply]
      exact hy⟩
  · have hxneg : emb (x : w.Completion) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hxpos) hx0
    have hnegPositive :
        -x ∈ RayClass.infinitePositiveSubgroup w := by
      rw [RayClass.mem_infinitePositiveSubgroup_iff]
      intro hw'
      have hproof : hw' = hw := Subsingleton.elim _ _
      subst hproof
      change 0 < emb ((-x : w.Completionˣ) : w.Completion)
      simp [hxneg]
    obtain ⟨y, hy⟩ :=
      exists_infinitePositiveSubgroup_nthRoot
        w (n : ℕ) n.pos (-x) hnegPositive
    refine ⟨-y, ?_⟩
    rw [powMonoidHom_apply, hn.neg_pow, hy]
    simp

omit [NumberField K] in

theorem card_infinitePlace_nthPowerQuotient
    (n : ℕ+)
    (w : InfinitePlace K) :
    Nat.card
        (w.Completionˣ ⧸
          (powMonoidHom (n : ℕ) :
            w.Completionˣ →* w.Completionˣ).range) =
      if w.IsReal ∧ Even (n : ℕ) then 2 else 1 := by
  classical
  by_cases hw : w.IsReal
  · by_cases hn : Even (n : ℕ)
    · rw [
        nthPowerSubgroup_eq_infinitePositiveSubgroup
          n w (Or.inl hn)]
      simpa [hw, hn] using
        card_realInfinitePositiveQuotient w hw
    · have hodd : Odd (n : ℕ) :=
        (Nat.even_or_odd (n : ℕ)).resolve_left hn
      rw [nthPowerSubgroup_eq_top_of_real_odd n w hw hodd]
      let :
          Subsingleton
            (w.Completionˣ ⧸ (⊤ : Subgroup w.Completionˣ)) :=
        QuotientGroup.subsingleton_quotient_top
      simp [hw, hn]
  · have hpower :
        (powMonoidHom (n : ℕ) :
            w.Completionˣ →* w.Completionˣ).range =
          RayClass.infinitePositiveSubgroup w :=
      nthPowerSubgroup_eq_infinitePositiveSubgroup
        n w (Or.inr hw)
    have hpositive :
        RayClass.infinitePositiveSubgroup w = ⊤ := by
      ext x
      simp [RayClass.mem_infinitePositiveSubgroup_iff, hw]
    rw [hpower, hpositive]
    let :
        Subsingleton
          (w.Completionˣ ⧸ (⊤ : Subgroup w.Completionˣ)) :=
      QuotientGroup.subsingleton_quotient_top
    simp [hw]

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.ArchimedeanNorm
section
open scoped BigOperators NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

private theorem nnnormUnitHom_map_ringEquiv_of_isometry
    {F E : Type*}
    [NormedField F] [NormedField E]
    (e : F ≃+* E) (he : Isometry e) (x : Fˣ) :
    nnnormUnitHom E
        (Units.mapEquiv e.toMulEquiv x) =
      nnnormUnitHom F x := by
  apply Units.ext
  apply NNReal.eq
  exact
    he.norm_map_of_map_zero (map_zero e) (x : F)

private theorem nnnormUnitHom_real_normUnits_complex
    (x : ℂˣ) :
    nnnormUnitHom ℝ
        (LocalFieldTheory.normUnits ℝ ℂ x) =
      nnnormUnitHom ℂ x ^ 2 := by
  apply Units.ext
  apply NNReal.eq
  change ‖Algebra.norm ℝ (x : ℂ)‖ =
    ‖(x : ℂ)‖ ^ 2
  rw [Algebra.norm_complex_apply, Real.norm_eq_abs,
    abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq]

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in

private theorem nnnormUnitHom_normUnits_infinitePlace
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    (hW : W ∈ v₀.placesOver L)
    (x : W.Completionˣ) :
    letI : W.1.LiesOver v₀.1 := hW
    nnnormUnitHom v₀.Completion
        (LocalFieldTheory.normUnits
          v₀.Completion W.Completion x) ^ v₀.mult =
      nnnormUnitHom W.Completion x ^ W.mult := by
  let : W.1.LiesOver v₀.1 := hW
  rcases v₀.isReal_or_isComplex with hvReal | hvComplex
  · rcases W.isReal_or_isComplex with hWReal | hWComplex
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hWReal
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℝ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        change
          InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hvReal z =
            InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hWReal ((algebraMap v₀.Completion W.Completion) z)
        apply Complex.ofReal_injective
        simpa only [
          InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply] using
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W (v := v₀)).symm
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase eExtension
          hCompatible x
      rw [InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.mult_isReal ⟨W, hWReal⟩,
        pow_one, pow_one]
      calc
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
            nnnormUnitHom ℝ
              (Units.mapEquiv eBase.toMulEquiv
                (LocalFieldTheory.normUnits
                  v₀.Completion W.Completion x)) := by
          symm
          exact
            nnnormUnitHom_map_ringEquiv_of_isometry
              eBase
              (InfinitePlace.Completion.isometryEquivRealOfIsReal
                hvReal).isometry _
        _ =
            nnnormUnitHom ℝ
              (LocalFieldTheory.normUnits ℝ ℝ
                (Units.mapEquiv eExtension.toMulEquiv x)) := by
          rw [hNorm]
        _ =
            nnnormUnitHom ℝ
              (Units.mapEquiv eExtension.toMulEquiv x) := by
          simp [LocalFieldTheory.normUnits]
        _ = nnnormUnitHom W.Completion x :=
          nnnormUnitHom_map_ringEquiv_of_isometry
            eExtension
            (InfinitePlace.Completion.isometryEquivRealOfIsReal
              hWReal).isometry x
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        simp [eBase, eExtension]
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase eExtension
          hCompatible x
      rw [InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
        pow_one]
      calc
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
            nnnormUnitHom ℝ
              (Units.mapEquiv eBase.toMulEquiv
                (LocalFieldTheory.normUnits
                  v₀.Completion W.Completion x)) := by
          symm
          exact
            nnnormUnitHom_map_ringEquiv_of_isometry
              eBase
              (InfinitePlace.Completion.isometryEquivRealOfIsReal
                hvReal).isometry _
        _ =
            nnnormUnitHom ℝ
              (LocalFieldTheory.normUnits ℝ ℂ
                (Units.mapEquiv eExtension.toMulEquiv x)) := by
          rw [hNorm]
        _ =
            nnnormUnitHom ℂ
                (Units.mapEquiv eExtension.toMulEquiv x) ^ 2 :=
          nnnormUnitHom_real_normUnits_complex
            (Units.mapEquiv eExtension.toMulEquiv x)
        _ = nnnormUnitHom W.Completion x ^ 2 := by
          rw [nnnormUnitHom_map_ringEquiv_of_isometry
            eExtension
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
              hWComplex).isometry]
  · have hWComplex :
        W.IsComplex :=
      InfinitePlace.LiesOver.isComplex_of_isComplex_under
        W hvComplex
    let eBase :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hvComplex
    have hCore
        (eExtension : W.Completion ≃+* ℂ)
        (hCompatible :
          RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion))
        (hExtensionIsometry : Isometry eExtension) :
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
          nnnormUnitHom W.Completion x := by
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase eExtension
          hCompatible x
      calc
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
            nnnormUnitHom ℂ
              (Units.mapEquiv eBase.toMulEquiv
                (LocalFieldTheory.normUnits
                  v₀.Completion W.Completion x)) := by
          symm
          exact
            nnnormUnitHom_map_ringEquiv_of_isometry
              eBase
              (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
                hvComplex).isometry _
        _ =
            nnnormUnitHom ℂ
              (LocalFieldTheory.normUnits ℂ ℂ
                (Units.mapEquiv eExtension.toMulEquiv x)) := by
          rw [hNorm]
        _ =
            nnnormUnitHom ℂ
              (Units.mapEquiv eExtension.toMulEquiv x) := by
          simp [LocalFieldTheory.normUnits]
        _ = nnnormUnitHom W.Completion x :=
          nnnormUnitHom_map_ringEquiv_of_isometry
            eExtension hExtensionIsometry x
    rw [InfinitePlace.mult_isComplex ⟨v₀, hvComplex⟩,
      InfinitePlace.mult_isComplex ⟨W, hWComplex⟩]
    congr 1
    rcases
        InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq
          W v₀ with hEmbedding | hConjugate
    · let eExtension :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
      let :
          NumberField.ComplexEmbedding.LiesOver W.embedding v₀.embedding :=
        ⟨hEmbedding⟩
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.Completion.liesOver_extensionEmbedding W v₀
      have hCompatible :
          RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        change
          InfinitePlace.Completion.extensionEmbedding v₀ z =
            InfinitePlace.Completion.extensionEmbedding W
              ((algebraMap v₀.Completion W.Completion) z)
        exact
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W (v := v₀)).symm
      exact
        hCore eExtension hCompatible
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
            hWComplex).isometry
    · let eExtension :=
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex).trans
          (starRingAut (R := ℂ))
      let :
          NumberField.ComplexEmbedding.LiesOver
            (ComplexEmbedding.conjugate W.embedding) v₀.embedding :=
        ⟨hConjugate⟩
      let :
          NumberField.ComplexEmbedding.LiesOver
            (ComplexEmbedding.conjugate
              (InfinitePlace.Completion.extensionEmbedding W))
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.Completion.liesOver_conjugate_extensionEmbedding W v₀
      have hCompatible :
          RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        simp [eBase, eExtension, ← ComplexEmbedding.conjugate_coe_eq]
      have hExtensionIsometry : Isometry eExtension := by
        intro y z
        change
          edist (star (InfinitePlace.Completion.extensionEmbedding W y))
              (star (InfinitePlace.Completion.extensionEmbedding W z)) =
            edist y z
        calc
          edist (star (InfinitePlace.Completion.extensionEmbedding W y))
              (star (InfinitePlace.Completion.extensionEmbedding W z)) =
              edist (InfinitePlace.Completion.extensionEmbedding W y)
                (InfinitePlace.Completion.extensionEmbedding W z) :=
            star_isometry.edist_eq _ _
          _ = edist y z :=
            (InfinitePlace.Completion.isometry_extensionEmbedding W).edist_eq _ _
      exact hCore eExtension hCompatible hExtensionIsometry

theorem archimedeanNorm_norm
    (a : IdeleGroup L) :
    InfiniteIdeleGroup.archimedeanNorm
        (norm K L a).1 =
      InfiniteIdeleGroup.archimedeanNorm a.1 := by
  classical
  let : ∀ (v₀ : InfinitePlace K)
      (W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v₀}),
      W.1.1.LiesOver v₀.1 :=
    fun v₀ W =>
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let : ∀ (v₀ : InfinitePlace K)
      (W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v₀}),
      Algebra v₀.Completion W.1.Completion :=
    fun v₀ W =>
      (NumberField.LiesOver.instAlgebraCompletion v₀ W.1)
  rw [InfiniteIdeleGroup.archimedeanNorm_apply,
    InfiniteIdeleGroup.archimedeanNorm_apply]
  change
    (∏ v₀ : InfinitePlace K,
        nnnormUnitHom v₀.Completion
          (infiniteComponent v₀ (norm K L a)) ^ v₀.mult) =
      ∏ W : InfinitePlace L,
        nnnormUnitHom W.Completion
          (infiniteComponent W a) ^ W.mult
  calc
    (∏ v₀ : InfinitePlace K,
        nnnormUnitHom v₀.Completion
          (infiniteComponent v₀ (norm K L a)) ^ v₀.mult) =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom v₀.Completion
                (LocalFieldTheory.normUnits
                  v₀.Completion W.1.Completion
                  (infiniteComponent W.1 a)) ^ v₀.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [infiniteComponent_norm_eq_prod]
      let vK := v₀.1
      let hvK : vK.IsNontrivial := v₀.isNontrivial
      let :=
        AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
          (K := K) (L := L) vK hvK
      let eAbove :=
        infinitePlaceAboveEquivExtension (K := K) (L := L) v₀
      have hUniv :
          @Finset.univ
              {W : InfinitePlace L //
                infinitePlaceBelow (K := K) W = v₀}
              (Fintype.ofEquiv
                (AlgebraicNumberTheory.Valuations.AbsoluteValueExtension vK L)
                eAbove.symm) =
            @Finset.univ
              {W : InfinitePlace L //
                infinitePlaceBelow (K := K) W = v₀}
              (Subtype.fintype fun W =>
                infinitePlaceBelow (K := K) W = v₀) := by
        ext W
        simp
      rw [hUniv]
      rw [map_prod, Finset.prod_pow]
    _ =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom W.1.Completion
                (infiniteComponent W.1 a) ^ W.1.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      apply Finset.prod_congr rfl
      intro W _
      exact
        nnnormUnitHom_normUnits_infinitePlace
          (K := K) (L := L) v₀ W.1
          ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
          (infiniteComponent W.1 a)
    _ =
        ∏ W : InfinitePlace L,
          nnnormUnitHom W.Completion
            (infiniteComponent W a) ^ W.mult := by
      exact
        Fintype.prod_fiberwise
          (infinitePlaceBelow (K := K))
          (fun W : InfinitePlace L =>
            nnnormUnitHom W.Completion
              (infiniteComponent W a) ^ W.mult)

theorem absoluteNorm_norm
    (a : IdeleGroup L) :
    absoluteNorm (norm K L a) =
      absoluteNorm a := by
  rw [absoluteNorm_apply, absoluteNorm_apply,
    finiteAbsoluteNorm_norm, archimedeanNorm_norm]

end IdeleGroup

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.Conductor
section
open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

def IsDefiningModulus
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K) : Prop :=
  m.congruenceSubgroup ≤ H

abbrev ConductorialSubgroup
    (K : Type*) [Field K] [NumberField K] :=
  {H : Subgroup (IdeleClassGroup K) //
    ∃ m : RayClass.Modulus K, IsDefiningModulus H m}

theorem exists_definingFiniteExponent
    (H : Subgroup (IdeleClassGroup K))
    (h : ∃ m, IsDefiningModulus H m)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ n : ℕ, ∃ m : RayClass.Modulus K,
      IsDefiningModulus H m ∧ m.finitePart v = n := by
  let m := Classical.choose h
  exact ⟨m.finitePart v, m, Classical.choose_spec h, rfl⟩

namespace ConductorialSubgroup

noncomputable def chosenDefiningModulus
    (H : ConductorialSubgroup K) :
    RayClass.Modulus K :=
  Classical.choose H.2

theorem chosenDefiningModulus_spec
    (H : ConductorialSubgroup K) :
    IsDefiningModulus H.1 H.chosenDefiningModulus :=
  Classical.choose_spec H.2

noncomputable def narrowFiniteConductorBoundingModulus
    (H : ConductorialSubgroup K) :
    RayClass.FiniteModulus K :=
  H.chosenDefiningModulus.finitePart

theorem narrowFiniteConductorBoundingModulus_spec
    (H : ConductorialSubgroup K) :
    ∃ m : RayClass.Modulus K,
      IsDefiningModulus H.1 m ∧
        m.finitePart = H.narrowFiniteConductorBoundingModulus :=
  ⟨H.chosenDefiningModulus, H.chosenDefiningModulus_spec, rfl⟩

noncomputable def narrowFiniteConductorExponent
  (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.find (exists_definingFiniteExponent H.1 H.2 v)

theorem narrowFiniteConductorExponent_spec
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ m : RayClass.Modulus K,
      IsDefiningModulus H.1 m ∧
        m.finitePart v = H.narrowFiniteConductorExponent v :=
  Nat.find_spec (exists_definingFiniteExponent H.1 H.2 v)

theorem narrowFiniteConductorExponent_le
    (H : ConductorialSubgroup K)
    {m : RayClass.Modulus K}
    (hm : IsDefiningModulus H.1 m)
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductorExponent v ≤ m.finitePart v := by
  exact Nat.find_min'
    (exists_definingFiniteExponent H.1 H.2 v)
    ⟨m, hm, rfl⟩

noncomputable def narrowFiniteConductor
    (H : ConductorialSubgroup K) :
    RayClass.FiniteModulus K where
  toFun := H.narrowFiniteConductorExponent
  support :=
    H.narrowFiniteConductorBoundingModulus.support.filter
      (fun v => H.narrowFiniteConductorExponent v ≠ 0)
  mem_support_toFun := by
    intro v
    simp only [Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · exact fun hv => hv.2
    · intro hv
      refine ⟨?_, hv⟩
      intro hbound
      have hle :
          H.narrowFiniteConductorExponent v ≤
            H.narrowFiniteConductorBoundingModulus v := by
        simpa only [narrowFiniteConductorBoundingModulus] using
        H.narrowFiniteConductorExponent_le
          H.chosenDefiningModulus_spec v
      rw [hbound] at hle
      exact hv (Nat.eq_zero_of_le_zero hle)

@[simp]
theorem narrowFiniteConductor_apply
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductor v = H.narrowFiniteConductorExponent v :=
  rfl

theorem narrowFiniteConductor_le
    (H : ConductorialSubgroup K)
    {m : RayClass.Modulus K}
    (hm : IsDefiningModulus H.1 m) :
    H.narrowFiniteConductor ≤ m.finitePart := by
  intro v
  exact H.narrowFiniteConductorExponent_le hm v

theorem le_narrowFiniteConductor_iff
    (H : ConductorialSubgroup K)
    (d : RayClass.FiniteModulus K) :
    d ≤ H.narrowFiniteConductor ↔
      ∀ m, IsDefiningModulus H.1 m → d ≤ m.finitePart := by
  constructor
  · intro hd m hm
    exact hd.trans (H.narrowFiniteConductor_le hm)
  · intro hd v
    obtain ⟨m, hm, hmv⟩ :=
      H.narrowFiniteConductorExponent_spec v
    change d v ≤ H.narrowFiniteConductorExponent v
    rw [← hmv]
    exact hd m hm v

theorem isOpen
    (H : ConductorialSubgroup K) :
    IsOpen ((H.1 : Subgroup (IdeleClassGroup K)) : Set (IdeleClassGroup K)) := by
  obtain ⟨m, hm⟩ := H.2
  exact Subgroup.isOpen_mono hm (RayClass.isOpen_congruenceSubgroup m)

theorem isClosed
    (H : ConductorialSubgroup K) :
    IsClosed ((H.1 : Subgroup (IdeleClassGroup K)) : Set (IdeleClassGroup K)) :=
  H.1.isClosed_of_isOpen H.isOpen

instance finiteIndex
    (H : ConductorialSubgroup K) :
    H.1.FiniteIndex := by
  obtain ⟨m, hm⟩ := H.2
  exact Subgroup.finiteIndex_of_le hm

theorem narrowFiniteConductor_is_gcd
    (H : ConductorialSubgroup K) :
    (∀ m, IsDefiningModulus H.1 m → H.narrowFiniteConductor ≤ m.finitePart) ∧
      (∀ d, (∀ m, IsDefiningModulus H.1 m → d ≤ m.finitePart) →
        d ≤ H.narrowFiniteConductor) := by
  constructor
  · intro m hm
    exact H.narrowFiniteConductor_le hm
  · intro d hd
    exact (H.le_narrowFiniteConductor_iff d).2 hd

end ConductorialSubgroup

theorem exists_definingModulus_of_isClosed_finiteIndex
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ∃ m, IsDefiningModulus H m :=
  ⟨RayClass.modulusInsideClosedFiniteIndex H hclosed,
    by
      simpa only [IsDefiningModulus] using
        RayClass.modulusInsideClosedFiniteIndex_spec H hclosed⟩

namespace ConductorialSubgroup

noncomputable def ofClosedFiniteIndex
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ConductorialSubgroup K :=
  ⟨H, exists_definingModulus_of_isClosed_finiteIndex H hclosed⟩

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.IdeleClassNorm
section
open scoped NumberField
open NumberField

noncomputable section

namespace IdeleClassGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

theorem absoluteNorm_ideleClassNorm
    (c : IdeleClassGroup L) :
    absoluteNorm (OrdinaryIdeleClass.normToBase K L c) =
      absoluteNorm c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    absoluteNorm
        (OrdinaryIdeleClass.normToBase K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup L) a)) =
      absoluteNorm
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L) a)
  rw [ideleClassNorm_mk,
    absoluteNorm_mk, absoluteNorm_mk,
    IdeleGroup.absoluteNorm_norm]

theorem ideleClassNorm_mem_normOneSubgroup
    (c : IdeleClassGroup L)
    (hc : c ∈ normOneSubgroup (K := L)) :
    OrdinaryIdeleClass.normToBase K L c ∈
      normOneSubgroup (K := K) := by
  change
    absoluteNorm (OrdinaryIdeleClass.normToBase K L c) = 1
  change absoluteNorm c = 1 at hc
  rw [absoluteNorm_ideleClassNorm]
  exact hc

noncomputable def normOneNorm :
    normOneSubgroup (K := L) →*
      normOneSubgroup (K := K) :=
  ((OrdinaryIdeleClass.normToBase K L).comp
      (normOneSubgroup (K := L)).subtype).codRestrict
    (normOneSubgroup (K := K))
    (fun c =>
      ideleClassNorm_mem_normOneSubgroup
        K L c.1 c.2)

@[simp]
theorem normOneNorm_apply
    (c : normOneSubgroup (K := L)) :
    (normOneNorm K L c : IdeleClassGroup K) =
      OrdinaryIdeleClass.normToBase K L c.1 :=
  rfl

end IdeleClassGroup

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteLocalFamily
section
open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable {K : Type*} [Field K] [NumberField K]

theorem prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    (∏ v : ↥S, finitePlaceIdele v.1 (a v)) =
      IdeleGroup.ideleOfFiniteLocalFamily S a := by
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (∏ v : ↥S, finitePlaceIdele v.1 (a v)) =
        IdeleGroup.infiniteComponent w
          (IdeleGroup.ideleOfFiniteLocalFamily S a)
    rw [map_prod]
    have hfactor :
        ∀ v : ↥S,
          IdeleGroup.infiniteComponent w
              (finitePlaceIdele v.1 (a v)) = 1 := by
      intro v
      exact finitePlaceIdele_infiniteComponent v.1 w (a v)
    have hright :
        IdeleGroup.infiniteComponent w
            (IdeleGroup.ideleOfFiniteLocalFamily S a) = 1 :=
      rfl
    rw [hright]
    simp_rw [hfactor]
    simp
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (∏ v : ↥S, finitePlaceIdele v.1 (a v)) =
        (IdeleGroup.ideleOfFiniteLocalFamily S a).2 w
    rw [map_prod]
    by_cases hw : w ∈ S
    · let vw : ↥S := ⟨w, hw⟩
      rw [Finset.prod_eq_single vw]
      · calc
          IdeleGroup.finiteComponent w
              (finitePlaceIdele vw.1 (a vw)) =
              a vw := by
                simpa [vw] using
                  finitePlaceIdele_finiteComponent_same
                    w (a vw)
          _ = (IdeleGroup.ideleOfFiniteLocalFamily S a).2 w :=
            (IdeleGroup.finiteIdeleOfFinset_apply_mem
              S a vw).symm
      · intro b _ hbw
        apply finitePlaceIdele_finiteComponent_of_ne
        intro h
        apply hbw
        apply Subtype.ext
        exact h.symm
      · intro hvw
        exact (hvw (Finset.mem_univ vw)).elim
    · calc
        ∏ v : ↥S,
            IdeleGroup.finiteComponent w
              (finitePlaceIdele v.1 (a v)) =
            1 := by
              apply Finset.prod_eq_one
              intro v _
              apply finitePlaceIdele_finiteComponent_of_ne
              intro h
              apply hw
              rw [h]
              exact v.2
        _ = (IdeleGroup.ideleOfFiniteLocalFamily S a).2 w :=
          (IdeleGroup.finiteIdeleOfFinset_apply_notMem
            S a w hw).symm

theorem map_ideleOfFiniteLocalFamily_eq_prod_local
    {A : Type*} [CommGroup A]
    (f : IdeleGroup K →* A)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    f (IdeleGroup.ideleOfFiniteLocalFamily S a) =
      ∏ v : ↥S, f (finitePlaceIdele v.1 (a v)) := by
  rw [← map_prod,
    prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily]

section NormQuotient

variable
    (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

local instance finiteLocalFamilyIdeleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance finiteLocalFamilyIdeleClassGroupCommGroup :
    CommGroup (IdeleClassGroup K) :=
  open scoped IsMulCommutative in
  inferInstance

omit [FiniteDimensional K L] in

theorem globalNormClass_finiteLocalFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    globalNormClassFromIdele K L
        (IdeleGroup.ideleOfFiniteLocalFamily S a) =
      ∏ v : ↥S,
        globalNormClassFromIdele K L
          (finitePlaceIdele v.1 (a v)) :=
  map_ideleOfFiniteLocalFamily_eq_prod_local
    (globalNormClassFromIdele K L) S a

end NormQuotient

end Reciprocity
end GlobalClassFieldTheory
end
end


-- Catalan.Density.ConjugateWitness
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma unramifiedAbelianQ_of_equiv_equiv
    (p q : ℕ) (J J' : IntermediateField (F p) Omega)
    (f : F p ≃+* F p) (e : J ≃+* J')
    (hcompat : ∀ x, e (algebraMap (F p) J x) = algebraMap (F p) J' (f x))
    (hJ : UnramifiedAbelianQ p q J) : UnramifiedAbelianQ p q J' := by
  have instFiniteJ : FiniteDimensional (F p) J := hJ.1
  have instNumberFieldJ : NumberField J := NumberField.of_module_finite (F p) J
  have instNumberFieldJ' : NumberField J' := NumberField.of_ringEquiv J J' e
  have instGaloisJ : IsGalois (F p) J := hJ.2.1
  have instGaloisJ' : IsGalois (F p) J' := IsGalois.of_equiv_equiv (f := f) (g := e) (by
    apply RingHom.ext
    intro x
    exact (hcompat x).symm)
  let E := galEquivOfFieldEquivs (F p) (F p) J J' f e hcompat
  refine ⟨inferInstance, instGaloisJ', ?_, ?_, ?_⟩
  · intro σ τ
    obtain ⟨s, rfl⟩ := E.surjective σ
    obtain ⟨t, rfl⟩ := E.surjective τ
    rw [← map_mul, ← map_mul, hJ.2.2.1 s t]
  · intro σ
    obtain ⟨s, rfl⟩ := E.surjective σ
    rw [← map_pow, hJ.2.2.2.1 s, map_one]
  · intro P hP hPbot
    let eO := RingOfIntegers.mapRingEquiv e
    have hmax : (P.comap eO.toRingHom).IsMaximal :=
      hP.comap_bijective eO.toRingHom eO.bijective
    have hbot : P.comap eO.toRingHom ≠ ⊥ := by
      intro hb
      apply hPbot
      apply Ideal.comap_injective_of_surjective eO.toRingHom eO.surjective
      exact hb.trans (Ideal.comap_bot_of_injective eO.toRingHom eO.injective).symm
    exact inertiaTrivial_of_equiv_equiv (F p) (F p) J J' f e hcompat P
      (hJ.2.2.2.2 (P.comap eO.toRingHom) hmax hbot)

lemma unramifiedAbelianQ_conjugate_exists
    (p q : ℕ) (hp : 0 < p) (σ : Omega ≃ₐ[ℚ] Omega)
    (J : IntermediateField (F p) Omega) (hJ : UnramifiedAbelianQ p q J) :
    ∃ J' : IntermediateField (F p) Omega,
      UnramifiedAbelianQ p q J' ∧
      J'.restrictScalars ℚ = (J.restrictScalars ℚ).map σ.toAlgHom := by
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp
  obtain ⟨J', e, he, himage⟩ := conjugateIntermediateField_exists p hp σ J
  let f : F p ≃ₐ[ℚ] F p := σ.restrictNormal (F p)
  refine ⟨J', unramifiedAbelianQ_of_equiv_equiv p q J J' f.toRingEquiv e ?_ hJ, himage⟩
  intro x
  apply Subtype.ext
  change (e (algebraMap (F p) J x) : Omega) = algebraMap (F p) Omega (f x)
  rw [he]
  exact (σ.restrictNormal_commutes (F p) x).symm

end Catalan.A3
end
end

