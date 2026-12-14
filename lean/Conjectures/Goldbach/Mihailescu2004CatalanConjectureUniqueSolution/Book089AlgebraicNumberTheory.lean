import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book082GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book083LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book084Kummer

-- ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardCompositum
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

def padicCompletedStandardLevelField
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IntermediateField ℚ_[p] (padicCompletedLevelField p n) :=
  (padicStandardLevelEmbedding p n).fieldRange

noncomputable def padicStandardLevelEquivCompletedStandardLevelField
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ≃ₐ[ℚ_[p]]
        padicCompletedStandardLevelField p n :=
  AlgEquiv.ofInjectiveField (padicStandardLevelEmbedding p n)

noncomputable instance
    padicCompletedStandardLevelField_finiteDimensional
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    FiniteDimensional ℚ_[p]
      (padicCompletedStandardLevelField p n) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let : FiniteDimensional ℚ_[p]
      (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let e := padicStandardLevelEquivCompletedStandardLevelField p n
  exact e.toLinearEquiv.finiteDimensional

noncomputable instance
    padicCompletedStandardLevelField_isAbelianGalois
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsAbelianGalois ℚ_[p]
      (padicCompletedStandardLevelField p n) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let : IsAbelianGalois ℚ_[p] (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_isAbelianGalois (padicLocalField p)
      (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  exact IsAbelianGalois.of_algHom
    (padicStandardLevelEquivCompletedStandardLevelField p n).symm.toAlgHom

noncomputable instance
    padicCompletedChangedUniformizerFixedField_finiteDimensional
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    FiniteDimensional ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let : FiniteDimensional ℚ_[p]
      (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let e := padicChangedUniformizerLevelEquivCompletedFixedField p u n
  exact e.toLinearEquiv.finiteDimensional

noncomputable instance
    padicCompletedChangedUniformizerFixedField_isAbelianGalois
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsAbelianGalois ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
  IsAbelianGalois.of_algHom
    (padicChangedUniformizerLevelEquivCompletedFixedField p u n).symm.toAlgHom

def padicCompletedStandardChangedCompositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField ℚ_[p] (padicCompletedLevelField p n) :=
  padicCompletedStandardLevelField p n ⊔
    padicCompletedChangedUniformizerFixedField p u n

noncomputable instance
    padicCompletedStandardChangedCompositum_finiteDimensional
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    FiniteDimensional ℚ_[p]
      (padicCompletedStandardChangedCompositum p u n) :=
  IntermediateField.finiteDimensional_sup
    (padicCompletedStandardLevelField p n)
    (padicCompletedChangedUniformizerFixedField p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_isAbelianGalois
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsAbelianGalois ℚ_[p]
      (padicCompletedStandardChangedCompositum p u n) :=
  AlgebraicNumberTheory.isAbelianGalois_sup ℚ_[p]
    (padicCompletedStandardLevelField p n)
    (padicCompletedChangedUniformizerFixedField p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_changedFieldAlgebra
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Algebra (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra

instance padicCompletedStandardChangedCompositum_changedFieldScalarTower
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsScalarTower ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    padicCompletedStandardChangedCompositum_relative_isAbelianGalois
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsAbelianGalois
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  IsAbelianGalois.tower_top ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

noncomputable def padicStandardLevelToCompletedChangedCompositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      →ₐ[ℚ_[p]]
        padicCompletedStandardChangedCompositum p u n :=
  (padicStandardLevelEmbedding p n).codRestrict
    (padicCompletedStandardChangedCompositum p u n).toSubalgebra
    (fun x =>
      (show padicCompletedStandardLevelField p n ≤
          padicCompletedStandardChangedCompositum p u n from le_sup_left)
      (show padicStandardLevelEmbedding p n x ∈
          padicCompletedStandardLevelField p n from
        ⟨x, rfl⟩))

noncomputable def
    padicCompletedChangedFixedFieldToStandardChangedCompositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedChangedUniformizerFixedField p u n
      →ₐ[ℚ_[p]]
        padicCompletedStandardChangedCompositum p u n :=
  IntermediateField.inclusion le_sup_right

theorem
    padicCompletedChangedUniformizerFrobenius_symm_map_standard_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedStandardLevelField p n).map
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv
          p u n).symm.toAlgHom ≤
      padicCompletedStandardLevelField p n := by
  rw [IntermediateField.map_le_iff_le_comap]
  intro x hx
  change
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm x ∈
      padicCompletedStandardLevelField p n
  change x ∈ (padicStandardLevelEmbedding p n).fieldRange at hx
  change
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm x ∈
      (padicStandardLevelEmbedding p n).fieldRange
  rw [AlgHom.mem_fieldRange] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  refine
    ⟨standardLubinTateUnitParameterAlgEquiv
        (padicLocalField p)
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u) y, ?_⟩
  exact
    (padicCompletedInverseUnitFrobeniusLiftEquiv_standardLevelEmbedding
      p n u y).symm

theorem
    padicCompletedChangedUniformizerFrobenius_symm_fixed
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedChangedUniformizerFixedField p u n) :
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm
      (x : padicCompletedLevelField p n) =
        x := by
  have hxFixed :
      padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n
          (x : padicCompletedLevelField p n) =
        x := by
    have hxmem := x.property
    change
      (x : padicCompletedLevelField p n) ∈
        IntermediateField.fixedField
          (padicCompletedChangedUniformizerFrobeniusSubgroup p u n)
      at hxmem
    rw [IntermediateField.mem_fixedField_iff] at hxmem
    exact hxmem
      (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n)
      (Subgroup.mem_zpowers
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n))
  calc
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm
        (x : padicCompletedLevelField p n) =
      (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n x) := by
          rw [hxFixed]
    _ = x :=
      (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm_apply_apply x

theorem
    padicCompletedChangedUniformizerFrobenius_symm_map_fixedField_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedChangedUniformizerFixedField p u n).map
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv
          p u n).symm.toAlgHom ≤
      padicCompletedChangedUniformizerFixedField p u n := by
  rw [IntermediateField.map_le_iff_le_comap]
  intro x hx
  change
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm x ∈
      padicCompletedChangedUniformizerFixedField p u n
  have hfixed :=
    padicCompletedChangedUniformizerFrobenius_symm_fixed p u n
      ⟨x, hx⟩
  rw [hfixed]
  exact hx

theorem
    padicCompletedChangedUniformizerFrobenius_symm_map_compositum_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedStandardChangedCompositum p u n).map
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv
          p u n).symm.toAlgHom ≤
      padicCompletedStandardChangedCompositum p u n := by
  rw [padicCompletedStandardChangedCompositum,
    IntermediateField.map_sup]
  exact sup_le_sup
    (padicCompletedChangedUniformizerFrobenius_symm_map_standard_le
      p u n)
    (padicCompletedChangedUniformizerFrobenius_symm_map_fixedField_le
      p u n)

noncomputable def padicCompletedChangedUniformizerArtinCandidateAlgHom
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedStandardChangedCompositum p u n
      →ₐ[ℚ_[p]]
        padicCompletedStandardChangedCompositum p u n :=
  (((padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm.toAlgHom).comp
        (padicCompletedStandardChangedCompositum p u n).val).codRestrict
    (padicCompletedStandardChangedCompositum p u n).toSubalgebra
    (fun x => by
      apply
        padicCompletedChangedUniformizerFrobenius_symm_map_compositum_le
          p u n
      rw [IntermediateField.mem_map]
      exact ⟨x, x.property, rfl⟩)

noncomputable def padicCompletedChangedUniformizerArtinCandidate
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedStandardChangedCompositum p u n
      ≃ₐ[ℚ_[p]]
        padicCompletedStandardChangedCompositum p u n := by
  let f :=
    padicCompletedChangedUniformizerArtinCandidateAlgHom p u n
  apply AlgEquiv.ofBijective f
  refine ⟨f.injective, ?_⟩
  exact
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) rfl).mp f.injective

@[simp]
theorem
    padicCompletedChangedUniformizerArtinCandidate_standardLevel
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x :
      standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    padicCompletedChangedUniformizerArtinCandidate p u n
        (padicStandardLevelToCompletedChangedCompositum p u n x) =
      padicStandardLevelToCompletedChangedCompositum p u n
        (standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) x) := by
  apply Subtype.ext
  exact
    padicCompletedInverseUnitFrobeniusLiftEquiv_standardLevelEmbedding
      p n u x

@[simp]
theorem
    padicCompletedChangedUniformizerArtinCandidate_fixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedChangedUniformizerFixedField p u n) :
    padicCompletedChangedUniformizerArtinCandidate p u n
        (padicCompletedChangedFixedFieldToStandardChangedCompositum
          p u n x) =
      padicCompletedChangedFixedFieldToStandardChangedCompositum
        p u n x := by
  apply Subtype.ext
  exact
    padicCompletedChangedUniformizerFrobenius_symm_fixed p u n x

noncomputable def
    padicCompletedChangedUniformizerRelativeArtinCandidate
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedStandardChangedCompositum p u n
      ≃ₐ[padicCompletedChangedUniformizerFixedField p u n]
        padicCompletedStandardChangedCompositum p u n where
  __ := (padicCompletedChangedUniformizerArtinCandidate p u n).toRingEquiv
  commutes' x :=
    padicCompletedChangedUniformizerArtinCandidate_fixedField
      p u n x

@[simp]
theorem padicCompletedChangedUniformizerRelativeArtinCandidate_apply
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedStandardChangedCompositum p u n) :
    padicCompletedChangedUniformizerRelativeArtinCandidate p u n x =
      padicCompletedChangedUniformizerArtinCandidate p u n x :=
  rfl

end LubinTate

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNormComponents
section
open scoped BigOperators NumberField TensorProduct NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

private theorem finiteComponent_norm_eq_prod_extensions
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let z :=
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).symm a
    let x :=
      RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v z
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w =>
        AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w =>
        completionModuleFinite vK hvK w
    Units.mapEquiv
        (relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v w x) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let e :=
    relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
  let z := e.symm a
  let x :=
    RelativeIdeleGroup.finiteComponent
      (K := K) (L := L) v z
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  have hz : e z = a :=
    e.apply_symm_apply a
  change
    Units.mapEquiv
        (relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v w x)
  rw [← hz, norm_relativeIdeleBaseChangeMulEquiv,
    RelativeIdeleGroup.finiteComponent_norm]
  apply Units.ext
  change
    (relativeFinitePlaceCompletionAlgEquiv
        (K := K) v).symm
        (Algebra.norm (v.adicCompletion K)
          (x : v.adicCompletion K ⊗[K] L)) =
      (((∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (finitePlaceLocalTensorDecompositionUnitsComponent
              (K := K) (L := L) v w x)) :
          vK.Completionˣ) : vK.Completion)
  let x' : (vK.Completion ⊗[K] L)ˣ :=
    Units.mapEquiv
      (relativeFinitePlaceLocalTensorAlgEquiv
        (K := K) (L := L) v).symm.toMulEquiv x
  calc
    (relativeFinitePlaceCompletionAlgEquiv
        (K := K) v).symm
        (Algebra.norm (v.adicCompletion K)
          (x : v.adicCompletion K ⊗[K] L)) =
        Algebra.norm vK.Completion
          (x' : vK.Completion ⊗[K] L) := by
      exact
        map_norm_tensorProduct_baseChange
          (K := K) (L := L)
          (relativeFinitePlaceCompletionAlgEquiv
            (K := K) v).symm.toAlgHom
          (x : v.adicCompletion K ⊗[K] L)
    _ = ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK
            (x' : vK.Completion ⊗[K] L) w) := by
      exact
        RelativeIdeleGroup.localNorm_units_eq_prod
          vK hvK x'
    _ =
        (((∏ w : AbsoluteValueExtension vK L,
            Units.map (Algebra.norm vK.Completion)
              (finitePlaceLocalTensorDecompositionUnitsComponent
                (K := K) (L := L) v w x)) :
            vK.Completionˣ) : vK.Completion) := by
      change _ = Units.coeHom vK.Completion _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro w _
      rfl

private theorem finiteComponent_norm_eq_prod_completion
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w =>
        AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w =>
        completionModuleFinite vK hvK w
    Units.mapEquiv
        (relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (finitePlaceExtensionAdicCompletionRingEquiv
              (K := K) (L := L) v w).symm.toMulEquiv
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a)) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let e :=
    relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
  let z := e.symm a
  let x :=
    RelativeIdeleGroup.finiteComponent
      (K := K) (L := L) v z
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  have hz : e z = a :=
    e.apply_symm_apply a
  change
    Units.mapEquiv
        (relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (finitePlaceExtensionAdicCompletionRingEquiv
              (K := K) (L := L) v w).symm.toMulEquiv
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a))
  calc
    Units.mapEquiv
        (relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
        ∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (finitePlaceLocalTensorDecompositionUnitsComponent
              (K := K) (L := L) v w x) :=
      finiteComponent_norm_eq_prod_extensions
        (K := K) (L := L) v a
    _ = ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (finitePlaceExtensionAdicCompletionRingEquiv
              (K := K) (L := L) v w).symm.toMulEquiv
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a)) := by
      apply Finset.prod_congr rfl
      intro w _
      apply congrArg (Units.map (Algebra.norm vK.Completion))
      let W :=
        finitePlaceExtensionEquivAbove
          (K := K) (L := L) v w
      have hcomponent :=
        congrArg (fun b : IdeleGroup L => finiteComponent W.1 b) hz
      change
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z).2 W.1 =
          finiteComponent W.1 a at hcomponent
      rw [relativeIdeleBaseChangeMulEquiv_finite,
        relativeFiniteIdeleToFiniteIdele_apply,
        relativeFiniteTensorPiMulEquiv_apply] at hcomponent
      change
        finitePlaceTensorUnitsEquivAboveAdic
            (K := K) (L := L)
            (finitePlaceBelow (K := K) W.1)
            (RelativeIdeleGroup.finiteComponent
              (K := K) (L := L)
              (finitePlaceBelow (K := K) W.1) z)
            ⟨W.1, rfl⟩ =
          finiteComponent W.1 a at hcomponent
      have hcomponent' :
          finitePlaceTensorUnitsEquivAboveAdic
              (K := K) (L := L) v x W =
            finiteComponent W.1 a := by
        let W₀ : HeightOneSpectrum (𝓞 L) := W.1
        let P : HeightOneSpectrum (𝓞 K) → Prop := fun q =>
          ∀ hq : finitePlaceBelow (K := K) W₀ = q,
            finitePlaceTensorUnitsEquivAboveAdic
                (K := K) (L := L) q
                (RelativeIdeleGroup.finiteComponent
                  (K := K) (L := L) q z)
                ⟨W₀, hq⟩ =
              finiteComponent W₀ a
        have hP :
            P (finitePlaceBelow (K := K) W₀) := by
          intro hq
          simpa only [P, W₀] using hcomponent
        have hW :
            finitePlaceBelow (K := K) W₀ = v :=
          W.2
        have hPv : P v :=
          hW ▸ hP
        simpa only [P, W₀, x] using hPv W.2
      dsimp only [W] at hcomponent'
      rw [
        finitePlaceTensorUnitsEquivAboveAdic_apply_extension
      ] at hcomponent'
      apply
        (Units.mapEquiv
          (finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w).toMulEquiv).injective
      rw [hcomponent']
      exact
        ((Units.mapEquiv
          (finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w).toMulEquiv).apply_symm_apply
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a)).symm

private theorem finiteComponent_norm_eq_prod_exact_index
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra (v.adicCompletion K)
          ((finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w).1.adicCompletion L) :=
      fun w =>
        (finitePlaceAdicCompletionMap K L v
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w)).toAlgebra
    finiteComponent v (norm K L a) =
      ∏ w : AbsoluteValueExtension vK L,
        LocalFieldTheory.normUnits
          (v.adicCompletion K)
          ((finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w).1.adicCompletion L)
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let eBase :=
    relativeFinitePlaceCompletionAlgEquiv
      (K := K) v
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra (v.adicCompletion K)
        ((finitePlaceExtensionEquivAbove
          (K := K) (L := L) v w).1.adicCompletion L) :=
    fun w =>
      (finitePlaceAdicCompletionMap K L v
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) v w)).toAlgebra
  have hCompatible
      (w : AbsoluteValueExtension vK L) :
      RingHom.comp
          (algebraMap
            (v.adicCompletion K)
            ((finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1.adicCompletion L))
          eBase.toRingEquiv =
        RingHom.comp
          (finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w).toRingHom
          (algebraMap vK.Completion w.1.Completion) := by
    apply RingHom.ext
    intro x
    change
      finitePlaceAdicCompletionMap K L v
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w)
          (eBase x) =
        finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) v w
          (algebraMap vK.Completion w.1.Completion x)
    rw [←
      finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
        K L v w]
    simp [finitePlaceExtensionAdicCompletionMap, eBase, vK]
  have hcompletion :=
    finiteComponent_norm_eq_prod_completion
      (K := K) (L := L) v a
  change
    finiteComponent v (norm K L a) =
      ∏ w : AbsoluteValueExtension vK L,
        LocalFieldTheory.normUnits
          (v.adicCompletion K)
          ((finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w).1.adicCompletion L)
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a)
  calc
    finiteComponent v (norm K L a) =
        Units.mapEquiv eBase.toMulEquiv
          (Units.mapEquiv eBase.symm.toMulEquiv
            (finiteComponent v (norm K L a))) := by
      apply Units.ext
      simp
    _ = Units.mapEquiv eBase.toMulEquiv
        (∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (Units.mapEquiv
              (finitePlaceExtensionAdicCompletionRingEquiv
                (K := K) (L := L) v w).symm.toMulEquiv
              (finiteComponent
                (finitePlaceExtensionEquivAbove
                  (K := K) (L := L) v w).1 a))) := by
      exact congrArg (Units.mapEquiv eBase.toMulEquiv) hcompletion
    _ = ∏ w : AbsoluteValueExtension vK L,
        Units.mapEquiv eBase.toMulEquiv
          (Units.map (Algebra.norm vK.Completion)
            (Units.mapEquiv
              (finitePlaceExtensionAdicCompletionRingEquiv
                (K := K) (L := L) v w).symm.toMulEquiv
              (finiteComponent
                (finitePlaceExtensionEquivAbove
                  (K := K) (L := L) v w).1 a))) := by
      rw [map_prod]
    _ = ∏ w : AbsoluteValueExtension vK L,
        LocalFieldTheory.normUnits
          (v.adicCompletion K)
          ((finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w).1.adicCompletion L)
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a) := by
      apply Finset.prod_congr rfl
      intro w _
      let W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v} :=
        ⟨finitePlaceExtensionCentre (K := K) (L := L) v w,
          finitePlaceBelow_finitePlaceExtensionCentre
            (K := K) (L := L) v w⟩
      let : Algebra (v.adicCompletion K)
          ((finitePlaceExtensionCentre
            (K := K) (L := L) v w).adicCompletion L) :=
        (finitePlaceAdicCompletionMap K L v W).toAlgebra
      let eExtension :=
        finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) v w
      let x : w.1.Completionˣ :=
        Units.mapEquiv eExtension.symm.toMulEquiv
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a)
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase.toRingEquiv eExtension (hCompatible w) x
      have hx :
          Units.mapEquiv eExtension.toMulEquiv x =
            finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a := by
        exact
          (Units.mapEquiv eExtension.toMulEquiv).apply_symm_apply
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a)
      rw [hx] at hNorm
      change
        Units.mapEquiv eBase.toMulEquiv
            (LocalFieldTheory.normUnits
              vK.Completion w.1.Completion x) =
          LocalFieldTheory.normUnits
            (v.adicCompletion K)
            ((finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1.adicCompletion L)
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a)
      exact hNorm

theorem finiteComponent_norm_eq_prod
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v
    letI : Fintype {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    letI : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v},
        Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap
          K L v W).toAlgebra
    finiteComponent v (norm K L a) =
      ∏ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L)
          (finiteComponent W.1 a) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v},
      Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K L v W).toAlgebra
  have hexact :=
    finiteComponent_norm_eq_prod_exact_index
      (K := K) (L := L) v a
  change
    finiteComponent v (norm K L a) =
      ∏ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L)
          (finiteComponent W.1 a)
  calc
    finiteComponent v (norm K L a) =
        ∏ w : AbsoluteValueExtension vK L,
          LocalFieldTheory.normUnits
            (v.adicCompletion K)
            ((eAbove w).1.adicCompletion L)
            (finiteComponent (eAbove w).1 a) :=
      by
        simpa only [eAbove, finitePlaceExtensionEquivAbove_coe] using
          hexact
    _ = ∏ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L)
          (finiteComponent W.1 a) := by
      exact
        Fintype.prod_equiv eAbove
          (fun w : AbsoluteValueExtension vK L =>
            LocalFieldTheory.normUnits
              (v.adicCompletion K)
              ((eAbove w).1.adicCompletion L)
              (finiteComponent (eAbove w).1 a))
          (fun W : {W : HeightOneSpectrum (𝓞 L) //
              finitePlaceBelow (K := K) W = v} =>
            LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.1.adicCompletion L)
              (finiteComponent W.1 a))
          (fun _ => rfl)

private theorem infiniteComponent_norm_eq_prod_extensions
    (v : InfinitePlace K)
    (a : IdeleGroup L) :
    let vK := v.1
    let hvK : vK.IsNontrivial := v.isNontrivial
    let z :=
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).symm a
    let x :=
      RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v z
    let x' :=
      infinitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) v x
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w =>
        AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w =>
        completionModuleFinite vK hvK w
    Units.mapEquiv
        (infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
            vK hvK x' w) := by
  classical
  let vK := v.1
  let hvK : vK.IsNontrivial := v.isNontrivial
  let e :=
    relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
  let z := e.symm a
  let x :=
    RelativeIdeleGroup.infiniteComponent
      (K := K) (L := L) v z
  let x' :=
    infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v x
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  have hz : e z = a :=
    e.apply_symm_apply a
  change
    Units.mapEquiv
        (infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
            vK hvK x' w)
  rw [← hz, norm_relativeIdeleBaseChangeMulEquiv,
    RelativeIdeleGroup.infiniteComponent_norm]
  apply Units.ext
  change
    infinitePlaceCompletionAlgEquiv
        (K := K) v
        (Algebra.norm v.Completion
          (x : v.Completion ⊗[K] L)) =
      (((∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
              vK hvK x' w)) :
          vK.Completionˣ) : vK.Completion)
  calc
    infinitePlaceCompletionAlgEquiv
        (K := K) v
        (Algebra.norm v.Completion
          (x : v.Completion ⊗[K] L)) =
        Algebra.norm vK.Completion
          (x' : vK.Completion ⊗[K] L) := by
      exact
        map_norm_tensorProduct_baseChange
          (K := K) (L := L)
          (infinitePlaceCompletionAlgEquiv
            (K := K) v).toAlgHom
          (x : v.Completion ⊗[K] L)
    _ = ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK
            (x' : vK.Completion ⊗[K] L) w) := by
      exact
        RelativeIdeleGroup.localNorm_units_eq_prod
          vK hvK x'
    _ =
        (((∏ w : AbsoluteValueExtension vK L,
            Units.map (Algebra.norm vK.Completion)
              (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
                vK hvK x' w)) :
            vK.Completionˣ) : vK.Completion) := by
      change _ = Units.coeHom vK.Completion _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro w _
      rfl

private theorem infiniteComponent_norm_eq_prod_completion
    (v : InfinitePlace K)
    (a : IdeleGroup L) :
    let vK := v.1
    let hvK : vK.IsNontrivial := v.isNontrivial
    let eAbove :=
      infinitePlaceAboveEquivExtension
        (K := K) (L := L) v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w =>
        AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w =>
        completionModuleFinite vK hvK w
    letI : Fintype {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove.symm
    letI : ∀ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v},
        W.1.1.LiesOver vK :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    letI : ∀ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v},
        Algebra vK.Completion W.1.1.Completion :=
      fun W =>
        AbsoluteValue.completionAlgebra vK W.1.1
          (eAbove W).2
    letI : ∀ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v},
        Module.Finite vK.Completion W.1.1.Completion :=
      fun W =>
        completionModuleFinite vK hvK (eAbove W)
    Units.mapEquiv
        (infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
      ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v},
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (InfinitePlace.Completion.equiv W.1).toMulEquiv
            (infiniteComponent W.1 a)) := by
  classical
  let vK := v.1
  let hvK : vK.IsNontrivial := v.isNontrivial
  let e :=
    relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
  let z := e.symm a
  let x :=
    RelativeIdeleGroup.infiniteComponent
      (K := K) (L := L) v z
  let x' :=
    infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v x
  let eAbove :=
    infinitePlaceAboveEquivExtension
      (K := K) (L := L) v
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  let : Fintype {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove.symm
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v},
      W.1.1.LiesOver vK :=
    fun W =>
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v},
      Algebra vK.Completion W.1.1.Completion :=
    fun W =>
      AbsoluteValue.completionAlgebra vK W.1.1
        (eAbove W).2
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v},
      Module.Finite vK.Completion W.1.1.Completion :=
    fun W =>
      completionModuleFinite vK hvK (eAbove W)
  have hz : e z = a :=
    e.apply_symm_apply a
  change
    Units.mapEquiv
        (infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
      ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v},
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (InfinitePlace.Completion.equiv W.1).toMulEquiv
            (infiniteComponent W.1 a))
  calc
    Units.mapEquiv
        (infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
        ∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
              vK hvK x' w) :=
      infiniteComponent_norm_eq_prod_extensions
        (K := K) (L := L) v a
    _ = ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v},
        Units.map (Algebra.norm vK.Completion)
          (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
            vK hvK x' (eAbove W)) := by
      exact
        (eAbove.prod_comp
          (fun w : AbsoluteValueExtension vK L =>
            Units.map (Algebra.norm vK.Completion)
              (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
                vK hvK x' w))).symm
    _ = ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v},
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (InfinitePlace.Completion.equiv W.1).toMulEquiv
            (infiniteComponent W.1 a)) := by
      apply Finset.prod_congr rfl
      intro W _
      apply congrArg (Units.map (Algebra.norm vK.Completion))
      have hcomponent :=
        congrArg (fun b : IdeleGroup L => infiniteComponent W.1 b) hz
      change
        infinitePlaceTensorUnitsEquivAbove
            (K := K) (L := L)
            (infinitePlaceBelow (K := K) W.1)
            ((relativeIdeleToLocalData
              (K := K) (L := L) z).infinite
              (infinitePlaceBelow (K := K) W.1))
            ⟨W.1, rfl⟩ =
          infiniteComponent W.1 a at hcomponent
      simp only [relativeIdeleToLocalData] at hcomponent
      have hcomponentFixed :
          infinitePlaceTensorUnitsEquivAbove
              (K := K) (L := L) v x W =
            infiniteComponent W.1 a := by
        let W₀ : InfinitePlace L := W.1
        let P : InfinitePlace K → Prop := fun q =>
          ∀ hq : infinitePlaceBelow (K := K) W₀ = q,
            infinitePlaceTensorUnitsEquivAbove
                (K := K) (L := L) q
                (RelativeIdeleGroup.infiniteComponent
                  (K := K) (L := L) q z)
                ⟨W₀, hq⟩ =
              infiniteComponent W₀ a
        have hP :
            P (infinitePlaceBelow (K := K) W₀) := by
          intro hq
          simpa only [P, W₀] using hcomponent
        have hW :
            infinitePlaceBelow (K := K) W₀ = v :=
          W.2
        have hPv : P v :=
          hW ▸ hP
        simpa only [P, W₀, x] using hPv W.2
      rw [infinitePlaceTensorUnitsEquivAbove_apply]
        at hcomponentFixed
      apply
        (Units.mapEquiv
          (InfinitePlace.Completion.equiv W.1).symm.toMulEquiv).injective
      rw [hcomponentFixed]
      apply Units.ext
      exact
        ((InfinitePlace.Completion.equiv W.1).symm_apply_apply _).symm

theorem infiniteComponent_norm_eq_prod
    (v : InfinitePlace K)
    (a : IdeleGroup L) :
    let vK := v.1
    let hvK : vK.IsNontrivial := v.isNontrivial
    let eAbove :=
      infinitePlaceAboveEquivExtension
        (K := K) (L := L) v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : Fintype {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v} :=
      Fintype.ofEquiv
        (AbsoluteValueExtension vK L) eAbove.symm
    letI : ∀ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v},
        W.1.1.LiesOver v.1 :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    infiniteComponent v (norm K L a) =
      ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          v.Completion W.1.Completion
          (infiniteComponent W.1 a) := by
  classical
  let vK := v.1
  let hvK : vK.IsNontrivial := v.isNontrivial
  let eBase :=
    infinitePlaceCompletionAlgEquiv
      (K := K) v
  let eAbove :=
    infinitePlaceAboveEquivExtension
      (K := K) (L := L) v
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : Fintype {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove.symm
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v},
      W.1.1.LiesOver v.1 :=
    fun W =>
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v},
      Algebra vK.Completion W.1.1.Completion :=
    fun W =>
      AbsoluteValue.completionAlgebra vK W.1.1
        (eAbove W).2
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v},
      Module.Finite vK.Completion W.1.1.Completion :=
    fun W =>
      completionModuleFinite vK hvK (eAbove W)
  have hcompletion :=
    infiniteComponent_norm_eq_prod_completion
      (K := K) (L := L) v a
  suffices htransport :
    infiniteComponent v (norm K L a) =
      ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          v.Completion W.1.Completion
          (infiniteComponent W.1 a) by
    dsimp only
    refine htransport.trans ?_
    apply Finset.prod_congr rfl
    intro W hW
    congr 2
    exact (by
      apply Algebra.algebra_ext
      intro x
      change AbsoluteValue.completionMap v.1 W.1.1 (eAbove W).2 x =
        @algebraMap v.Completion W.1.Completion _ _ (NumberField.LiesOver.instAlgebraCompletion v W.1) x
      calc
        _ = AbsoluteValue.Completion.map v.1 W.1.1 x :=
          completionMap_agrees_with_liesOver v.1 W.1.1 (eAbove W).2 x
        _ = _ := by
          letI := NumberField.LiesOver.instAlgebraCompletion v W.1
          exact (AbsoluteValue.Completion.algebraMap_apply_of_liesOver v.1 W.1.1 x).symm)
  calc
    infiniteComponent v (norm K L a) =
        Units.mapEquiv eBase.symm.toMulEquiv
          (Units.mapEquiv eBase.toMulEquiv
            (infiniteComponent v (norm K L a))) := by
      apply Units.ext
      simp
    _ = Units.mapEquiv eBase.symm.toMulEquiv
        (∏ W : {W : InfinitePlace L //
            infinitePlaceBelow (K := K) W = v},
          Units.map (Algebra.norm vK.Completion)
            (Units.mapEquiv
              (InfinitePlace.Completion.equiv W.1).toMulEquiv
              (infiniteComponent W.1 a))) := by
      exact
        congrArg (Units.mapEquiv eBase.symm.toMulEquiv) hcompletion
    _ = ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v},
        Units.mapEquiv eBase.symm.toMulEquiv
          (Units.map (Algebra.norm vK.Completion)
            (Units.mapEquiv
              (InfinitePlace.Completion.equiv W.1).toMulEquiv
              (infiniteComponent W.1 a))) := by
      rw [map_prod]
    _ = ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          v.Completion W.1.Completion
          (infiniteComponent W.1 a) := by
      apply Finset.prod_congr rfl
      intro W _
      let eExtension :=
        (InfinitePlace.Completion.equiv W.1).symm
      let x : W.1.1.Completionˣ :=
        Units.mapEquiv
          (InfinitePlace.Completion.equiv W.1).toMulEquiv
          (infiniteComponent W.1 a)
      have hWrapperCompletion :
          RingHom.comp
              (algebraMap v.1.Completion W.1.1.Completion)
              eBase.toRingEquiv =
            RingHom.comp
              (InfinitePlace.Completion.equiv W.1).toRingHom
              (algebraMap v.Completion W.1.Completion) := by
        have hComparison :=
          infinitePlaceCompletionAlgEquiv_algebraMap
            (K := K) (L := L) v W.1 W.2
        dsimp only [eBase, infinitePlaceCompletionAlgEquiv] at hComparison ⊢
        exact hComparison
      have hCompatible :=
        LocalClassFieldTheory.ringEquiv_compat_symm
          eBase.toRingEquiv
          (InfinitePlace.Completion.equiv W.1)
          hWrapperCompletion
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase.symm.toRingEquiv eExtension hCompatible x
      have hx :
          Units.mapEquiv eExtension.toMulEquiv x =
            infiniteComponent W.1 a := by
        apply Units.ext
        change
          (InfinitePlace.Completion.equiv W.1).symm
              ((InfinitePlace.Completion.equiv W.1)
                (infiniteComponent W.1 a : W.1.Completion)) =
            (infiniteComponent W.1 a : W.1.Completion)
        exact
          (InfinitePlace.Completion.equiv W.1).symm_apply_apply _
      rw [hx] at hNorm
      change
        Units.mapEquiv eBase.symm.toMulEquiv
            (LocalFieldTheory.normUnits
              vK.Completion W.1.1.Completion x) =
          LocalFieldTheory.normUnits
            v.Completion W.1.Completion
            (infiniteComponent W.1 a)
      exact hNorm

end IdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.NormalClosure
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification

section AbsoluteValueExtensions

variable {K M : Type}
    [Field K] [Field M] [Algebra K M]

noncomputable def extendAbsoluteValueExtensionFromIntermediate
    [FiniteDimensional K M]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (L : IntermediateField K M)
    (u : AbsoluteValueExtension vK L) :
    AbsoluteValueExtension vK M := by
  let : Module.IsTorsionFree L
      (absoluteValueExtension_algebraicCompletionClosure u.1) :=
    DivisionSemiring.to_moduleIsTorsionFree
  let hu : u.1.IsNontrivial :=
    u.isNontrivial hvK
  let wL : AbsoluteValueExtension u.1 M :=
    pullbackAbsoluteValueExtension
      u.1 hu IsAlgClosed.lift
  exact
    { val := wL.1
      property := by
        intro x
        rw [IsScalarTower.algebraMap_apply K L M,
          wL.2, u.2] }

@[simp]
theorem extendAbsoluteValueExtensionFromIntermediate_apply
    [FiniteDimensional K M]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (L : IntermediateField K M)
    (u : AbsoluteValueExtension vK L)
    (x : L) :
    (extendAbsoluteValueExtensionFromIntermediate
      vK hvK L u).1 x = u.1 x := by
  let : Module.IsTorsionFree L
      (absoluteValueExtension_algebraicCompletionClosure u.1) :=
    DivisionSemiring.to_moduleIsTorsionFree
  change
    (pullbackAbsoluteValueExtension
      u.1 (u.isNontrivial hvK)
        IsAlgClosed.lift).1
      (algebraMap L M x) = u.1 x
  exact
    (pullbackAbsoluteValueExtension
      u.1 (u.isNontrivial hvK)
        IsAlgClosed.lift).2 x

variable (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK M)
    (L : IntermediateField K M)


noncomputable def doubleCosetExtension :
    DoubleCoset.Quotient ((L.fixingSubgroup) : Set (M ≃ₐ[K] M)) (absoluteValueDecompositionGroup K w.val) →
      AbsoluteValueExtension vK L :=
  Quotient.lift
    (fun g : (M ≃ₐ[K] M) ↦
      restrictAbsoluteValueExtensionToIntermediate
        vK
        (absoluteValueExtensionConjugate
          vK w g⁻¹)
        L)
    (by
      intro g r hgr
      change
        DoubleCoset.setoid ((L.fixingSubgroup) : Set (M ≃ₐ[K] M)) ((absoluteValueDecompositionGroup K w.val) : Set (M ≃ₐ[K] M)) g r
        at hgr
      rw [DoubleCoset.rel_iff] at hgr
      obtain ⟨h, hh, d, hd, rfl⟩ := hgr
      apply Subtype.ext
      ext x
      change
        w.1 (g⁻¹ (x : M)) =
          w.1 (d⁻¹ (g⁻¹ (h⁻¹ (x : M))))
      have hhInv : h⁻¹ ∈ (L.fixingSubgroup) :=
        L.fixingSubgroup.inv_mem hh
      have hfix : h⁻¹ (x : M) = (x : M) :=
        hhInv x
      rw [hfix]
      have hdInv : d⁻¹ ∈ (absoluteValueDecompositionGroup K w.val) :=
        (absoluteValueDecompositionGroup K w.val).inv_mem hd
      have hdEq :=
        (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
          vK hvK w d⁻¹).mp hdInv
      have hvalue :=
        congrArg
          (fun z : AbsoluteValueExtension vK M ↦
            z.1 (g⁻¹ (x : M)))
          hdEq
      exact hvalue.symm)

@[simp]
theorem doubleCosetExtension_mk
    (g : (M ≃ₐ[K] M)) :
    doubleCosetExtension vK hvK w L
        (DoubleCoset.mk (L.fixingSubgroup) (absoluteValueDecompositionGroup K w.val) g) =
      restrictAbsoluteValueExtensionToIntermediate
        vK
        (absoluteValueExtensionConjugate
          vK w g⁻¹)
        L :=
  rfl

theorem doubleCosetExtension_surjective
    [FiniteDimensional K M] [IsGalois K M] :
    Function.Surjective
      (doubleCosetExtension vK hvK w L) := by
  intro u
  let w' : AbsoluteValueExtension vK M :=
    extendAbsoluteValueExtensionFromIntermediate
      vK hvK L u
  obtain ⟨g : (M ≃ₐ[K] M), hg⟩ :=
    absoluteValueConjugacy vK hvK w w'
  refine
    ⟨DoubleCoset.mk (L.fixingSubgroup) (absoluteValueDecompositionGroup K w.val) g⁻¹, ?_⟩
  rw [doubleCosetExtension_mk]
  apply Subtype.ext
  ext x
  change w.1 (g (x : M)) = u.1 x
  have hvalue :=
    congrArg
      (fun z : AbsoluteValueExtension vK M ↦
        z.1 (x : M))
      hg
  change w'.1 (x : M) = w.1 (g (x : M))
    at hvalue
  rw [← hvalue]
  exact
    extendAbsoluteValueExtensionFromIntermediate_apply
      vK hvK L u x

theorem doubleCosetExtension_injective
    [IsGalois K M] :
    Function.Injective
      (doubleCosetExtension vK hvK w L) := by
  intro q r hqr
  let g : (M ≃ₐ[K] M) := q.out
  let s : (M ≃ₐ[K] M) := r.out
  have hrestr :
      restrictAbsoluteValueExtensionToIntermediate
          vK
          (absoluteValueExtensionConjugate
            vK w g⁻¹)
          L =
        restrictAbsoluteValueExtensionToIntermediate
          vK
          (absoluteValueExtensionConjugate
            vK w s⁻¹)
          L := by
    calc
      _ = doubleCosetExtension vK hvK w L q := by
        rw [← DoubleCoset.out_eq' q]
        exact
          (doubleCosetExtension_mk
            vK hvK w L g).symm
      _ = doubleCosetExtension vK hvK w L r :=
        hqr
      _ = _ := by
        rw [← DoubleCoset.out_eq' r]
        exact
          doubleCosetExtension_mk
            vK hvK w L s
  let u :
      AbsoluteValueExtension vK L :=
    restrictAbsoluteValueExtensionToIntermediate
      vK
      (absoluteValueExtensionConjugate
        vK w g⁻¹)
      L
  let wG : AbsoluteValueExtension u.1 M :=
    absoluteValueExtensionOverIntermediate
      vK
      (absoluteValueExtensionConjugate
        vK w g⁻¹)
      L
  let wS : AbsoluteValueExtension u.1 M :=
    { val :=
        (absoluteValueExtensionConjugate
          vK w s⁻¹).1
      property := by
        intro x
        have hx :=
          congrArg
            (fun z : AbsoluteValueExtension vK L ↦
              z.1 x)
            hrestr
        change
          w.1 (s⁻¹ (x : M)) =
            w.1 (g⁻¹ (x : M))
        exact hx.symm }
  let hu : u.1.IsNontrivial :=
    u.isNontrivial hvK
  obtain ⟨η : M ≃ₐ[L] M, hη⟩ :=
    absoluteValueConjugacy u.1 hu wG wS
  let h : (M ≃ₐ[K] M) :=
    η.restrictScalars K
  have hh : h ∈ (L.fixingSubgroup) := by
    intro x
    exact η.commutes x
  let d : (M ≃ₐ[K] M) :=
    s⁻¹ * h⁻¹ * g
  have hdEq :
      absoluteValueExtensionConjugate
          vK w d = w := by
    apply Subtype.ext
    ext x
    have hx :=
      congrArg
        (fun z : AbsoluteValueExtension u.1 M ↦
          z.1 (η⁻¹ (g x)))
        hη
    change
      w.1 (s⁻¹ (η⁻¹ (g x))) =
        w.1 (g⁻¹ (η (η⁻¹ (g x))))
      at hx
    change
      w.1 (s⁻¹ (η⁻¹ (g x))) = w.1 x
    simpa using hx
  have hd : d ∈ (absoluteValueDecompositionGroup K w.val) :=
    (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w d).mpr hdEq
  rw [← DoubleCoset.out_eq' q,
    ← DoubleCoset.out_eq' r,
    DoubleCoset.eq]
  refine
    ⟨h⁻¹, L.fixingSubgroup.inv_mem hh,
      d⁻¹,
      (absoluteValueDecompositionGroup K w.val).inv_mem hd,
      ?_⟩
  simp [d, g, s, mul_assoc]

noncomputable def doubleCosetExtensionEquiv
    [FiniteDimensional K M] [IsGalois K M] :
    DoubleCoset.Quotient ((L.fixingSubgroup) : Set (M ≃ₐ[K] M)) (absoluteValueDecompositionGroup K w.val) ≃
      AbsoluteValueExtension vK L :=
  Equiv.ofBijective
    (doubleCosetExtension vK hvK w L)
    ⟨doubleCosetExtension_injective
        vK hvK w L,
      doubleCosetExtension_surjective
        vK hvK w L⟩

end AbsoluteValueExtensions

section CompleteSplitting

variable {K E : Type}
    [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E]

def AbsoluteValueSplitsCompletelyInExtension
    (vK : AbsoluteValue K ℝ) : Prop :=
  Nat.card (AbsoluteValueExtension vK E) =
    Module.finrank K E

variable [NumberField K]

def FinitePlaceSplitsCompletelyInExtension
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  AbsoluteValueSplitsCompletelyInExtension
    (E := E)
    (NumberField.HeightOneSpectrum.adicAbv K v)

end CompleteSplitting

section DoubleCosetCount

variable {K M : Type}
    [Field K] [Field M] [Algebra K M]
    [IsGalois K M]


theorem leftCosetDoubleCoset_card_eq_finrank
    (L : IntermediateField K M) :
    Nat.card
        (DoubleCoset.Quotient
          (L.fixingSubgroup : Set (M ≃ₐ[K] M))
          (⊥ : Subgroup (M ≃ₐ[K] M))) =
      Module.finrank K L := by
  calc
    Nat.card
        (DoubleCoset.Quotient
          (L.fixingSubgroup : Set (M ≃ₐ[K] M))
          (⊥ : Subgroup (M ≃ₐ[K] M))) =
        Nat.card
          (Quotient
            (QuotientGroup.rightRel
              L.fixingSubgroup)) := by
      rw [DoubleCoset.right_bot_eq_right_quot]
    _ = Nat.card ((M ≃ₐ[K] M) ⧸ L.fixingSubgroup) :=
      Nat.card_congr
        (QuotientGroup.quotientRightRelEquivQuotientLeftRel
          L.fixingSubgroup)
    _ = L.fixingSubgroup.index :=
      L.fixingSubgroup.index_eq_card.symm
    _ = Module.finrank K L :=
      (IntermediateField.finrank_eq_fixingSubgroup_index
        (F := K) (E' := M) L).symm

variable [FiniteDimensional K M]

variable (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK M)
    (L : IntermediateField K M)

theorem absoluteValueSplitsCompletelyInExtension_iff_doubleCoset_card_eq
    (hvK : vK.IsNontrivial) :
    AbsoluteValueSplitsCompletelyInExtension
        (E := L) vK ↔
      Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set (M ≃ₐ[K] M))
            (absoluteValueDecompositionGroup K w.1)) =
        Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set (M ≃ₐ[K] M))
            (⊥ : Subgroup (M ≃ₐ[K] M))) := by
  unfold AbsoluteValueSplitsCompletelyInExtension
  rw [Nat.card_congr
      (doubleCosetExtensionEquiv
        vK hvK w L),
    leftCosetDoubleCoset_card_eq_finrank]

theorem absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInIntermediate
    (hvK : vK.IsNontrivial)
    (hcore :
      L.fixingSubgroup.normalCore = ⊥)
    (hsplit :
      AbsoluteValueSplitsCompletelyInExtension
        (E := L) vK) :
    absoluteValueDecompositionGroup K w.1 = ⊥ := by
  have hcard :=
    (absoluteValueSplitsCompletelyInExtension_iff_doubleCoset_card_eq
      vK w L hvK).mp hsplit
  exact
    (doubleCoset_card_eq_leftCoset_iff_of_normalCore_eq_bot
      L.fixingSubgroup
      (absoluteValueDecompositionGroup K w.1)
      hcore).mp hcard

theorem absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInFixedField
    (hvK : vK.IsNontrivial)
    (H : Subgroup (M ≃ₐ[K] M))
    (hcore : H.normalCore = ⊥)
    (hsplit :
      AbsoluteValueSplitsCompletelyInExtension
        (E := IntermediateField.fixedField H) vK) :
    absoluteValueDecompositionGroup K w.1 = ⊥ := by
  apply
    absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInIntermediate
      vK w (IntermediateField.fixedField H)
      hvK
  · simpa only
      [IntermediateField.fixingSubgroup_fixedField H]
      using hcore
  · exact hsplit

end DoubleCosetCount

section NormalClosure

variable {K M : Type}
    [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]

theorem fixingSubgroup_normalCore_eq_bot_of_normalClosure_eq_top
    (L : IntermediateField K M)
    (hclosure :
      IntermediateField.normalClosure K L M = ⊤) :
    L.fixingSubgroup.normalCore = ⊥ := by
  let N : Subgroup (M ≃ₐ[K] M) :=
    L.fixingSubgroup.normalCore
  let : N.Normal :=
    L.fixingSubgroup.normalCore_normal
  have hLle :
      L ≤ IntermediateField.fixedField N := by
    rw [← IsGalois.fixedField_fixingSubgroup L]
    exact
      IntermediateField.fixedField_le
        L.fixingSubgroup.normalCore_le
  let :
      IsGalois K (IntermediateField.fixedField N) :=
    IsGalois.of_fixedField_normal_subgroup N
  have hclosureLe :
      IntermediateField.normalClosure K L M ≤
        IntermediateField.fixedField N :=
    (IntermediateField.normalClosure_le_iff_of_normal).2
      hLle
  have htop :
      IntermediateField.fixedField N = ⊤ :=
    top_unique (hclosure ▸ hclosureLe)
  change N = ⊥
  rw [← IntermediateField.fixingSubgroup_fixedField N,
    htop, IntermediateField.fixingSubgroup_top]

theorem fixingSubgroup_normalCore_eq_bot_of_isNormalClosure
    (L : IntermediateField K M)
    [IsNormalClosure K L M] :
    L.fixingSubgroup.normalCore = ⊥ := by
  apply
    fixingSubgroup_normalCore_eq_bot_of_normalClosure_eq_top
      L
  exact
    (Algebra.IsAlgebraic.isNormalClosure_iff.mp
      (show IsNormalClosure K L M from inferInstance)).2

end NormalClosure

section FinitePlaces

variable {K M : Type}
    [Field K] [NumberField K]
    [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]


theorem finitePlaceSplitsCompletelyInExtension_iff_doubleCoset_card_eq
    (L : IntermediateField K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := L) v ↔
      Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set (M ≃ₐ[K] M))
            (finitePlaceDecompositionGroup
              (K := K) (L := M) v)) =
        Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set (M ≃ₐ[K] M))
            (⊥ : Subgroup (M ≃ₐ[K] M))) := by
  exact
    absoluteValueSplitsCompletelyInExtension_iff_doubleCoset_card_eq
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenFinitePlaceExtension (L := M) v)
      L
      (RayClass.adicAbv_isNontrivial v)

theorem finitePlaceSplitsCompletely_in_ambient_of_fixedField
    (H : Subgroup (M ≃ₐ[K] M))
    (hcore : H.normalCore = ⊥)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K)
        (E := IntermediateField.fixedField H) v) :
    FinitePlaceSplitsCompletely
      (K := K) (L := M) v := by
  exact
    absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInFixedField
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenFinitePlaceExtension (L := M) v)
      (RayClass.adicAbv_isNontrivial v)
      H hcore hsplit

theorem finitePlaceSplitsCompletely_in_normalClosure
    (L : IntermediateField K M)
    (hclosure :
      IntermediateField.normalClosure K L M = ⊤)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := L) v) :
    FinitePlaceSplitsCompletely
      (K := K) (L := M) v := by
  apply
    absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInIntermediate
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenFinitePlaceExtension (L := M) v)
      L
      (RayClass.adicAbv_isNontrivial v)
      (fixingSubgroup_normalCore_eq_bot_of_normalClosure_eq_top
        L hclosure)
  exact hsplit

theorem finitePlaceSplitsCompletely_in_isNormalClosure
    (L : IntermediateField K M)
    [IsNormalClosure K L M]
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := L) v) :
    FinitePlaceSplitsCompletely
      (K := K) (L := M) v := by
  apply
    finitePlaceSplitsCompletely_in_normalClosure
      L
      ((Algebra.IsAlgebraic.isNormalClosure_iff.mp
        (show IsNormalClosure K L M from
          inferInstance)).2)
      v
  exact hsplit

theorem finitePlace_normalClosure_doubleCoset_source
    (L : IntermediateField K M)
    (hclosure :
      IntermediateField.normalClosure K L M = ⊤)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := L) v) :
    (Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set (M ≃ₐ[K] M))
            (finitePlaceDecompositionGroup
              (K := K) (L := M) v)) =
        Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set (M ≃ₐ[K] M))
            (⊥ : Subgroup (M ≃ₐ[K] M)))) ∧
      FinitePlaceSplitsCompletely
        (K := K) (L := M) v := by
  exact
    ⟨(finitePlaceSplitsCompletelyInExtension_iff_doubleCoset_card_eq
        L v).mp hsplit,
      finitePlaceSplitsCompletely_in_normalClosure
        L hclosure v hsplit⟩

end FinitePlaces

section SplittingTransport

variable
    {K E E' : Type}
    [Field K]
    [Field E] [Algebra K E]
    [Field E'] [Algebra K E']

noncomputable def absoluteValueExtensionEquivOfAlgEquiv
    (v : AbsoluteValue K ℝ)
    (e : E ≃ₐ[K] E') :
    AbsoluteValueExtension v E ≃
      AbsoluteValueExtension v E' where
  toFun w :=
    { val :=
        w.1.comp (f := e.symm.toRingHom)
          e.symm.injective
      property := by
        intro x
        change w.1 (e.symm (algebraMap K E' x)) = v x
        rw [e.symm.commutes]
        exact w.2 x }
  invFun w :=
    { val :=
        w.1.comp (f := e.toRingHom)
          e.injective
      property := by
        intro x
        change w.1 (e (algebraMap K E x)) = v x
        rw [e.commutes]
        exact w.2 x }
  left_inv w := by
    apply Subtype.ext
    ext x
    change w.1 (e.symm (e x)) = w.1 x
    rw [e.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    ext x
    change w.1 (e (e.symm x)) = w.1 x
    rw [e.apply_symm_apply]

variable [FiniteDimensional K E]
    [FiniteDimensional K E']

omit [FiniteDimensional K E] [FiniteDimensional K E'] in

theorem absoluteValueSplitsCompletelyInExtension_algEquiv
    (v : AbsoluteValue K ℝ)
    (e : E ≃ₐ[K] E') :
    AbsoluteValueSplitsCompletelyInExtension
        (E := E) v ↔
      AbsoluteValueSplitsCompletelyInExtension
        (E := E') v := by
  unfold AbsoluteValueSplitsCompletelyInExtension
  rw [Nat.card_congr
      (absoluteValueExtensionEquivOfAlgEquiv v e),
    e.toLinearEquiv.finrank_eq]

variable [NumberField K]

omit [FiniteDimensional K E] [FiniteDimensional K E'] in

theorem finitePlaceSplitsCompletelyInExtension_algEquiv
    (e : E ≃ₐ[K] E')
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := E) v ↔
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := E') v :=
  absoluteValueSplitsCompletelyInExtension_algEquiv
    (NumberField.HeightOneSpectrum.adicAbv K v) e

end SplittingTransport

section GaloisSplittingBridge

variable
    {K E : Type}
    [Field K] [NumberField K]
    [Field E] [Algebra K E]
    [FiniteDimensional K E]
    [IsGalois K E]

theorem finitePlaceSplitsCompletely_iff_inExtension
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletely
        (K := K) (L := E) v ↔
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := E) v := by
  let T : IntermediateField K E := ⊤
  let e : T ≃ₐ[K] E := by
    simpa only [T] using
      (IntermediateField.topEquiv :
        (⊤ : IntermediateField K E) ≃ₐ[K] E)
  have htransport :
      FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := T) v ↔
        FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := E) v :=
    finitePlaceSplitsCompletelyInExtension_algEquiv e v
  constructor
  · intro hsplit
    apply htransport.mp
    apply
      (finitePlaceSplitsCompletelyInExtension_iff_doubleCoset_card_eq
        (K := K) (M := E) T v).2
    rw [hsplit]
  · intro hsplit
    have hcard :=
      (finitePlaceSplitsCompletelyInExtension_iff_doubleCoset_card_eq
        (K := K) (M := E) T v).mp
        (htransport.mpr hsplit)
    change
      finitePlaceDecompositionGroup
          (K := K) (L := E) v =
        ⊥
    exact
      (doubleCoset_card_eq_leftCoset_iff_of_normalCore_eq_bot
        T.fixingSubgroup
        (finitePlaceDecompositionGroup
          (K := K) (L := E) v)
        (by
          simpa only
            [T, IntermediateField.fixingSubgroup_top]
            using
              (Subgroup.normalCore_eq_self
                (⊥ : Subgroup (E ≃ₐ[K] E))))).mp hcard

end GaloisSplittingBridge

section SplittingThroughRestriction

variable
    {K E N : Type}
    [Field K] [NumberField K]
    [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    [Field N] [Algebra K N] [Algebra E N]
    [IsScalarTower K E N]
    [FiniteDimensional K N] [IsGalois K N]

omit [FiniteDimensional K N] in

theorem
    finitePlaceSplitsCompletely_of_decompositionGroup_le_restrictNormalHom_ker
    (v : HeightOneSpectrum (𝓞 K))
    (h :
      finitePlaceDecompositionGroup (K := K) (L := N) v ≤
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := N) (E := E)).ker) :
    FinitePlaceSplitsCompletely (K := K) (L := E) v := by
  let M : IntermediateField K N :=
    (IsScalarTower.toAlgHom K E N).fieldRange
  let e : E ≃ₐ[K] M :=
    (IsScalarTower.toAlgHom K E N).equivFieldRange
  let : FiniteDimensional K M :=
    e.toLinearEquiv.finiteDimensional
  let : IsGalois K M :=
    IsGalois.of_algEquiv e
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let wN :=
    chosenFinitePlaceExtension (L := N) v
  let wM :=
    restrictAbsoluteValueExtensionToIntermediate
      vK wN M
  have hFix :
      finitePlaceDecompositionGroup (K := K) (L := N) v ≤
        M.fixingSubgroup := by
    intro sigma hsigma
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hsigmaKer :
        AlgEquiv.restrictNormalHom
            (F := K) (K₁ := N) (E := E) sigma =
          1 :=
      MonoidHom.mem_ker.mp (h hsigma)
    have hx :
        sigma.restrictNormal E x = x := by
      change
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := N) (E := E) sigma) x =
            (1 : Gal(E/K)) x
      rw [hsigmaKer]
    calc
      sigma (algebraMap E N x) =
          algebraMap E N (sigma.restrictNormal E x) :=
        (AlgEquiv.restrictNormal_commutes sigma E x).symm
      _ = algebraMap E N x :=
        congrArg (algebraMap E N) hx
  have hMap :
      (finitePlaceDecompositionGroup
          (K := K) (L := N) v).map
          (AlgEquiv.restrictNormalHom
            (F := K) (K₁ := N) M) =
        ⊥ := by
    rw [Subgroup.map_eq_bot_iff,
      IntermediateField.restrictNormalHom_ker]
    exact hFix
  have hwMbot :
      absoluteValueDecompositionGroup K wM.1 = ⊥ := by
    change
      absoluteValueDecompositionGroup K
        (wN.1.comp (f := algebraMap M N)
          (algebraMap M N).injective) = ⊥
    rw [← absoluteValueDecompositionGroup_map_restrictNormalHom
      (M := M) vK hvK wN]
    exact hMap
  have hM :
      FinitePlaceSplitsCompletely
        (K := K) (L := M) v := by
    change
      absoluteValueDecompositionGroup K
          (chosenFinitePlaceExtension (L := M) v).1 =
        ⊥
    exact
      absoluteValueDecompositionGroup_eq_bot_independent_extension
        vK hvK wM
        (chosenFinitePlaceExtension (L := M) v)
        hwMbot
  have hMIntrinsic :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := M) v :=
    (finitePlaceSplitsCompletely_iff_inExtension
      (K := K) (E := M) v).mp hM
  have hEIntrinsic :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := E) v :=
    (finitePlaceSplitsCompletelyInExtension_algEquiv e v).mpr
      hMIntrinsic
  exact
    (finitePlaceSplitsCompletely_iff_inExtension
      (K := K) (E := E) v).mpr hEIntrinsic

end SplittingThroughRestriction

section FiniteNormalClosure

variable
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

theorem finiteNormalClosureOriginalField_fixingSubgroup_normalCore :
    (finiteNormalClosureOriginalField K L).fixingSubgroup.normalCore =
      ⊥ := by
  exact
    fixingSubgroup_normalCore_eq_bot_of_normalClosure_eq_top
      (finiteNormalClosureOriginalField K L)
      (finiteNormalClosureOriginalField_normalClosure_eq_top K L)

theorem finitePlaceSplitsCompletely_in_finiteNormalClosure
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K)
        (E := finiteNormalClosureOriginalField K L) v) :
    FinitePlaceSplitsCompletely
      (K := K) (L := finiteNormalClosure K L) v := by
  exact
    finitePlaceSplitsCompletely_in_normalClosure
      (finiteNormalClosureOriginalField K L)
      (finiteNormalClosureOriginalField_normalClosure_eq_top K L)
      v hsplit

theorem finite_nonSplittingPlaces_finiteNormalClosure
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K)
          (E := finiteNormalClosureOriginalField K L) v}.Finite) :
    {v : HeightOneSpectrum (𝓞 K) |
      ¬ FinitePlaceSplitsCompletely
        (K := K) (L := finiteNormalClosure K L) v}.Finite := by
  apply hfinite.subset
  intro v hv hsplit
  exact hv
    (finitePlaceSplitsCompletely_in_finiteNormalClosure
      K L v hsplit)

theorem finite_nonSplittingPlaces_originalField
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := L) v}.Finite) :
    {v : HeightOneSpectrum (𝓞 K) |
      ¬ FinitePlaceSplitsCompletelyInExtension
        (K := K)
        (E := finiteNormalClosureOriginalField K L) v}.Finite := by
  simpa only [
    finitePlaceSplitsCompletelyInExtension_algEquiv
      (finiteNormalClosureOriginalFieldEquiv K L)] using hfinite

theorem finite_nonSplittingPlaces_normalClosure_of_original
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := L) v}.Finite) :
    {v : HeightOneSpectrum (𝓞 K) |
      ¬ FinitePlaceSplitsCompletely
        (K := K) (L := finiteNormalClosure K L) v}.Finite :=
  finite_nonSplittingPlaces_finiteNormalClosure K L
    (finite_nonSplittingPlaces_originalField K L hfinite)

end FiniteNormalClosure
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.RamificationNumber
section
noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]

def valuationSubringDisplacementSubalgebraOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (n : ℕ) (sigma : Gal(L/K)) :
    Subalgebra base.valuationSubring target.valuationSubring := by
  refine
    { carrier :=
        {a | valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a - a ∈
            target.maximalIdeal ^ n}
      zero_mem' := ?proofZeromem, one_mem' := ?proofOnemem, add_mem' := ?proofAddmem, mul_mem' := ?proofMulmem, algebraMap_mem' := ?proofAlgebramapmem }
  case proofZeromem =>
    simp
  case proofOnemem =>
    simp
  case proofAddmem =>
    intro a b ha hb
    change
      valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma (a + b) - (a + b) ∈
        target.maximalIdeal ^ n
    change valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a ∈
        target.maximalIdeal ^ n at ha
    change valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma b - b ∈
        target.maximalIdeal ^ n at hb
    have hrewrite :
        valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma (a + b) - (a + b) =
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a - a) +
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma b - b) := by
      simp
      ring
    rw [hrewrite]
    exact Ideal.add_mem _ ha hb
  case proofMulmem =>
    intro a b ha hb
    change
      valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma (a * b) - a * b ∈
        target.maximalIdeal ^ n
    change valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a ∈
        target.maximalIdeal ^ n at ha
    change valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma b - b ∈
        target.maximalIdeal ^ n at hb
    have hrewrite :
        valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma (a * b) - a * b =
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a *
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq sigma b - b) +
            (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq sigma a - a) * b := by
      simp
      ring
    rw [hrewrite]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ hb)
      (Ideal.mul_mem_right _ _ ha)
  case proofAlgebramapmem =>
    intro r
    change
      valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma
            (algebraMap base.valuationSubring target.valuationSubring r) -
          algebraMap base.valuationSubring target.valuationSubring r ∈
        target.maximalIdeal ^ n
    have hcomm :
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma
            (algebraMap base.valuationSubring target.valuationSubring r) =
          algebraMap base.valuationSubring target.valuationSubring r := by
      apply Subtype.ext
      exact sigma.commutes (r : K)
    rw [hcomm, sub_self]
    exact Ideal.zero_mem _

@[simp] theorem mem_valuationSubringDisplacementSubalgebraOfUniqueExtension_iff
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (n : ℕ) (sigma : Gal(L/K)) (a : target.valuationSubring) :
    a ∈ valuationSubringDisplacementSubalgebraOfUniqueExtension
        (base := base) (target := target) huniq n sigma ↔
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a ∈
        target.maximalIdeal ^ n :=
  Iff.rfl

theorem valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {a z : target.valuationSubring} {n : ℕ} {sigma : Gal(L/K)}
    (ha : valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a ∈
        target.maximalIdeal ^ n)
    (hz : z ∈ Algebra.adjoin base.valuationSubring
      ({a} : Set target.valuationSubring)) :
    valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma z - z ∈
      target.maximalIdeal ^ n := by
  have hle :
      Algebra.adjoin base.valuationSubring ({a} : Set target.valuationSubring) ≤
        valuationSubringDisplacementSubalgebraOfUniqueExtension
          (base := base) (target := target) huniq n sigma := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact ha
  exact hle hz

def ramificationNumberOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) (sigma : Gal(L/K)) : ℕ∞ :=
  IsDiscreteValuationRing.addVal target.valuationSubring
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma a - a)

@[simp] theorem ramificationNumberOfUniqueExtension_one
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) :
    ramificationNumberOfUniqueExtension
      (base := base) (target := target) huniq a 1 = ⊤ := by
  simp [ramificationNumberOfUniqueExtension]

theorem natCast_le_ramificationNumberOfUniqueExtension_iff
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) (sigma : Gal(L/K)) (n : ℕ) :
    (n : ℕ∞) ≤ ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a sigma ↔
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a ∈
        target.maximalIdeal ^ n := by
  exact (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma a - a) n).symm

theorem ramificationNumberOfUniqueExtension_eq_of_adjoin_eq_top
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {a b : target.valuationSubring}
    (ha : Algebra.adjoin base.valuationSubring
      ({a} : Set target.valuationSubring) = ⊤)
    (hb : Algebra.adjoin base.valuationSubring
      ({b} : Set target.valuationSubring) = ⊤)
    (sigma : Gal(L/K)) :
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a sigma =
      ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq b sigma := by
  apply le_antisymm
  · rw [← ENat.forall_natCast_le_iff_le]
    intro n han
    rw [natCast_le_ramificationNumberOfUniqueExtension_iff] at han ⊢
    exact valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin
      (base := base) (target := target) huniq han (by rw [ha]; simp)
  · rw [← ENat.forall_natCast_le_iff_le]
    intro n hbn
    rw [natCast_le_ramificationNumberOfUniqueExtension_iff] at hbn ⊢
    exact valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin
      (base := base) (target := target) huniq hbn (by rw [hb]; simp)

variable [FiniteDimensional K L] [IsGalois K L]
variable [Algebra.IsSeparable base.residueField target.residueField]

def chosenRamificationGeneratorOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target) : target.valuationSubring :=
  Classical.choose
    (exists_valuationSubring_adjoin_eq_top_of_uniqueExtension
      (base := base) (target := target) huniq)

theorem chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target) :
    Algebra.adjoin base.valuationSubring
        ({chosenRamificationGeneratorOfUniqueExtension
            (base := base) (target := target) huniq} :
          Set target.valuationSubring) = ⊤ :=
  Classical.choose_spec
    (exists_valuationSubring_adjoin_eq_top_of_uniqueExtension
      (base := base) (target := target) huniq)

def intrinsicRamificationNumberOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) : ℕ∞ :=
  ramificationNumberOfUniqueExtension
    (base := base) (target := target) huniq
    (chosenRamificationGeneratorOfUniqueExtension
      (base := base) (target := target) huniq) sigma

@[simp] theorem intrinsicRamificationNumberOfUniqueExtension_one
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target) :
    intrinsicRamificationNumberOfUniqueExtension
      (base := base) (target := target) huniq 1 = ⊤ := by
  simp [intrinsicRamificationNumberOfUniqueExtension]

theorem mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (n : ℕ) (sigma : Gal(L/K)) :
    sigma ∈ lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ) ↔
      ((n + 1 : ℕ) : ℕ∞) ≤
        intrinsicRamificationNumberOfUniqueExtension
          (base := base) (target := target) huniq sigma := by
  change sigma ∈ lowerRamificationGroup
      (base := base) (target := target) huniq (n : ℝ) ↔
    ((n + 1 : ℕ) : ℕ∞) ≤ ramificationNumberOfUniqueExtension
      (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension
        (base := base) (target := target) huniq) sigma
  rw [mem_lowerRamificationGroup_nat_iff,
    natCast_le_ramificationNumberOfUniqueExtension_iff]
  constructor
  · intro hsigma
    exact hsigma _
  · intro hgen z
    exact valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin
      (base := base) (target := target) huniq hgen (by
        rw [chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
          (base := base) (target := target) huniq]
        simp)

end Higher
end RamificationTheory.HilbertRamification
end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardFixedField
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

def padicCompletedChangedFieldInStandardChangedCompositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField ℚ_[p]
      (padicCompletedStandardChangedCompositum p u n) :=
  (padicCompletedChangedUniformizerFixedField p u n).restrict
    (show
      padicCompletedChangedUniformizerFixedField p u n ≤
        padicCompletedStandardChangedCompositum p u n from
      le_sup_right)

theorem
    padicCompletedChangedUniformizerArtinCandidate_fixedField_eq_changed
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField.fixedField
        (Subgroup.zpowers
          (padicCompletedChangedUniformizerArtinCandidate p u n)) =
      padicCompletedChangedFieldInStandardChangedCompositum p u n := by
  let E := padicCompletedLevelField p n
  let T := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let δ :=
    padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n
  let τ :=
    padicCompletedChangedUniformizerArtinCandidate p u n
  apply le_antisymm
  · intro x hx
    have hτ :
        τ x = x := by
      exact
        (IntermediateField.mem_fixedField_iff
          (H := Subgroup.zpowers τ) x).1 hx τ
          (Subgroup.mem_zpowers τ)
    have hτAmbient :
        δ.symm (x : E) = (x : E) := by
      have hcoe := congrArg (fun z : M => (z : E)) hτ
      change δ.symm (x : E) = (x : E) at hcoe
      exact hcoe
    have hδAmbient :
        δ (x : E) = (x : E) := by
      have h := congrArg δ hτAmbient
      simpa only [δ, AlgEquiv.apply_symm_apply] using h.symm
    rw [padicCompletedChangedFieldInStandardChangedCompositum,
      IntermediateField.mem_restrict]
    change
      (x : E) ∈ IntermediateField.fixedField
        (padicCompletedChangedUniformizerFrobeniusSubgroup p u n)
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hfixed :
        (x : E) ∈ MulAction.fixedBy E δ := by
      rw [MulAction.mem_fixedBy]
      exact hδAmbient
    exact MulAction.mem_fixedBy_zpow hfixed j
  · intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hxT : (x : E) ∈ T := by
      simpa only [padicCompletedChangedFieldInStandardChangedCompositum,
        IntermediateField.mem_restrict] using hx
    let y : T := ⟨(x : E), hxT⟩
    have hτ :
        τ x = x := by
      have hy :=
        padicCompletedChangedUniformizerArtinCandidate_fixedField
          p u n y
      apply Subtype.ext
      exact congrArg
        (fun z : M => (z : E)) hy
    have hfixed :
        x ∈ MulAction.fixedBy M τ := by
      rw [MulAction.mem_fixedBy]
      exact hτ
    exact MulAction.mem_fixedBy_zpow hfixed j

theorem
    padicCompletedChangedUniformizerArtinCandidate_zpowers_eq_fixingSubgroup
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Subgroup.zpowers
        (padicCompletedChangedUniformizerArtinCandidate p u n) =
      (padicCompletedChangedFieldInStandardChangedCompositum
        p u n).fixingSubgroup := by
  let τ :=
    padicCompletedChangedUniformizerArtinCandidate p u n
  calc
    Subgroup.zpowers τ =
        (IntermediateField.fixedField
          (Subgroup.zpowers τ)).fixingSubgroup :=
      (IntermediateField.fixingSubgroup_fixedField
        (Subgroup.zpowers τ)).symm
    _ =
        (padicCompletedChangedFieldInStandardChangedCompositum
          p u n).fixingSubgroup := by
      rw [
        padicCompletedChangedUniformizerArtinCandidate_fixedField_eq_changed]

theorem
    padicCompletedChangedUniformizerRelativeArtinCandidate_zpowers_eq_top
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Subgroup.zpowers
        (padicCompletedChangedUniformizerRelativeArtinCandidate p u n) =
      ⊤ := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let Dinside :=
    padicCompletedChangedFieldInStandardChangedCompositum p u n
  let τ :=
    padicCompletedChangedUniformizerRelativeArtinCandidate p u n
  let σ :=
    padicCompletedChangedUniformizerArtinCandidate p u n
  let forget : Gal(M / D) →* Gal(M / ℚ_[p]) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  apply top_unique
  intro g _
  have hfix : forget g ∈ Dinside.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    have hzD :
        (((z : M) : padicCompletedLevelField p n)) ∈ D := by
      simpa only [Dinside,
        padicCompletedChangedFieldInStandardChangedCompositum,
        IntermediateField.mem_restrict] using hz
    let x : D :=
      ⟨((z : M) :
          padicCompletedLevelField p n), hzD⟩
    have hx : algebraMap D M x = z := by
      apply Subtype.ext
      rfl
    change g z = z
    rw [← hx]
    exact g.commutes x
  have hpower : forget g ∈ Subgroup.zpowers σ := by
    rw [
      padicCompletedChangedUniformizerArtinCandidate_zpowers_eq_fixingSubgroup]
    exact hfix
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hpower
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨j, ?_⟩
  apply AlgEquiv.restrictScalars_injective ℚ_[p]
  change forget (τ ^ j) = forget g
  rw [map_zpow]
  change σ ^ j = forget g
  exact hj

end LubinTate

end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.RationalCyclotomicCharacterEquiv
section
noncomputable section

namespace KummerTheory

open ClassFormation

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

theorem rationalCyclotomicCharacterPrimeProduct_toZModPow_of_dvd
    (σ : rationalCyclotomicField ≃ₐ[ℚ] rationalCyclotomicField)
    (p : Nat.Primes) (k : ℕ) (n : ℕ+)
    (h : p.1 ^ k ∣ (n : ℕ)) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalCyclotomicCharacterPrimeProduct σ p) =
      ZMod.unitsMap h
        (IsCyclotomicExtension.Rat.galEquivZMod
          (n : ℕ) (rationalCyclotomicLevel n)
          (σ.restrictNormal (rationalCyclotomicLevel n))) := by
  let m : ℕ+ := ⟨p.1 ^ k, pow_pos p.2.pos k⟩
  let F := rationalCyclotomicLevel m
  let K := rationalCyclotomicLevel n
  let : IsCyclotomicExtension {p.1 ^ k} ℚ F := by
    change IsCyclotomicExtension {(m : ℕ)} ℚ
      (rationalCyclotomicLevel m)
    exact rationalCyclotomicLevel_isCyclotomicExtension m
  have hFK : F ≤ K :=
    rationalCyclotomicLevel_mono h
  let ζ : F :=
    IsCyclotomicExtension.zeta (p.1 ^ k) ℚ F
  have hζ : IsPrimitiveRoot ζ (p.1 ^ k) :=
    IsCyclotomicExtension.zeta_spec (p.1 ^ k) ℚ F
  let x : rationalCyclotomicField :=
    algebraMap F rationalCyclotomicField ζ
  have hζx : IsPrimitiveRoot x (p.1 ^ k) :=
    hζ.map_of_injective
      (algebraMap F rationalCyclotomicField).injective
  let y : K :=
    IntermediateField.inclusion hFK ζ
  have hy : y ^ (n : ℕ) = 1 := by
    apply Subtype.ext
    change x ^ (n : ℕ) = 1
    exact (hζx.pow_eq_one_iff_dvd _).2 h
  let a :=
    IsCyclotomicExtension.Rat.galEquivZMod
      (p.1 ^ k) F (σ.restrictNormal F)
  let b :=
    IsCyclotomicExtension.Rat.galEquivZMod
      (n : ℕ) K (σ.restrictNormal K)
  have ha :
      (σ.restrictNormal F) ζ =
        ζ ^ a.val.val := by
    exact
      IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
        (p.1 ^ k) F (σ.restrictNormal F) hζ.pow_eq_one
  have hb :
      (σ.restrictNormal K) y =
        y ^ b.val.val := by
    exact
      IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
        (n : ℕ) K (σ.restrictNormal K) hy
  change
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalCyclotomicCharacterPrimeProduct σ p) =
      ZMod.unitsMap h b
  calc
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalCyclotomicCharacterPrimeProduct σ p) =
        a := by
      simpa only [a, F, m] using
        rationalCyclotomicCharacterPrimeProduct_toZModPow σ p k
    _ = ZMod.unitsMap h b := by
      suffices x ^ a.val.val = x ^ b.val.val by
        rw [(hζx.isOfFinOrder (NeZero.ne _)).pow_inj_mod,
          ← hζx.eq_orderOf,
          ← ZMod.natCast_eq_natCast_iff',
          ZMod.natCast_val, ZMod.natCast_val,
          ZMod.cast_id] at this
        rwa [Units.ext_iff]
      calc
        x ^ a.val.val =
            algebraMap F rationalCyclotomicField
              (ζ ^ a.val.val) := by
          rw [map_pow]
        _ = algebraMap F rationalCyclotomicField
              ((σ.restrictNormal F) ζ) := by
          rw [ha]
        _ = σ x :=
          AlgEquiv.restrictNormal_commutes σ F ζ
        _ = algebraMap K rationalCyclotomicField
              ((σ.restrictNormal K) y) :=
          (AlgEquiv.restrictNormal_commutes σ K y).symm
        _ = algebraMap K rationalCyclotomicField
              (y ^ b.val.val) := by
          rw [hb]
        _ = x ^ b.val.val := by
          rw [map_pow]
          congr 1

theorem rationalCyclotomicCharacterPrimeProduct_injective :
    Function.Injective rationalCyclotomicCharacterPrimeProduct := by
  intro σ τ hστ
  have hrestrict (n : ℕ+) :
      σ.restrictNormal (rationalCyclotomicLevel n) =
        τ.restrictNormal (rationalCyclotomicLevel n) := by
    let K := rationalCyclotomicLevel n
    apply
      (IsCyclotomicExtension.Rat.galEquivZMod
        (n : ℕ) K).injective
    apply Units.ext
    let e :=
      ZMod.equivPi (n := (n : ℕ)) n.2.ne'
    apply e.injective
    funext q
    have hqPrime : q.1.Prime :=
      Nat.prime_of_mem_primeFactors q.2
    let p : Nat.Primes := ⟨q.1, hqPrime⟩
    let k := (n : ℕ).factorization q.1
    have hpow :
        p.1 ^ k ∣ (n : ℕ) :=
      (hqPrime.pow_dvd_iff_le_factorization n.2.ne').2 le_rfl
    have hpCoordinate :=
      congrArg (fun z => z p) hστ
    have hpReduction :=
      congrArg (Units.map (PadicInt.toZModPow k).toMonoidHom)
        hpCoordinate
    rw [
      rationalCyclotomicCharacterPrimeProduct_toZModPow_of_dvd
        σ p k n hpow,
      rationalCyclotomicCharacterPrimeProduct_toZModPow_of_dvd
        τ p k n hpow] at hpReduction
    have heval (z : ZMod (n : ℕ)) :
        e z q =
          ZMod.castHom hpow (ZMod (p.1 ^ k)) z := by
      change
        ((Pi.evalRingHom
            (fun r : (n : ℕ).primeFactors =>
              ZMod (r.1 ^ (n : ℕ).factorization r.1)) q).comp
          e.toRingHom) z =
            ZMod.castHom hpow (ZMod (p.1 ^ k)) z
      exact RingHom.congr_fun (Subsingleton.elim _ _) z
    rw [heval, heval]
    simpa only [p, k, ZMod.unitsMap_val,
      ZMod.castHom_apply] using
      congrArg
        (fun u : (ZMod (p.1 ^ k))ˣ =>
          (u : ZMod (p.1 ^ k)))
        hpReduction
  let E : IntermediateField ℚ rationalCyclotomicField :=
    { AlgHom.equalizer σ.toAlgHom τ.toAlgHom with
      inv_mem' := by
        intro x hx
        change σ x = τ x at hx
        change σ x⁻¹ = τ x⁻¹
        simpa only [map_inv₀] using congrArg Inv.inv hx }
  have hlevel (n : ℕ+) :
      rationalCyclotomicLevel n ≤ E := by
    intro x hx
    change σ x = τ x
    let y : rationalCyclotomicLevel n := ⟨x, hx⟩
    calc
      σ x =
          algebraMap (rationalCyclotomicLevel n)
            rationalCyclotomicField
            ((σ.restrictNormal
              (rationalCyclotomicLevel n)) y) :=
        (AlgEquiv.restrictNormal_commutes σ
          (rationalCyclotomicLevel n) y).symm
      _ = algebraMap (rationalCyclotomicLevel n)
            rationalCyclotomicField
            ((τ.restrictNormal
              (rationalCyclotomicLevel n)) y) := by
        rw [hrestrict n]
      _ = τ x :=
        AlgEquiv.restrictNormal_commutes τ
          (rationalCyclotomicLevel n) y
  have hE : E = ⊤ := by
    apply top_unique
    rw [← iSup_rationalCyclotomicLevel]
    exact iSup_le hlevel
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ E := by
    rw [hE]
    trivial
  change x ∈ AlgHom.equalizer σ.toAlgHom τ.toAlgHom at hx
  exact (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom x).mp hx

theorem rationalCyclotomicCharacter_injective :
    Function.Injective rationalCyclotomicCharacter := by
  intro σ τ hστ
  apply rationalCyclotomicCharacterPrimeProduct_injective
  have h :=
    congrArg
      (fun u : ZHatˣ =>
        zHatUnitsContinuousMulEquivPrimeProduct u)
      hστ
  simpa [rationalCyclotomicCharacter] using h

theorem rationalCyclotomicCharacter_surjective :
    Function.Surjective rationalCyclotomicCharacter := by
  intro u
  let τ (n : ℕ+) :
      rationalCyclotomicLevel n ≃ₐ[ℚ]
        rationalCyclotomicLevel n :=
    (IsCyclotomicExtension.Rat.galEquivZMod
      (n : ℕ) (rationalCyclotomicLevel n)).symm
        (Units.map
          (zHatReductionRingHom (n : ℕ) n.2) u)
  let C (n : ℕ+) :
      Set
        (rationalCyclotomicField ≃ₐ[ℚ]
          rationalCyclotomicField) :=
    {σ |
      σ.restrictNormal (rationalCyclotomicLevel n) = τ n}
  have hclosed (n : ℕ+) : IsClosed (C n) := by
    let : FiniteDimensional ℚ (rationalCyclotomicLevel n) :=
      IsCyclotomicExtension.finiteDimensional
        {(n : ℕ)} ℚ (rationalCyclotomicLevel n)
    change IsClosed
      {σ :
          rationalCyclotomicField ≃ₐ[ℚ]
            rationalCyclotomicField |
        σ.restrictNormal (rationalCyclotomicLevel n) = τ n}
    refine @isClosed_eq
      (rationalCyclotomicLevel n ≃ₐ[ℚ]
        rationalCyclotomicLevel n)
      (rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField)
      inferInstance inferInstance krullTopology_t2
      _ _ ?_ ?_
    · exact
        InfiniteGalois.restrictNormalHom_continuous
          (k := ℚ) (K := rationalCyclotomicField)
          (rationalCyclotomicLevel n)
    · exact continuous_const
  have hfip (s : Finset ℕ+) :
      (⋂ n ∈ s, C n).Nonempty := by
    let N : ℕ+ :=
      ⟨∏ n ∈ s, (n : ℕ),
        Finset.prod_pos fun n _ => n.2⟩
    obtain ⟨σ, hσN⟩ :=
      (AlgEquiv.restrictNormalHom_surjective
        (F := ℚ)
        (K₁ := rationalCyclotomicLevel N)
        (E := rationalCyclotomicField)) (τ N)
    refine ⟨σ, ?_⟩
    rw [Set.mem_iInter₂]
    intro n hn
    have hnN : (n : ℕ) ∣ (N : ℕ) := by
      change
        (n : ℕ) ∣
          ∏ m ∈ s, (m : ℕ)
      exact
        Finset.dvd_prod_of_mem
          (fun m : ℕ+ => (m : ℕ)) hn
    let F := rationalCyclotomicLevel n
    let K := rationalCyclotomicLevel N
    have hFK : F ≤ K :=
      rationalCyclotomicLevel_mono hnN
    let algFK : Algebra F K :=
      RingHom.toAlgebra
        (IntermediateField.inclusion hFK).toRingHom
    let : SMul F K :=
      @Algebra.toSMul F K _ _ algFK
    let : Algebra F K := algFK
    let : IsScalarTower ℚ F K :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower ℚ F rationalCyclotomicField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower ℚ K rationalCyclotomicField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower F K rationalCyclotomicField :=
      IsScalarTower.of_algebraMap_eq' rfl
    have hτ :
        (AlgEquiv.restrictNormalHom F) (τ N) = τ n := by
      apply
        (IsCyclotomicExtension.Rat.galEquivZMod
          (n : ℕ) F).injective
      change
        IsCyclotomicExtension.Rat.galEquivZMod
            (n : ℕ) F ((τ N).restrictNormal F) =
          IsCyclotomicExtension.Rat.galEquivZMod
            (n : ℕ) F (τ n)
      rw [
        IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply
          (N : ℕ) K F hnN (τ N)]
      simp only [K, F, τ, MulEquiv.apply_symm_apply]
      apply Units.ext
      change
        ZMod.castHom hnN (ZMod (n : ℕ))
            (zHatReduction (N : ℕ) N.2 (u : ZHat)) =
          zHatReduction (n : ℕ) n.2 (u : ZHat)
      exact
        zHatReduction_transition
          n.2 N.2 hnN (u : ZHat)
    change σ.restrictNormal F = τ n
    calc
      σ.restrictNormal F =
          (AlgEquiv.restrictNormalHom F)
            ((AlgEquiv.restrictNormalHom K) σ) :=
        IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply F K σ
      _ = (AlgEquiv.restrictNormalHom F) (τ N) := by
        have hσN' :
            (AlgEquiv.restrictNormalHom K) σ = τ N := by
          simpa only [K] using hσN
        exact congrArg
          (AlgEquiv.restrictNormalHom F)
          hσN'
      _ = τ n := hτ
  obtain ⟨σ, hσ⟩ :=
    CompactSpace.iInter_nonempty hclosed hfip
  refine ⟨σ, ?_⟩
  apply zHatUnitsContinuousMulEquivPrimeProduct.injective
  change
    zHatUnitsContinuousMulEquivPrimeProduct
        (zHatUnitsContinuousMulEquivPrimeProduct.symm
          (rationalCyclotomicCharacterPrimeProduct σ)) =
      zHatUnitsContinuousMulEquivPrimeProduct u
  rw [
    zHatUnitsContinuousMulEquivPrimeProduct.apply_symm_apply]
  funext p
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  let n : ℕ+ :=
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩
  have hσn : σ ∈ C n :=
    Set.mem_iInter.mp hσ n
  change
    σ.restrictNormal (rationalCyclotomicLevel n) =
      τ n at hσn
  have hleft :=
    rationalCyclotomicCharacterPrimeProduct_toZModPow
      σ p k
  rw [hσn] at hleft
  change
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalCyclotomicCharacterPrimeProduct σ p) =
      (IsCyclotomicExtension.Rat.galEquivZMod
        (n : ℕ) (rationalCyclotomicLevel n))
        ((IsCyclotomicExtension.Rat.galEquivZMod
          (n : ℕ) (rationalCyclotomicLevel n)).symm
          (Units.map
            (zHatReductionRingHom (n : ℕ) n.2).toMonoidHom u))
      at hleft
  rw [MulEquiv.apply_symm_apply] at hleft
  have hright :
      Units.map (PadicInt.toZModPow k).toMonoidHom
          (zHatUnitsContinuousMulEquivPrimeProduct u p) =
        Units.map
          (zHatReductionRingHom
            (p.1 ^ k) (pow_pos p.2.pos k)) u := by
    apply Units.ext
    change
      PadicInt.toZModPow k
          (zHatUnitsContinuousMulEquivPrimeProduct u p :
            ℤ_[p.1]) =
        zHatReduction (p.1 ^ k)
          (pow_pos p.2.pos k) (u : ZHat)
    rw [
      zHatUnitsContinuousMulEquivPrimeProduct_coe_apply]
    simpa only [RingHom.comp_apply, zHatPadicReduction,
      zHatReductionRingHom_apply] using
      RingHom.congr_fun
        (toZModPow_zHatToPadicInt p k) (u : ZHat)
  exact
    congrArg
      (fun z : (ZMod (p.1 ^ k))ˣ =>
        (z : ZMod (p.1 ^ k)))
      (hleft.trans hright.symm)

noncomputable def rationalCyclotomicCharacterContinuousMulEquiv :
    (rationalCyclotomicField ≃ₐ[ℚ]
      rationalCyclotomicField) ≃ₜ* ZHatˣ :=
  let e :=
    MulEquiv.ofBijective
      rationalCyclotomicCharacter.toMonoidHom
      ⟨rationalCyclotomicCharacter_injective,
        rationalCyclotomicCharacter_surjective⟩
  ContinuousMulEquiv.mk'
    (rationalCyclotomicCharacter.continuous_toFun.homeoOfEquivCompactToT2
      (f := e.toEquiv))
    e.map_mul

@[simp]
theorem
    zHatUnitsContinuousMulEquivPrimeProduct_rationalCyclotomicCharacter
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField)
    (p : Nat.Primes) :
    zHatUnitsContinuousMulEquivPrimeProduct
        (rationalCyclotomicCharacterContinuousMulEquiv σ) p =
      rationalCyclotomicCharacterPrimeProduct σ p := by
  change
    zHatUnitsContinuousMulEquivPrimeProduct
        (rationalCyclotomicCharacter σ) p =
      rationalCyclotomicCharacterPrimeProduct σ p
  have h :=
    zHatUnitsContinuousMulEquivPrimeProduct.apply_symm_apply
      (rationalCyclotomicCharacterPrimeProduct σ)
  exact congrFun h p

end KummerTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.PrimeOrderFixedField
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification

section PrimeOrderConstruction

variable {K L : Type}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]


theorem exists_prime_order_automorphism_of_one_lt_finrank
    (hdegree : 1 < Module.finrank K L) :
    ∃ (p : ℕ) (σ : (L ≃ₐ[K] L)),
      p.Prime ∧ orderOf σ = p := by
  have hcard : 1 < Nat.card (L ≃ₐ[K] L) := by
    rw [IsGalois.card_aut_eq_finrank K L]
    exact hdegree
  let : Nontrivial (L ≃ₐ[K] L) :=
    Finite.one_lt_card_iff_nontrivial.mp hcard
  exact exists_element_of_prime_order (L ≃ₐ[K] L)

noncomputable def fixedFieldPrime
    (hdegree : 1 < Module.finrank K L) : ℕ :=
  (exists_prime_order_automorphism_of_one_lt_finrank
    (K := K) (L := L) hdegree).choose

noncomputable def primeOrderAutomorphism
    (hdegree : 1 < Module.finrank K L) : (L ≃ₐ[K] L) :=
  (exists_prime_order_automorphism_of_one_lt_finrank
    (K := K) (L := L) hdegree).choose_spec.choose

theorem fixedFieldPrime_prime
    (hdegree : 1 < Module.finrank K L) :
    (fixedFieldPrime
      (K := K) (L := L) hdegree).Prime :=
  (exists_prime_order_automorphism_of_one_lt_finrank
    (K := K) (L := L) hdegree).choose_spec.choose_spec.1

theorem primeOrderAutomorphism_orderOf
    (hdegree : 1 < Module.finrank K L) :
    orderOf
        (primeOrderAutomorphism
          (K := K) (L := L) hdegree) =
      fixedFieldPrime
        (K := K) (L := L) hdegree :=
  (exists_prime_order_automorphism_of_one_lt_finrank
    (K := K) (L := L) hdegree).choose_spec.choose_spec.2

noncomputable def primeOrderSubgroup
    (hdegree : 1 < Module.finrank K L) :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.zpowers
    (primeOrderAutomorphism
      (K := K) (L := L) hdegree)

theorem primeOrderSubgroup_card
    (hdegree : 1 < Module.finrank K L) :
    Nat.card
        (primeOrderSubgroup
          (K := K) (L := L) hdegree) =
      fixedFieldPrime
        (K := K) (L := L) hdegree := by
  rw [primeOrderSubgroup, Nat.card_zpowers,
    primeOrderAutomorphism_orderOf]

noncomputable def primeOrderFixedField
    (hdegree : 1 < Module.finrank K L) :
    IntermediateField K L :=
  IntermediateField.fixedField
    (primeOrderSubgroup
      (K := K) (L := L) hdegree)

noncomputable instance primeOrderFixedField_isGalois
    (hdegree : 1 < Module.finrank K L) :
    IsGalois
      (primeOrderFixedField
        (K := K) (L := L) hdegree)
      L := by
  unfold primeOrderFixedField
  exact
    IsGalois.of_fixed_field L
      (primeOrderSubgroup
        (K := K) (L := L) hdegree)

theorem primeOrderFixedField_finrank
    (hdegree : 1 < Module.finrank K L) :
    Module.finrank
        (primeOrderFixedField
          (K := K) (L := L) hdegree)
        L =
      fixedFieldPrime
        (K := K) (L := L) hdegree := by
  unfold primeOrderFixedField
  rw [IntermediateField.finrank_fixedField_eq_card,
    primeOrderSubgroup_card]

noncomputable instance primeOrderFixedField_isCyclic
    (hdegree : 1 < Module.finrank K L) :
    IsCyclic
      (L ≃ₐ[
        primeOrderFixedField
          (K := K) (L := L) hdegree] L) := by
  let P :=
    primeOrderSubgroup
      (K := K) (L := L) hdegree
  have hP : IsCyclic P := by
    dsimp [P, primeOrderSubgroup]
    exact
      Subgroup.isCyclic_zpowers
        (primeOrderAutomorphism
          (K := K) (L := L) hdegree)
  exact
    (IntermediateField.subgroupEquivAlgEquiv P).isCyclic.mp
      hP

theorem primeOrderFixedField_card_aut
    (hdegree : 1 < Module.finrank K L) :
    Nat.card
        (L ≃ₐ[
          primeOrderFixedField
            (K := K) (L := L) hdegree] L) =
      fixedFieldPrime
        (K := K) (L := L) hdegree := by
  rw [IsGalois.card_aut_eq_finrank,
    primeOrderFixedField_finrank]

end PrimeOrderConstruction

section FinitePlaceAscent

variable {K M : Type}
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Algebra K M]

def FinitePlaceLiesAbove
    (v : HeightOneSpectrum (𝓞 K))
    (v' : HeightOneSpectrum (𝓞 M)) : Prop :=
  AbsoluteValue.Extends
    (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.adicAbv M v')

variable {L : Type}
    [Field L] [NumberField L]
    [Algebra K L] [Algebra M L]
    [IsScalarTower K M L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsGalois M L]

omit [NumberField L] [FiniteDimensional K L] in

theorem finitePlaceSplitsCompletely_over_intermediate_of_liesAbove
    (v : HeightOneSpectrum (𝓞 K))
    (v' : HeightOneSpectrum (𝓞 M))
    (hAbove : FinitePlaceLiesAbove (K := K) (M := M) v v')
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    FinitePlaceSplitsCompletely
      (K := M) (L := L) v' := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let vM :=
    NumberField.HeightOneSpectrum.adicAbv M v'
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let wM : AbsoluteValueExtension vM L :=
    chosenFinitePlaceExtension (L := L) v'
  let wK : AbsoluteValueExtension vK L :=
    { val := wM.1
      property := by
        intro x
        rw [IsScalarTower.algebraMap_apply K M L,
          wM.2]
        exact hAbove x }
  have hKbot :
      absoluteValueDecompositionGroup K wK.1 = ⊥ := by
    exact
      absoluteValueDecompositionGroup_eq_bot_independent_extension
        vK hvK
        (chosenFinitePlaceExtension (L := L) v)
        wK hsplit
  change
    absoluteValueDecompositionGroup M wM.1 = ⊥
  exact
    absoluteValueDecompositionGroup_eq_bot_over_intermediate
      (K := K) (M := M) (L := L)
      wM.1 hKbot

end FinitePlaceAscent

section PrimeOrderFinitePlaces

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField K] [NumberField L] in

theorem primeOrderFixedField_threeSeven_data
    (hdegree : 1 < Module.finrank K L) :
    let K' :=
      primeOrderFixedField
        (K := K) (L := L) hdegree
    let p :=
      fixedFieldPrime
        (K := K) (L := L) hdegree
    p.Prime ∧
      IsGalois K' L ∧
      IsCyclic (L ≃ₐ[K'] L) ∧
      Nat.card (L ≃ₐ[K'] L) = p := by
  dsimp
  exact
    ⟨fixedFieldPrime_prime
        (K := K) (L := L) hdegree,
      inferInstance,
      inferInstance,
      primeOrderFixedField_card_aut
        (K := K) (L := L) hdegree⟩

theorem finitePlaceSplitsCompletely_over_primeOrderFixedField_of_liesAbove
    (hdegree : 1 < Module.finrank K L)
    (v : HeightOneSpectrum (𝓞 K))
    (v' :
      HeightOneSpectrum
        (𝓞 (primeOrderFixedField
          (K := K) (L := L) hdegree)))
    (hAbove :
      FinitePlaceLiesAbove
        (K := K)
        (M := primeOrderFixedField
          (K := K) (L := L) hdegree)
        v v')
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    FinitePlaceSplitsCompletely
      (K := primeOrderFixedField
        (K := K) (L := L) hdegree)
      (L := L) v' := by
  exact
    finitePlaceSplitsCompletely_over_intermediate_of_liesAbove
      (K := K)
      (M := primeOrderFixedField
        (K := K) (L := L) hdegree)
      (L := L)
      v v' hAbove hsplit

end PrimeOrderFinitePlaces
end
end


-- ClassFieldTheory.KummerTheory.Concrete.FinitePlaceDecomposition
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory

noncomputable section

namespace KummerTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField K] [FiniteDimensional K L] in

theorem
    kummerRadicand_root_mem_decompositionFixedField_of_mem_nthPowerSubgroup
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : Kˣ) (beta : Lˣ)
    (hbeta :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom a)
    (ha :
      Units.map
            (algebraMap K vK.Completion).toMonoidHom a ∈
        (powMonoidHom (n : ℕ) :
          vK.Completionˣ →* vK.Completionˣ).range) :
    (beta : L) ∈
      IntermediateField.fixedField
        (absoluteValueDecompositionGroup K w.1) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let C := vK.Completion
  let E := LocalizedCompletion vK w
  let toE :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let aC : Cˣ :=
    Units.map (algebraMap K C).toMonoidHom a
  have hbeta_val :
      (beta : L) ^ (n : ℕ) =
        algebraMap K L (a : K) := by
    simpa using congrArg Units.val hbeta
  obtain ⟨yC, hyC⟩ :=
    (MonoidHom.mem_range
      (G := Cˣ)).mp ha
  rw [powMonoidHom_apply] at hyC
  let betaE : Eˣ :=
    Units.map toE.toMonoidHom beta
  let yE : Eˣ :=
    Units.map (algebraMap C E).toMonoidHom yC
  have hbetaE :
      betaE ^ (n : ℕ) =
        Units.map (algebraMap C E).toMonoidHom aC := by
    apply Units.ext
    change
      toE (beta : L) ^ (n : ℕ) =
        algebraMap C E (algebraMap K C (a : K))
    calc
      toE (beta : L) ^ (n : ℕ) =
          toE ((beta : L) ^ (n : ℕ)) := by
        exact
          (map_pow toE (beta : L) (n : ℕ)).symm
      _ = toE (algebraMap K L (a : K)) := by
        rw [hbeta_val]
      _ = algebraMap C E (algebraMap K C (a : K)) :=
        AbsoluteValue.toAlgebraicLocalization_algebraMap
          vK w.1 w.2 (a : K)
  have hyE :
      yE ^ (n : ℕ) =
        Units.map (algebraMap C E).toMonoidHom aC := by
    calc
      yE ^ (n : ℕ) =
          Units.map (algebraMap C E).toMonoidHom
            (yC ^ (n : ℕ)) := by
        exact
          (map_pow
            (Units.map (algebraMap C E).toMonoidHom)
            yC (n : ℕ)).symm
      _ = Units.map (algebraMap C E).toMonoidHom aC := by
        rw [hyC]
  let q : Eˣ := betaE / yE
  have hq : q ^ (n : ℕ) = 1 :=
    KummerTheory.div_pow_eq_one_of_pow_eq_pow
      (hbetaE.trans hyE.symm)
  obtain ⟨zeta, hzeta_mem⟩ := hmu
  have hzeta :
      IsPrimitiveRoot zeta (n : ℕ) :=
    (mem_primitiveRoots n.pos).mp hzeta_mem
  have hzetaE :
      IsPrimitiveRoot
        (algebraMap C E (algebraMap K C zeta))
        (n : ℕ) :=
    (hzeta.map_of_injective
        (algebraMap K C).injective).map_of_injective
      (algebraMap C E).injective
  have hq_val :
      (q : E) ^ (n : ℕ) = 1 := by
    simpa using congrArg Units.val hq
  obtain ⟨i, _hi, hzetaq⟩ :=
    hzetaE.eq_pow_of_pow_eq_one hq_val
  have hbeta_base :
      toE (beta : L) ∈
        Set.range (algebraMap C E) := by
    refine
      ⟨(algebraMap K C zeta) ^ i * (yC : C), ?_⟩
    calc
      algebraMap C E
            ((algebraMap K C zeta) ^ i * (yC : C)) =
          (algebraMap C E (algebraMap K C zeta)) ^ i *
            algebraMap C E (yC : C) := by
        rw [map_mul, map_pow]
      _ = (q : E) * (yE : E) := by
        rw [hzetaq]
        rfl
      _ = toE (beta : L) := by
        simpa [betaE] using
          congrArg Units.val
            (show q * yE = betaE by simp [q])
  have hcomap :
      (beta : L) ∈
        ((algebraMap C E).fieldRange).comap toE :=
    hbeta_base
  rw [
    localizedCompletion_baseField_comap_eq_fixedField_decompositionGroup
      vK hvK w] at hcomap
  simpa [C, E, toE] using hcomap

omit [FiniteDimensional K L] in

theorem
    finitePlaceKummerRadicand_mem_nthPowerSubgroup_iff_root_mem_decompositionFixedField
    (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : Kˣ) (beta : Lˣ)
    (hbeta :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom a) :
    Units.map
          (algebraMap K (v.adicCompletion K)).toMonoidHom a ∈
        (powMonoidHom (n : ℕ) :
          (v.adicCompletion K)ˣ →*
            (v.adicCompletion K)ˣ).range ↔
      (beta : L) ∈
        IntermediateField.fixedField
          (absoluteValueDecompositionGroup K
            (chosenFinitePlaceExtension (L := L) v).1) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let C := vK.Completion
  let E := LocalizedCompletion vK w
  let toE :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let e :
      Cˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let aC : Cˣ :=
    Units.map (algebraMap K C).toMonoidHom a
  have he_base (u : Kˣ) :
      e (Units.map (algebraMap K C).toMonoidHom u) =
        Units.map
          (algebraMap K (v.adicCompletion K)).toMonoidHom u := by
    apply Units.ext
    let x : WithAbs vK :=
      (WithAbs.equiv vK).symm (u : K)
    change finitePlaceCompletionRingHom v (algebraMap K C (u : K)) = _
    rw [AbsoluteValue.Completion.algebraMap_def]
    change
      finitePlaceCompletionRingHom v (x : C) =
        algebraMap K (v.adicCompletion K) (u : K)
    rw [finitePlaceCompletionRingHom_coe]
    rfl
  have hbeta_val :
      (beta : L) ^ (n : ℕ) =
        algebraMap K L (a : K) := by
    simpa using congrArg Units.val hbeta
  constructor
  · intro ha
    apply
      kummerRadicand_root_mem_decompositionFixedField_of_mem_nthPowerSubgroup
        (K := K) (L := L) vK hvK w n hmu a beta hbeta
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mp ha
    rw [powMonoidHom_apply] at hy
    apply
      (MonoidHom.mem_range
        (G := Cˣ)).mpr
    refine ⟨e.symm y, ?_⟩
    rw [powMonoidHom_apply]
    apply e.injective
    calc
      e ((e.symm y) ^ (n : ℕ)) =
          (e (e.symm y)) ^ (n : ℕ) :=
        map_pow e (e.symm y) (n : ℕ)
      _ = y ^ (n : ℕ) := by
        rw [e.apply_symm_apply]
      _ =
          Units.map
            (algebraMap K
              (v.adicCompletion K)).toMonoidHom a := hy
      _ = e aC := (he_base a).symm
  · intro hfixed
    have hcomap :
        (beta : L) ∈
          ((algebraMap C E).fieldRange).comap toE := by
      rw [
        localizedCompletion_baseField_comap_eq_fixedField_decompositionGroup
          vK hvK w]
      simpa [vK, w] using hfixed
    change
      toE (beta : L) ∈ Set.range (algebraMap C E)
      at hcomap
    obtain ⟨y, hy⟩ := hcomap
    have hy_ne : y ≠ 0 := by
      intro hy_zero
      have hbeta_zero : (beta : L) = 0 := by
        apply toE.injective
        calc
          toE (beta : L) =
              algebraMap C E y := hy.symm
          _ = 0 := by rw [hy_zero, map_zero]
          _ = toE 0 := (map_zero toE).symm
      exact beta.ne_zero hbeta_zero
    let yC : Cˣ := Units.mk0 y hy_ne
    have hyC : yC ^ (n : ℕ) = aC := by
      apply Units.ext
      apply (algebraMap C E).injective
      change
        algebraMap C E (y ^ (n : ℕ)) =
          algebraMap C E (algebraMap K C (a : K))
      calc
        algebraMap C E (y ^ (n : ℕ)) =
            (algebraMap C E y) ^ (n : ℕ) := by
          exact
            map_pow (algebraMap C E) y (n : ℕ)
        _ = toE (beta : L) ^ (n : ℕ) := by
          rw [hy]
        _ = toE ((beta : L) ^ (n : ℕ)) := by
          exact
            (map_pow toE (beta : L) (n : ℕ)).symm
        _ = toE (algebraMap K L (a : K)) := by
          rw [hbeta_val]
        _ = algebraMap C E (algebraMap K C (a : K)) :=
          AbsoluteValue.toAlgebraicLocalization_algebraMap
            vK w.1 w.2 (a : K)
    apply
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mpr
    refine ⟨e yC, ?_⟩
    rw [powMonoidHom_apply]
    calc
      (e yC) ^ (n : ℕ) =
          e (yC ^ (n : ℕ)) := by
        exact
          (map_pow e yC (n : ℕ)).symm
      _ = e aC := by rw [hyC]
      _ =
          Units.map
            (algebraMap K
              (v.adicCompletion K)).toMonoidHom a :=
        he_base a

end KummerTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicTorsionFixedField
section
noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open scoped IsMulCommutative
open KummerTheory
open ClassFormation

public noncomputable def rationalCyclotomicTorsionRestrictionEquiv :
    (rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) ⧸
        rationalCyclotomicTorsionClosure.toSubgroup ≃ₜ*
      (rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
        rationalCyclotomicTorsionFixedField) := by
  let _ : T2Space
      (rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
        rationalCyclotomicTorsionFixedField) :=
    krullTopology_t2
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivOfCompactToT2
      (InfiniteGalois.normalAutEquivQuotient
        (k := ℚ) (K := rationalCyclotomicField)
        rationalCyclotomicTorsionClosure)
      (by
        rw [←
          QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
        exact
          InfiniteGalois.restrictNormalHom_continuous
            rationalCyclotomicTorsionFixedField)

noncomputable def rationalCyclotomicTorsionFixedFieldGalEquivZHat :
    (rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
      rationalCyclotomicTorsionFixedField) ≃ₜ*
        Multiplicative ZHat := by
  exact rationalCyclotomicTorsionRestrictionEquiv.symm.trans <|
    torsionQuotientEquivOfZHatMulDecomposition
      (rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField)
      CyclotomicFinitePart
      (rationalCyclotomicCharacterContinuousMulEquiv.trans
        zHatUnitsDecomposition)
      dense_torsion_cyclotomicFinitePart

theorem rationalCyclotomicTorsionRestrictionEquiv_apply_mk
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionRestrictionEquiv
        (QuotientGroup.mk σ) =
      AlgEquiv.restrictNormalHom
        rationalCyclotomicTorsionFixedField σ := by
  exact
    InfiniteGalois.normalAutEquivQuotient_apply
      rationalCyclotomicTorsionClosure σ

theorem rationalCyclotomicTorsionRestrictionEquiv_symm_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionRestrictionEquiv.symm
        (AlgEquiv.restrictNormalHom
          rationalCyclotomicTorsionFixedField σ) =
      QuotientGroup.mk σ := by
  apply rationalCyclotomicTorsionRestrictionEquiv.symm_apply_eq.mpr
  exact (rationalCyclotomicTorsionRestrictionEquiv_apply_mk σ).symm

theorem rationalCyclotomicTorsionCoordinate_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    torsionQuotientEquivOfZHatMulDecomposition
        (rationalCyclotomicField ≃ₐ[ℚ]
          rationalCyclotomicField)
        CyclotomicFinitePart
        (rationalCyclotomicCharacterContinuousMulEquiv.trans
          zHatUnitsDecomposition)
        dense_torsion_cyclotomicFinitePart
        (rationalCyclotomicTorsionRestrictionEquiv.symm
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicTorsionFixedField σ)) =
      (zHatUnitsDecomposition
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1 := by
  rw [rationalCyclotomicTorsionRestrictionEquiv_symm_restrictNormal]
  exact
    torsionQuotientEquivOfZHatMulDecomposition_mk
      (rationalCyclotomicField ≃ₐ[ℚ] rationalCyclotomicField)
      CyclotomicFinitePart
      (rationalCyclotomicCharacterContinuousMulEquiv.trans
        zHatUnitsDecomposition)
      dense_torsion_cyclotomicFinitePart σ

@[simp]
theorem
    rationalCyclotomicTorsionFixedFieldGalEquivZHat_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionFixedFieldGalEquivZHat
        (AlgEquiv.restrictNormalHom
          rationalCyclotomicTorsionFixedField σ) =
      (zHatUnitsDecomposition
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1 := by
  change
    torsionQuotientEquivOfZHatMulDecomposition
        (rationalCyclotomicField ≃ₐ[ℚ]
          rationalCyclotomicField)
        CyclotomicFinitePart
        (rationalCyclotomicCharacterContinuousMulEquiv.trans
          zHatUnitsDecomposition)
        dense_torsion_cyclotomicFinitePart
        (rationalCyclotomicTorsionRestrictionEquiv.symm
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicTorsionFixedField σ)) =
      (zHatUnitsDecomposition
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1
  exact rationalCyclotomicTorsionCoordinate_restrictNormal σ

end Reciprocity
end GlobalClassFieldTheory
end
end

