import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book114GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book115GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book116GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianConductorExactness
section
open scoped NumberField Classical NumberField.LiesOver

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open LocalClassFieldTheory LocalFieldTheory
open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

private theorem
    finitePlaceIdeleClass_mem_normRange_of_mem_narrowFiniteHigherUnit
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup v
        (ideleClassNormNarrowFiniteConductor
          (K := K) (L := L) v)) :
    IdeleGroup.finitePlaceIdeleClass v x ∈
      (OrdinaryIdeleClass.normToBase K L).range := by
  apply
    ideleClassNorm_narrowFiniteConductor_isDefiningModulus
      (K := K) (L := L)
  apply
    RayClass.localHigherUnitClassSubgroup_le_congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor
          (K := K) (L := L))) v
  refine ⟨x, ?_, rfl⟩
  change
    x ∈ RayClass.localHigherUnitGroup v
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L) v)
  exact hx

private theorem
    narrowFiniteHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.localHigherUnitGroup v
        (ideleClassNormNarrowFiniteConductor
          (K := K) (L := L) v) ≤
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  intro x hx
  apply
    (Reciprocity.chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm
      (K := K) (L := L) v x).1
  have hglobal :
      Reciprocity.globalNormResidueMonoidHom K L
          (IdeleGroup.finitePlaceIdeleClass v x) = 1 :=
    (Reciprocity.globalNormResidueMonoidHom_eq_one_iff
      K L (IdeleGroup.finitePlaceIdeleClass v x)).2
      (finitePlaceIdeleClass_mem_normRange_of_mem_narrowFiniteHigherUnit
        (K := K) (L := L) v x hx)
  have hcompat :
      Reciprocity.globalNormResidueMonoidHom K L
          (IdeleGroup.finitePlaceIdeleClass v x) =
        Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v x :=
    DFunLike.congr_fun
      (Reciprocity.globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
        (K := K) (L := L) v) x
  exact hcompat.symm.trans hglobal

theorem ideleClassNormDefiningModulus_le_narrowFiniteConductor :
    ideleClassNormDefiningModulus (K := K) (L := L) ≤
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) := by
  exact
    ideleClassNormDefiningModulus_le_of_localHigherUnitGroup_le
      (K := K) (L := L)
      (ideleClassNormNarrowFiniteConductor (K := K) (L := L))
      (narrowFiniteHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L))

theorem ideleClassNorm_narrowFiniteConductor_eq_normDefiningModulus :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
      ideleClassNormDefiningModulus (K := K) (L := L) :=
  le_antisymm
    (ideleClassNorm_narrowFiniteConductor_le_normDefiningModulus
      (K := K) (L := L))
    (ideleClassNormDefiningModulus_le_narrowFiniteConductor
      (K := K) (L := L))

theorem
    ideleClassNorm_narrowFiniteConductor_apply_eq_chosenLocalConductorExponent
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) v =
      ideleClassNormChosenFinitePlaceLocalConductorExponent
        (K := K) (L := L) v := by
  calc
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) v =
        ideleClassNormDefiningModulus (K := K) (L := L) v := by
      rw [ideleClassNorm_narrowFiniteConductor_eq_normDefiningModulus]
    _ =
        ideleClassNormLocalHigherUnitExponent
          (K := K) (L := L) v :=
      ideleClassNormDefiningModulus_apply
        (K := K) (L := L) v
    _ =
        ideleClassNormChosenFinitePlaceLocalConductorExponent
          (K := K) (L := L) v :=
      ideleClassNormLocalHigherUnitExponent_eq_localConductorExponent
        (K := K) (L := L) v

theorem
    ideleClassNormDefiningModulus_support_eq_ramifiedBaseFinitePlaces :
    (ideleClassNormDefiningModulus
        (K := K) (L := L)).support =
      ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
  ext v
  rw [
    mem_ideleClassNormDefiningModulus_support_iff_not_chosenFinitePlaceIsUnramified,
    mem_ramifiedBaseFinitePlaces_iff]
  constructor
  · intro hramified
    let w :=
      chosenFinitePlaceExtension
        (L := L) v
    let W :=
      finitePlaceExtensionCentre
        (K := K) (L := L) v w
    refine
      ⟨W,
        finitePlaceExtensionCentre_liesOver
          (K := K) (L := L) v w, ?_⟩
    intro hW
    exact
      hramified
        (chosenFinitePlaceIsUnramified_of_isUnramifiedAt
          (K := K) (L := L) v hW)
  · rintro ⟨P, hP, hP_ramified⟩ hchosen
    apply hP_ramified
    apply
      isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified
        (K := K) (L := L) v P
    · apply HeightOneSpectrum.ext
      exact hP.over.symm
    · exact hchosen

theorem
    ideleClassNormDefiningModulus_eq_zero_iff_ramifiedBaseFinitePlaces_eq_empty :
    ideleClassNormDefiningModulus (K := K) (L := L) = 0 ↔
      ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅ := by
  rw [
    ← Finsupp.support_eq_empty,
    ideleClassNormDefiningModulus_support_eq_ramifiedBaseFinitePlaces]

theorem
    ideleClassNormDefiningModulus_eq_zero_iff_all_finitePlaces_unramified :
    ideleClassNormDefiningModulus (K := K) (L := L) = 0 ↔
      ∀ P : HeightOneSpectrum (𝓞 L),
        Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := by
  rw [
    ideleClassNormDefiningModulus_eq_zero_iff_ramifiedBaseFinitePlaces_eq_empty]
  constructor
  · intro hempty P
    by_contra hP
    have hramified :
        finitePlaceBelow (K := K) P ∈
          ramifiedBaseFinitePlaces
            (K := K) (L := L) := by
      rw [mem_ramifiedBaseFinitePlaces_iff]
      refine ⟨P, ?_, hP⟩
      exact ⟨by simp only [finitePlaceBelow_asIdeal]⟩
    exact
      (Finset.eq_empty_iff_forall_notMem.mp hempty
        (finitePlaceBelow (K := K) P)) hramified
  · intro hunramified
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    rw [mem_ramifiedBaseFinitePlaces_iff] at hv
    obtain ⟨P, _hP, hP_ramified⟩ := hv
    exact hP_ramified (hunramified P)

theorem
    ideleClassNorm_narrowFiniteConductor_support_eq_ramifiedBaseFinitePlaces :
    (ideleClassNormNarrowFiniteConductor
      (K := K) (L := L)).support =
      ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
  rw [
    ideleClassNorm_narrowFiniteConductor_eq_normDefiningModulus,
    ideleClassNormDefiningModulus_support_eq_ramifiedBaseFinitePlaces]

theorem
    ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) = 0 ↔
      ∀ P : HeightOneSpectrum (𝓞 L),
        Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := by
  rw [
    ideleClassNorm_narrowFiniteConductor_eq_normDefiningModulus,
    ideleClassNormDefiningModulus_eq_zero_iff_all_finitePlaces_unramified]

omit [FiniteDimensional K L] in

private theorem infiniteTensorNormSubgroup_ne_top_of_isRamified
    (v : InfinitePlace K)
    (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hramified : w.IsRamified K) :
    infiniteTensorNormSubgroup
      (K := K) (L := L) v ≠ ⊤ := by
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [
    infiniteTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v w hw]
  have hvReal : v.IsReal := by
    rw [← hw]
    exact hramified.isReal
  let eRealField :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eRealUnits :
      v.Completionˣ ≃* ℝˣ :=
    Units.mapEquiv eRealField.toMulEquiv
  have hwComplex : w.IsComplex :=
    hramified.isComplex
  let eComplexField :
      w.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex
      hwComplex
  let eComplexUnits :
      w.Completionˣ ≃* ℂˣ :=
    Units.mapEquiv eComplexField.toMulEquiv
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding w)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      w hvReal
  have hCompletionCompatible :
      RingHom.comp (algebraMap ℝ ℂ) eRealField =
        RingHom.comp eComplexField
          (algebraMap v.Completion w.Completion) := by
    ext x
    change
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal hvReal x : ℂ) =
        InfinitePlace.Completion.extensionEmbedding w
          ((algebraMap v.Completion w.Completion) x)
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
    exact
      (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
        w (v := v)).symm
  have hCompletionCompatibleSymm :=
    LocalClassFieldTheory.ringEquiv_compat_symm
      eRealField eComplexField hCompletionCompatible
  have hRealComplexNormTransport :
      (localNormSubgroup ℝ ℂ).map
          eRealUnits.symm.toMonoidHom =
        localNormSubgroup
          v.Completion w.Completion := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨eComplexUnits.symm z, ?_⟩
      exact
        (LocalClassFieldTheory.normUnits_map_ringEquiv
          eRealField.symm eComplexField.symm
          hCompletionCompatibleSymm z).symm
    · rintro ⟨z, rfl⟩
      refine
        ⟨normUnits ℝ ℂ (eComplexUnits z),
          ⟨eComplexUnits z, rfl⟩, ?_⟩
      calc
        eRealUnits.symm
            (normUnits ℝ ℂ (eComplexUnits z)) =
            normUnits v.Completion w.Completion
              (eComplexUnits.symm (eComplexUnits z)) := by
          exact
            LocalClassFieldTheory.normUnits_map_ringEquiv
              eRealField.symm eComplexField.symm
              hCompletionCompatibleSymm
              (eComplexUnits z)
        _ = normUnits v.Completion w.Completion z := by
          rw [eComplexUnits.symm_apply_apply]
  have hNegativeOne :
      (-1 : ℝˣ) ∉ localNormSubgroup ℝ ℂ := by
    rw [
      ← LocalClassFieldTheory.realUnitsSign_ker_eq_complexNormSubgroup,
      LocalClassFieldTheory.mem_realUnitsSign_ker_iff]
    norm_num
  intro htop
  have hx :
      eRealUnits.symm (-1 : ℝˣ) ∈
        localNormSubgroup v.Completion w.Completion := by
    rw [htop]
    exact Subgroup.mem_top _
  rw [← hRealComplexNormTransport] at hx
  obtain ⟨z, hz, hzEq⟩ := hx
  have hzNegativeOne : z = (-1 : ℝˣ) :=
    eRealUnits.symm.injective hzEq
  exact hNegativeOne (hzNegativeOne ▸ hz)

omit [FiniteDimensional K L] in

theorem infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn
    (v : InfinitePlace K) :
    infiniteTensorNormSubgroup
          (K := K) (L := L) v = ⊤ ↔
      v.IsUnramifiedIn L := by
  obtain ⟨w, hw⟩ :=
    InfinitePlace.comap_surjective
      (K := L) v
  have hUnramified :
      v.IsUnramifiedIn L ↔ w.IsUnramified K := by
    rw [← hw, InfinitePlace.isUnramifiedIn_comap]
  rw [hUnramified]
  constructor
  · intro htop
    by_contra hramified
    have hRamified : w.IsRamified K :=
      hramified
    exact
      (infiniteTensorNormSubgroup_ne_top_of_isRamified
        (K := K) (L := L) v w hw hRamified)
        htop
  · intro hunramified
    let : w.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
    rw [
      infiniteTensorNormSubgroup_eq_localNormSubgroup
        (K := K) (L := L) v w hw]
    apply top_unique
    intro x _
    refine
      ⟨Units.map
          (algebraMap
            v.Completion w.Completion).toMonoidHom x, ?_⟩
    apply Units.ext
    change
      Algebra.norm v.Completion
          (algebraMap v.Completion w.Completion
            (x : v.Completion)) =
        (x : v.Completion)
    rw [
      Algebra.norm_algebraMap,
      InfinitePlace.IsUnramified.finrank_eq_one
        v hunramified,
      pow_one]

theorem ideleClassNormFullConductor_infinitePart_eq_realRamificationLocus :
    (ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductor.infinitePart =
      (Finset.univ.filter fun v : RayClass.RealPlace K =>
        ¬ v.1.IsUnramifiedIn L) := by
  classical
  ext v
  change
    v ∈ (ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductorInfinitePart ↔
      v ∈ (Finset.univ.filter fun w : RayClass.RealPlace K =>
        ¬ w.1.IsUnramifiedIn L)
  rw [ConductorialSubgroup.mem_fullConductorInfinitePart_iff,
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change
    (¬ (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤
        (OrdinaryIdeleClass.normToBase K L).range) ↔
      ¬ v.1.IsUnramifiedIn L
  apply not_congr
  calc
    (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤
          (OrdinaryIdeleClass.normToBase K L).range ↔
        infiniteTensorNormSubgroup
            (K := K) (L := L) v.1 = ⊤ := by
      constructor
      · intro hRange
        apply top_unique
        intro x _hx
        apply
          (Reciprocity.infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff
            (K := K) (L := L) v.1 x).1
        exact hRange ⟨x, rfl⟩
      · intro hTop
        rintro _ ⟨x, rfl⟩
        apply
          (Reciprocity.infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff
            (K := K) (L := L) v.1 x).2
        rw [hTop]
        exact Subgroup.mem_top x
    _ ↔ v.1.IsUnramifiedIn L :=
      infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn
        (K := K) (L := L) v.1

omit [FiniteDimensional K L] in

theorem
    infiniteTensorNormSubgroups_eq_top_iff_isUnramifiedAtInfinitePlaces :
    (∀ v : InfinitePlace K,
        infiniteTensorNormSubgroup
          (K := K) (L := L) v = ⊤) ↔
      IsUnramifiedAtInfinitePlaces K L := by
  constructor
  · intro htop
    exact
      ⟨fun w =>
        (infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn
          (K := K) (L := L)
          (w.comap (algebraMap K L))).1
          (htop (w.comap (algebraMap K L))) w rfl⟩
  · intro hunramified
    let : IsUnramifiedAtInfinitePlaces K L :=
      hunramified
    exact fun v =>
      infiniteTensorNormSubgroup_eq_top_of_isUnramifiedAtInfinitePlaces
        (K := K) (L := L) v

theorem
    ideleClassNorm_everywhereUnramified_iff_conductor_zero_and_infiniteNorms_top :
    ((∀ P : HeightOneSpectrum (𝓞 L),
          Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K L) ↔
      (ideleClassNormNarrowFiniteConductor
            (K := K) (L := L) = 0 ∧
        ∀ v : InfinitePlace K,
          infiniteTensorNormSubgroup
            (K := K) (L := L) v = ⊤) := by
  rw [
    ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified,
    infiniteTensorNormSubgroups_eq_top_iff_isUnramifiedAtInfinitePlaces]

end GlobalClassFields
end GlobalClassFieldTheory

namespace ClassFieldTheory

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

theorem abelianFullConductor_finiteExponent_eq_localConductorExponent
    (v : HeightOneSpectrum (𝓞 K)) :
    (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductor.finitePart v =
      GlobalClassFieldTheory.GlobalClassFields.ideleClassNormChosenFinitePlaceLocalConductorExponent
        (K := K) (L := L) v := by
  change
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
        (K := K) (L := L) v = _
  exact
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_narrowFiniteConductor_apply_eq_chosenLocalConductorExponent
      (K := K) (L := L) v

theorem abelianFullConductor_finiteExponent_eq_zero_iff_unramified
    (v : HeightOneSpectrum (𝓞 K)) :
    (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductor.finitePart v = 0 ↔
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  rw [abelianFullConductor_finiteExponent_eq_localConductorExponent]
  rw [← GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent_eq_localConductorExponent
    (K := K) (L := L) v]
  exact
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v

theorem abelianFullConductor_mem_infinitePart_iff_realRamified
    (v : RayClass.RealPlace K) :
    v ∈
        (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
          (K := K) (L := L)).fullConductor.infinitePart ↔
      ¬ v.1.IsUnramifiedIn L := by
  rw [GlobalClassFieldTheory.GlobalClassFields.ideleClassNormFullConductor_infinitePart_eq_realRamificationLocus]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end ClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldUnramifiedMaximality
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

theorem isUnramifiedAtFinitePlaces_of_normRange_eq_bigHilbertNormSubgroup
    (hnorm :
      (OrdinaryIdeleClass.normToBase K L).range =
        bigHilbertClassFieldNormSubgroup (K := K)) :
    IsUnramifiedAtFinitePlaces K L := by
  apply
    (ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified
      (K := K) (L := L)).1
  show
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor = 0
  have hsub :
      ideleClassNormConductorialSubgroup (K := K) (L := L) =
        bigHilbertClassFieldConductorialSubgroup (K := K) :=
    Subtype.ext hnorm
  rw [hsub]
  exact bigHilbertClassField_narrowFiniteConductor (K := K)

theorem isUnramifiedAtFinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
    (hnorm :
      (OrdinaryIdeleClass.normToBase K L).range =
        smallHilbertClassFieldNormSubgroup (K := K)) :
    IsUnramifiedAtFinitePlaces K L := by
  apply
    (ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified
      (K := K) (L := L)).1
  show
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor = 0
  have hsub :
      ideleClassNormConductorialSubgroup (K := K) (L := L) =
        smallHilbertClassFieldConductorialSubgroup (K := K) :=
    Subtype.ext hnorm
  rw [hsub]
  exact smallHilbertClassField_narrowFiniteConductor (K := K)

theorem isUnramifiedAtInfinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
    (hnorm :
      (OrdinaryIdeleClass.normToBase K L).range =
        smallHilbertClassFieldNormSubgroup (K := K)) :
    IsUnramifiedAtInfinitePlaces K L := by
  apply
    (infiniteTensorNormSubgroups_eq_top_iff_isUnramifiedAtInfinitePlaces
      (K := K) (L := L)).1
  intro v
  apply top_unique
  intro x _hx
  apply
    (Reciprocity.infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff
        (K := K) (L := L) v x).1
  have hxSmall :
      IdeleGroup.infinitePlaceIdeleClass v x ∈
        smallHilbertClassFieldNormSubgroup (K := K) := by
    refine
      ⟨IdeleGroup.infinitePlaceIdele v x, ?_, rfl⟩
    apply Subgroup.mem_sup_left
    refine
      (FiniteIdeleGroup.mem_integralSubgroup_iff
        (IdeleGroup.infinitePlaceIdele v x).2).2 ?_
    intro w
    exact
      (IdeleGroup.infinitePlaceIdele_finiteComponent v w x).symm ▸
        (w.adicCompletionIntegers K).units.one_mem
  rw [hnorm]
  exact hxSmall

theorem isEverywhereUnramified_of_normRange_eq_smallHilbertNormSubgroup
    (hnorm :
      (OrdinaryIdeleClass.normToBase K L).range =
        smallHilbertClassFieldNormSubgroup (K := K)) :
    IsEverywhereUnramified K L where
  finitePlaces :=
    isUnramifiedAtFinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
      hnorm
  infinitePlaces :=
    isUnramifiedAtInfinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
      hnorm

omit [FiniteDimensional K L] [IsAbelianGalois K L] in
private theorem ramifiedBaseFinitePlaces_eq_empty_of_isUnramifiedAtFinitePlaces
    (hunramified : IsUnramifiedAtFinitePlaces K L) :
    ramifiedBaseFinitePlaces (K := K) (L := L) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨P, _hP, hP⟩ :=
    (mem_ramifiedBaseFinitePlaces_iff
      (K := K) (L := L) v).1 hv
  exact hP (hunramified P)

variable (K : Type) [Field K] [NumberField K]

theorem bigHilbertClassField_isUnramifiedAtFinitePlaces :
    IsUnramifiedAtFinitePlaces K (bigHilbertClassField K) := by
  apply
    isUnramifiedAtFinitePlaces_of_normRange_eq_bigHilbertNormSubgroup
      (K := K) (L := bigHilbertClassField K)
  exact bigHilbertClassField_ideleClassNorm_range_over_original

theorem smallHilbertClassField_isUnramifiedAtFinitePlaces :
    IsUnramifiedAtFinitePlaces K (smallHilbertClassField K) := by
  apply
    isUnramifiedAtFinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
      (K := K) (L := smallHilbertClassField K)
  exact smallHilbertClassField_ideleClassNorm_range_over_original

theorem smallHilbertClassField_isUnramifiedAtInfinitePlaces :
    IsUnramifiedAtInfinitePlaces K (smallHilbertClassField K) := by
  apply
    isUnramifiedAtInfinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
      (K := K) (L := smallHilbertClassField K)
  exact smallHilbertClassField_ideleClassNorm_range_over_original

theorem smallHilbertClassField_isEverywhereUnramified :
    IsEverywhereUnramified K (smallHilbertClassField K) :=
  isEverywhereUnramified_of_normRange_eq_smallHilbertNormSubgroup
    (smallHilbertClassField_ideleClassNorm_range_over_original
      (K := K))

theorem bigHilbertClassField_ramifiedBaseFinitePlaces_eq_empty :
    ramifiedBaseFinitePlaces
        (K := K) (L := bigHilbertClassField K) = ∅ := by
  exact
    ramifiedBaseFinitePlaces_eq_empty_of_isUnramifiedAtFinitePlaces
      (K := K) (L := bigHilbertClassField K)
      (bigHilbertClassField_isUnramifiedAtFinitePlaces K)

theorem smallHilbertClassField_ramifiedBaseFinitePlaces_eq_empty :
    ramifiedBaseFinitePlaces
        (K := K) (L := smallHilbertClassField K) = ∅ := by
  exact
    ramifiedBaseFinitePlaces_eq_empty_of_isUnramifiedAtFinitePlaces
      (K := K) (L := smallHilbertClassField K)
      (smallHilbertClassField_isUnramifiedAtFinitePlaces K)

end GlobalClassFields
end GlobalClassFieldTheory
end
end

