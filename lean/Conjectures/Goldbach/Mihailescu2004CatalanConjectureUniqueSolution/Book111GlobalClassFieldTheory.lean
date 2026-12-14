import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book106GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book107GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book108GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book109GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.TopologicalGlobalNormResidue
section
open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

noncomputable local instance topologicalNormResidueIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance topologicalNormResidueIdeleClassIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance topologicalNormResidueIdeleClassSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

noncomputable local instance topologicalNormResidueIdeleClassNormQuotientCommGroup
    (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E] :
    CommGroup (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
  QuotientGroup.Quotient.commGroup (OrdinaryIdeleClass.normToBase F E).range

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

theorem ideleClassNormQuotient_discreteTopology :
    DiscreteTopology
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) := by
  apply QuotientGroup.discreteTopology
  exact
    GlobalClassFields.ideleClassNorm_range_isOpen
      (K := K) (L := L)

noncomputable def globalNormResidueContinuousMulEquiv :
    (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) ≃ₜ*
      Gal(L / K) := by
  let : DiscreteTopology
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
    ideleClassNormQuotient_discreteTopology K L
  let e :
      (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃*
        Gal(L / K) :=
    AddEquiv.toMultiplicative
      (globalNormResidueEquiv K L)
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem globalNormResidueContinuousMulEquiv_apply
    (c :
      IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :
    globalNormResidueContinuousMulEquiv K L c =
      Additive.toMul
        (globalNormResidueEquiv K L
          (Additive.ofMul c)) := by
  rfl

noncomputable def globalReciprocityContinuousMulEquiv :
    Gal(L / K) ≃ₜ*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  (globalNormResidueContinuousMulEquiv K L).symm

@[simp]
theorem globalReciprocityContinuousMulEquiv_apply
    (σ : Gal(L / K)) :
    globalReciprocityContinuousMulEquiv K L σ =
      Additive.toMul
        ((globalNormResidueEquiv K L).symm
          (Additive.ofMul σ)) := by
  rfl

noncomputable def ideleClassNormQuotientContinuousMonoidHom :
    IdeleClassGroup K →ₜ*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  { QuotientGroup.mk'
      (OrdinaryIdeleClass.normToBase K L).range with
    continuous_toFun := QuotientGroup.continuous_mk }

noncomputable def globalNormResidueContinuousMonoidHom :
    IdeleClassGroup K →ₜ* Gal(L / K) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
      (globalNormResidueContinuousMulEquiv K L)).comp
    (ideleClassNormQuotientContinuousMonoidHom K L)

@[simp]
theorem globalNormResidueContinuousMonoidHom_apply
    (c : IdeleClassGroup K) :
    globalNormResidueContinuousMonoidHom K L c =
      globalNormResidueMonoidHom K L c := by
  rfl

theorem globalNormResidueMonoidHom_continuous :
    Continuous (globalNormResidueMonoidHom K L) :=
  (globalNormResidueContinuousMonoidHom K L).continuous.congr
    (fun c =>
      globalNormResidueContinuousMonoidHom_apply K L c)

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.SeparableClosurePadicLift
section
open scoped NumberField
open AlgebraicNumberTheory IsDedekindDomain NumberField
open IdeleGroup RelativeIdeleGroup
open AlgebraicNumberTheory.Valuations
open HilbertRamification

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

theorem numberFieldTowerExtensionQuotientEquivGaloisGroup_mk_apply
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (x : L) :
    numberFieldSeparableClosureEmbedding L
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L
          ((numberFieldTowerFiniteGaloisSubextension K L).extensionQuotientMk
            τ) x) =
      τ.1 (numberFieldSeparableClosureEmbedding L x) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseScalarTower K L
  let j :=
    numberFieldSeparableClosureEmbedding L
  let e :=
    numberFieldTowerSeparableClosureEquiv K L
  let quotientNormal := numberFieldTowerExtensionSubgroup_normal K L
  convert
    (LocalClassFieldTheory.ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
      ℚ K L j e τ x) using 1; rfl

noncomputable def automorphismCyclicFixedField
    (σ : Gal(L / K)) :
    IntermediateField K L :=
  IntermediateField.fixedField
    (Subgroup.closure ({σ} : Set (Gal(L / K))))

noncomputable local instance automorphismCyclicFixedFieldNumberField
    (σ : Gal(L / K)) :
    NumberField (automorphismCyclicFixedField σ) :=
  NumberField.of_module_finite K
    (automorphismCyclicFixedField σ)

noncomputable def automorphismOverCyclicFixedField
    (σ : Gal(L / K)) :
    Gal(L / automorphismCyclicFixedField σ) :=
  IntermediateField.fixingSubgroupEquiv
    (automorphismCyclicFixedField σ)
    ⟨σ, by
      rw [automorphismCyclicFixedField,
        IntermediateField.fixingSubgroup_fixedField]
      exact
        Subgroup.subset_closure
          (Set.mem_singleton σ)⟩

omit [NumberField K] [NumberField L] [IsAbelianGalois K L] in

@[simp]
theorem automorphismOverCyclicFixedField_restrictScalars
    (σ : Gal(L / K)) :
    (automorphismOverCyclicFixedField σ).restrictScalars K = σ := by
  ext x
  rfl

omit [NumberField K] [NumberField L] [IsAbelianGalois K L] in

theorem automorphismOverCyclicFixedField_generates
    (σ : Gal(L / K)) :
    Subgroup.closure
        ({automorphismOverCyclicFixedField σ} :
          Set
            (Gal(L / automorphismCyclicFixedField σ))) =
      ⊤ := by
  let M := automorphismCyclicFixedField σ
  let σM : Gal(L / M) :=
    automorphismOverCyclicFixedField σ
  let e :
      M.fixingSubgroup ≃*
        Gal(L / M) :=
    IntermediateField.fixingSubgroupEquiv M
  have hσ :
      (⟨σ, by
          change
            σ ∈
              (automorphismCyclicFixedField σ).fixingSubgroup
          rw [automorphismCyclicFixedField,
            IntermediateField.fixingSubgroup_fixedField]
          exact
            Subgroup.subset_closure
              (Set.mem_singleton σ)⟩ :
        M.fixingSubgroup) =
        e.symm.toMonoidHom σM := by
    apply Subtype.ext
    rfl
  apply Subgroup.map_injective
    (f := e.symm.toMonoidHom) e.symm.injective
  change
    Subgroup.map e.symm.toMonoidHom
        (Subgroup.closure ({σM} : Set (Gal(L / M)))) =
      Subgroup.map e.symm.toMonoidHom ⊤
  rw [MonoidHom.map_closure, Set.image_singleton,
    ← hσ, Subgroup.map_top_of_surjective
      e.symm.toMonoidHom e.symm.surjective]
  apply Subgroup.map_injective
    (f := M.fixingSubgroup.subtype)
    M.fixingSubgroup.subtype_injective
  rw [MonoidHom.map_closure, Set.image_singleton,
    ← MonoidHom.range_eq_map, M.fixingSubgroup.range_subtype]
  change
    Subgroup.closure ({σ} : Set (Gal(L / K))) =
      (automorphismCyclicFixedField σ).fixingSubgroup
  rw [automorphismCyclicFixedField,
    IntermediateField.fixingSubgroup_fixedField]

noncomputable def automorphismCyclicFixedPlace
    (v : HeightOneSpectrum (𝓞 K))
    (σ : Gal(L / K)) :
    let M := automorphismCyclicFixedField σ
    HeightOneSpectrum (𝓞 M) := by
  dsimp only
  let M := automorphismCyclicFixedField σ
  exact
    finitePlaceExtensionCentre
      (K := K) (L := M) v
      (restrictFinitePlaceExtension
        (K := K) (L := L) (E := M) v
        (chosenFinitePlaceExtension (L := L) v))

omit [NumberField L] in

@[simp]
theorem finitePlaceBelow_automorphismCyclicFixedPlace
    (v : HeightOneSpectrum (𝓞 K))
    (σ : Gal(L / K)) :
    finitePlaceBelow (K := K)
        (automorphismCyclicFixedPlace v σ) =
      v := by
  let M := automorphismCyclicFixedField σ
  exact
    finitePlaceBelow_finitePlaceExtensionCentre
      (K := K) (L := M) v
      (restrictFinitePlaceExtension
        (K := K) (L := L) (E := M) v
        (chosenFinitePlaceExtension (L := L) v))

theorem finitePlaceBelow_chosenExtensionCentre_eq_automorphismCyclicFixedPlace
    (v : HeightOneSpectrum (𝓞 K))
    (σ : Gal(L / K)) :
    let M := automorphismCyclicFixedField σ
    finitePlaceBelow (K := M)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)) =
      automorphismCyclicFixedPlace v σ := by
  dsimp only
  let M := automorphismCyclicFixedField σ
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let wM :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := M) v w
  apply HeightOneSpectrum.ext
  ext x
  change
    algebraMap (𝓞 M) (𝓞 L) x ∈
        finitePlaceExtensionCentreIdeal
          (K := K) (L := L) v w ↔
      x ∈
        finitePlaceExtensionCentreIdeal
          (K := K) (L := M) v wM
  rw [
    mem_finitePlaceExtensionCentreIdeal_iff,
    mem_finitePlaceExtensionCentreIdeal_iff]
  rfl

noncomputable def automorphismCyclicFixedTopExtension
    (v : HeightOneSpectrum (𝓞 K))
    (σ : Gal(L / K)) :
    let M := automorphismCyclicFixedField σ
    AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv M
        (automorphismCyclicFixedPlace v σ)) L := by
  dsimp only
  let M := automorphismCyclicFixedField σ
  let W :=
    automorphismCyclicFixedPlace v σ
  let V :
      {V : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := M) V = W} :=
    ⟨finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v),
      finitePlaceBelow_chosenExtensionCentre_eq_automorphismCyclicFixedPlace
        (K := K) (L := L) v σ⟩
  exact
    (finitePlaceExtensionEquivAbove
      (K := M) (L := L) W).symm V

@[simp]
theorem automorphismCyclicFixedTopExtension_centre
    (v : HeightOneSpectrum (𝓞 K))
    (σ : Gal(L / K)) :
    let M := automorphismCyclicFixedField σ
    finitePlaceExtensionCentre
        (K := M) (L := L)
        (automorphismCyclicFixedPlace v σ)
        (automorphismCyclicFixedTopExtension v σ) =
      finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v) := by
  dsimp only
  let M := automorphismCyclicFixedField σ
  let W :=
    automorphismCyclicFixedPlace v σ
  let V :
      {V : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := M) V = W} :=
    ⟨finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v),
      finitePlaceBelow_chosenExtensionCentre_eq_automorphismCyclicFixedPlace
        (K := K) (L := L) v σ⟩
  have h :=
    congrArg Subtype.val
      ((finitePlaceExtensionEquivAbove
        (K := M) (L := L) W).apply_symm_apply V)
  simpa only [
    finitePlaceExtensionEquivAbove_coe,
    V, W, id_eq,
    automorphismCyclicFixedTopExtension
  ] using h

theorem automorphismOverCyclicFixedField_mem_chosenFinitePlaceDecompositionGroup
    (v : HeightOneSpectrum (𝓞 K))
    (σ :
      absoluteValueDecompositionGroup K
        (chosenFinitePlaceExtension (L := L) v).1) :
    let M := automorphismCyclicFixedField σ.1
    automorphismOverCyclicFixedField σ.1 ∈
      absoluteValueDecompositionGroup M
        (chosenFinitePlaceExtension
          (L := L) (automorphismCyclicFixedPlace v σ.1)).1 := by
  dsimp only
  let M :=
    automorphismCyclicFixedField σ.1
  let W :=
    automorphismCyclicFixedPlace v σ.1
  let wK :=
    chosenFinitePlaceExtension (L := L) v
  let wM :=
    automorphismCyclicFixedTopExtension v σ.1
  let σM : Gal(L / M) :=
    automorphismOverCyclicFixedField σ.1
  have hrestrict :
      RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := K) (M := M) σM =
        σ.1 := by
    apply AlgEquiv.ext
    intro x
    rfl
  have hσM_wK :
      σM ∈
        absoluteValueDecompositionGroup M wK.1 := by
    apply
      (decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
        (K := K) (M := M) wK.1 σM).mp
    simpa only [hrestrict] using σ.2
  have hequiv :
      wK.1.IsEquiv wM.1 := by
    apply
      finitePlaceExtensions_isEquiv_of_centres_eq
        (F := K) (M := M) v W wK wM
    exact
      (automorphismCyclicFixedTopExtension_centre
        (K := K) (L := L) v σ.1).symm
  have hσM_wM :
      σM ∈
        absoluteValueDecompositionGroup M wM.1 := by
    rw [
      ←
        absoluteValueDecompositionGroup_eq_of_absoluteValue_isEquiv
          (F := M) wK.1 wM.1 hequiv]
    exact hσM_wK
  have hσM_chosen :
      σM ∈
        absoluteValueDecompositionGroup M
          (chosenFinitePlaceExtension (L := L) W).1 := by
    rw [
      ←
        absoluteValueDecompositionGroup_eq_of_exactExtensions_of_isMulCommutative
          (F := M)
          (NumberField.HeightOneSpectrum.adicAbv M W)
          (RayClass.adicAbv_isNontrivial W)
          wM
          (chosenFinitePlaceExtension (L := L) W)]
    exact hσM_wM
  exact hσM_chosen

theorem automorphismOverCyclicFixedField_mem_chosenFinitePlaceArtin_range
    (v : HeightOneSpectrum (𝓞 K))
    (σ :
      absoluteValueDecompositionGroup K
        (chosenFinitePlaceExtension (L := L) v).1) :
    let M := automorphismCyclicFixedField σ.1
    automorphismOverCyclicFixedField σ.1 ∈
      (chosenFinitePlaceArtinMonoidHom
        (K := M) (L := L)
        (automorphismCyclicFixedPlace v σ.1)).range := by
  dsimp only
  rw [
    chosenFinitePlaceArtinMonoidHom_range
      (K := automorphismCyclicFixedField σ.1) (L := L)
      (automorphismCyclicFixedPlace v σ.1)]
  exact
    automorphismOverCyclicFixedField_mem_chosenFinitePlaceDecompositionGroup
      (K := K) (L := L) v σ

noncomputable def finitePlaceSeparableClosureDecompositionRestriction
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    let wL :=
      chosenFinitePlaceExtension (L := L) v
    let wΩ :=
      numberFieldTowerFinitePlaceExtensionToSeparableClosure
        K L v wL
    absoluteValueDecompositionGroup K wΩ.1 →*
      absoluteValueDecompositionGroup K wL.1 := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  letI : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  letI : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  dsimp only
  let wL :=
    chosenFinitePlaceExtension (L := L) v
  let wΩ :=
    numberFieldTowerFinitePlaceExtensionToSeparableClosure
      K L v wL
  exact
    { toFun := fun τ =>
        ⟨AlgEquiv.restrictNormalHom L τ.1,
          by
            intro x
            change
              wL.1
                  ((AlgEquiv.restrictNormalHom L τ.1) x) < 1 ↔
                wL.1 x < 1
            rw [
              ←
                numberFieldTowerFinitePlaceExtensionToSeparableClosure_algebraMap
                  K L v wL
                    ((AlgEquiv.restrictNormalHom L τ.1) x),
              ←
                numberFieldTowerFinitePlaceExtensionToSeparableClosure_algebraMap
                  K L v wL x]
            have hcomm :
                algebraMap L (SeparableClosure ℚ)
                    ((AlgEquiv.restrictNormalHom L τ.1) x) =
                  τ.1 (algebraMap L (SeparableClosure ℚ) x) := by
              exact AlgEquiv.restrictNormal_commutes τ.1 L x
            rw [hcomm]
            exact τ.2 (algebraMap L (SeparableClosure ℚ) x)⟩
      map_one' := by
        apply Subtype.ext
        exact
          map_one
            (AlgEquiv.restrictNormalHom
              (F := K) (K₁ := SeparableClosure ℚ) L)
      map_mul' := by
        intro τ η
        apply Subtype.ext
        exact
          map_mul
            (AlgEquiv.restrictNormalHom
              (F := K) (K₁ := SeparableClosure ℚ) L)
            τ.1 η.1 }

omit [FiniteDimensional K L] in

@[simp]
theorem finitePlaceSeparableClosureDecompositionRestriction_coe
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    ∀ (τ :
      let wΩ :=
        numberFieldTowerFinitePlaceExtensionToSeparableClosure
          K L v (chosenFinitePlaceExtension (L := L) v)
      absoluteValueDecompositionGroup K wΩ.1),
    ((finitePlaceSeparableClosureDecompositionRestriction
        (K := K) (L := L) v) τ :
      Gal(L / K)) =
      AlgEquiv.restrictNormalHom L τ.1 := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  intro τ
  rfl

omit [FiniteDimensional K L] in

theorem finitePlaceSeparableClosureDecompositionRestriction_surjective
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    Function.Surjective
      (finitePlaceSeparableClosureDecompositionRestriction
        (K := K) (L := L) v) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  dsimp only
  let separableClosurePadicLiftBaseIsGalois :
      IsGalois K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosure_isGalois K L
  let wL :=
    chosenFinitePlaceExtension (L := L) v
  let wΩ :=
    numberFieldTowerFinitePlaceExtensionToSeparableClosure
      K L v wL
  let r :=
    absoluteValueDecompositionGroupRestrictionHom
      (K := K) (L := L) (Ω := SeparableClosure ℚ) wΩ.1
  have hr : Function.Surjective r :=
    absoluteValueDecompositionGroupRestrictionHom_surjective
      (K := K) (L := L) (Ω := SeparableClosure ℚ)
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v) wΩ
  have hw :
      wΩ.1.comp
          (f := algebraMap L (SeparableClosure ℚ))
          (algebraMap L (SeparableClosure ℚ)).injective =
        wL.1 :=
    numberFieldTowerFinitePlaceExtensionToSeparableClosure_restrict
      K L v wL
  let σToRestricted :
      absoluteValueDecompositionGroup K wL.1 →
      absoluteValueDecompositionGroup K
        (wΩ.1.comp
          (f := algebraMap L (SeparableClosure ℚ))
          (algebraMap L (SeparableClosure ℚ)).injective) :=
    fun σ =>
      ⟨σ.1, by
        simpa only [hw] using σ.2⟩
  intro σ
  obtain ⟨τ, hτ⟩ := hr (σToRestricted σ)
  refine ⟨τ, ?_⟩
  apply Subtype.ext
  change (r τ).1 = (σToRestricted σ).1
  exact congrArg
    (fun ρ :
      absoluteValueDecompositionGroup K
        (wΩ.1.comp
          (f := algebraMap L (SeparableClosure ℚ))
          (algebraMap L (SeparableClosure ℚ)).injective) => ρ.1)
    hτ

noncomputable def
    finitePlaceSeparableClosureTopDecompositionInclusion
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    let wΩ :=
      numberFieldTowerFinitePlaceExtensionToSeparableClosure
        K L v (chosenFinitePlaceExtension (L := L) v)
    absoluteValueDecompositionGroup L wΩ.1 →*
      absoluteValueDecompositionGroup K wΩ.1 := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  letI : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  letI : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  dsimp only
  let wΩ :=
    numberFieldTowerFinitePlaceExtensionToSeparableClosure
      K L v (chosenFinitePlaceExtension (L := L) v)
  exact
    { toFun := fun τ =>
        ⟨RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
              (K := K) (M := L) τ.1,
          (decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
            (K := K) (M := L) wΩ.1 τ.1).2 τ.2⟩
      map_one' := by
        apply Subtype.ext
        rfl
      map_mul' := by
        intro τ η
        apply Subtype.ext
        rfl }

omit [FiniteDimensional K L] in

theorem
    finitePlaceSeparableClosureTopDecompositionInclusion_range
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    (finitePlaceSeparableClosureTopDecompositionInclusion
        (K := K) (L := L) v).range =
      (finitePlaceSeparableClosureDecompositionRestriction
        (K := K) (L := L) v).ker := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let wL :=
    chosenFinitePlaceExtension (L := L) v
  let wΩ :=
    numberFieldTowerFinitePlaceExtensionToSeparableClosure
      K L v wL
  ext τ
  constructor
  · rintro ⟨η, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    simp only [
      finitePlaceSeparableClosureDecompositionRestriction_coe]
    apply (algebraMap L (SeparableClosure ℚ)).injective
    calc
      algebraMap L (SeparableClosure ℚ)
            ((AlgEquiv.restrictNormalHom L
              ((finitePlaceSeparableClosureTopDecompositionInclusion
                (K := K) (L := L) v) η).1) x) =
          ((finitePlaceSeparableClosureTopDecompositionInclusion
              (K := K) (L := L) v) η).1
            (algebraMap L (SeparableClosure ℚ) x) :=
        AlgEquiv.restrictNormal_commutes
          ((finitePlaceSeparableClosureTopDecompositionInclusion
            (K := K) (L := L) v) η).1 L x
      _ = η.1 (algebraMap L (SeparableClosure ℚ) x) := rfl
      _ = algebraMap L (SeparableClosure ℚ) x := η.1.commutes x
      _ = algebraMap L (SeparableClosure ℚ)
            ((1 : Gal(L / K)) x) := rfl
  · intro hτ
    have hrestriction :
        AlgEquiv.restrictNormalHom L τ.1 = 1 := by
      have hτOne := MonoidHom.mem_ker.mp hτ
      have hτVal := congrArg Subtype.val hτOne
      calc
        AlgEquiv.restrictNormalHom L τ.1 =
            ((1 : absoluteValueDecompositionGroup K wL.1).1 :
              Gal(L / K)) := by
          simpa only [
            finitePlaceSeparableClosureDecompositionRestriction_coe] using
              hτVal
        _ = 1 := rfl
    let η : SeparableClosure ℚ ≃ₐ[L] SeparableClosure ℚ :=
      { τ.1.toRingEquiv with
        commutes' := by
          intro x
          have hcomm :=
            AlgEquiv.restrictNormal_commutes τ.1 L x
          have hx :=
            congrArg (fun ρ : Gal(L / K) => ρ x) hrestriction
          change (τ.1.restrictNormal L) x = x at hx
          calc
            τ.1 (algebraMap L (SeparableClosure ℚ) x) =
                algebraMap L (SeparableClosure ℚ)
                  ((τ.1.restrictNormal L) x) := hcomm.symm
            _ = algebraMap L (SeparableClosure ℚ) x :=
              congrArg (algebraMap L (SeparableClosure ℚ)) hx }
    have hη :
        η ∈ absoluteValueDecompositionGroup L wΩ.1 := by
      intro x
      exact τ.2 x
    refine ⟨⟨η, hη⟩, ?_⟩
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    rfl

noncomputable def finitePlaceSeparableClosureTopExtension
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    let wL :=
      chosenFinitePlaceExtension (L := L) v
    AbsoluteValueExtension wL.1 (SeparableClosure ℚ) := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  letI : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  letI : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  dsimp only
  let wL :=
    chosenFinitePlaceExtension (L := L) v
  let wΩ :=
    numberFieldTowerFinitePlaceExtensionToSeparableClosure
      K L v wL
  refine ⟨wΩ.1, ?_⟩
  intro x
  exact
    numberFieldTowerFinitePlaceExtensionToSeparableClosure_algebraMap
      K L v wL x

noncomputable def finitePlaceCyclotomicCompositumExtension
    (v : HeightOneSpectrum (𝓞 K)) :
    let wL :=
      chosenFinitePlaceExtension (L := L) v
    AbsoluteValueExtension wL.1
      (numberFieldCyclotomicZHatCompositum L) := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  letI : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  letI : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  letI : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  dsimp only
  let C :=
    numberFieldCyclotomicZHatCompositum L
  let wL :=
    chosenFinitePlaceExtension (L := L) v
  let wΩL :=
    finitePlaceSeparableClosureTopExtension
      (K := K) (L := L) v
  refine
    ⟨wΩL.1.comp
        (f := algebraMap C (SeparableClosure ℚ))
        (algebraMap C (SeparableClosure ℚ)).injective,
      ?_⟩
  intro x
  change
    wΩL.1
        (algebraMap C (SeparableClosure ℚ)
          (algebraMap L C x)) =
      wL.1 x
  rw [← IsScalarTower.algebraMap_apply L C (SeparableClosure ℚ)]
  exact wΩL.2 x

omit [FiniteDimensional K L] in

theorem finitePlaceCyclotomicCompositumExtension_base_isEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    let wL :=
      chosenFinitePlaceExtension (L := L) v
    let wC :=
      finitePlaceCyclotomicCompositumExtension
        (K := K) (L := L) v
    (wC.1.comp
        (f := algebraMap L
          (numberFieldCyclotomicZHatCompositum L))
        (algebraMap L
          (numberFieldCyclotomicZHatCompositum L)).injective).IsEquiv
      (NumberField.HeightOneSpectrum.adicAbv L
        (finitePlaceExtensionCentre
          (K := K) (L := L) v wL)) := by
  dsimp only
  let C :=
    numberFieldCyclotomicZHatCompositum L
  let wL :=
    chosenFinitePlaceExtension (L := L) v
  let wC :=
    finitePlaceCyclotomicCompositumExtension
      (K := K) (L := L) v
  have hrestrict :
      wC.1.comp
          (f := algebraMap L C)
          (algebraMap L C).injective =
        wL.1 := by
    ext x
    exact wC.2 x
  change
    (wC.1.comp
        (f := algebraMap L C)
        (algebraMap L C).injective).IsEquiv
      (NumberField.HeightOneSpectrum.adicAbv L
        (finitePlaceExtensionCentre
          (K := K) (L := L) v wL))
  rw [hrestrict]
  exact
    finitePlaceExtension_isEquiv_adicAbv
      (K := K) (L := L) v wL

noncomputable def
    finitePlaceSeparableClosureTopCyclotomicRestriction
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower L
        (numberFieldCyclotomicZHatCompositum L)
        (SeparableClosure ℚ) :=
      numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
    let wΩL :=
      finitePlaceSeparableClosureTopExtension
        (K := K) (L := L) v
    let wC :=
      finitePlaceCyclotomicCompositumExtension
        (K := K) (L := L) v
    absoluteValueDecompositionGroup L wΩL.1 →*
      absoluteValueDecompositionGroup L wC.1 := by
  letI : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  letI : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  dsimp only
  let C :=
    numberFieldCyclotomicZHatCompositum L
  let wΩL :=
    finitePlaceSeparableClosureTopExtension
      (K := K) (L := L) v
  let wC :=
    finitePlaceCyclotomicCompositumExtension
      (K := K) (L := L) v
  have hwC :
      wΩL.1.comp
          (f := algebraMap C (SeparableClosure ℚ))
          (algebraMap C (SeparableClosure ℚ)).injective =
        wC.1 := by
    rfl
  let raw :=
    absoluteValueDecompositionGroupRestrictionHom
      (K := L) (L := C) (Ω := SeparableClosure ℚ)
      wΩL.1
  exact
    { toFun := fun τ =>
        ⟨(raw τ).1, by
          simpa only [hwC] using (raw τ).2⟩
      map_one' := by
        apply Subtype.ext
        exact congrArg Subtype.val (map_one raw)
      map_mul' := by
        intro τ η
        apply Subtype.ext
        exact congrArg Subtype.val (map_mul raw τ η) }

omit [FiniteDimensional K L] in

theorem
    finitePlaceSeparableClosureTopCyclotomicRestriction_surjective
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower L
        (numberFieldCyclotomicZHatCompositum L)
        (SeparableClosure ℚ) :=
      numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
    Function.Surjective
      (finitePlaceSeparableClosureTopCyclotomicRestriction
        (K := K) (L := L) v) := by
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  dsimp only
  let C :=
    numberFieldCyclotomicZHatCompositum L
  let separableClosurePadicLiftTopIsGalois :
      IsGalois L (SeparableClosure ℚ) :=
    numberFieldSeparableClosureTop_isGalois L
  let wL :=
    chosenFinitePlaceExtension (L := L) v
  let wΩL :=
    finitePlaceSeparableClosureTopExtension
      (K := K) (L := L) v
  let wC :=
    finitePlaceCyclotomicCompositumExtension
      (K := K) (L := L) v
  let raw :=
    absoluteValueDecompositionGroupRestrictionHom
      (K := L) (L := C) (Ω := SeparableClosure ℚ) wΩL.1
  have hraw : Function.Surjective raw :=
    absoluteValueDecompositionGroupRestrictionHom_surjective
      (K := L) (L := C) (Ω := SeparableClosure ℚ)
      wL.1
      (wL.isNontrivial
        (RayClass.adicAbv_isNontrivial v))
      wΩL
  have hwC :
      wΩL.1.comp
          (f := algebraMap C (SeparableClosure ℚ))
          (algebraMap C (SeparableClosure ℚ)).injective =
        wC.1 := by
    rfl
  intro σ
  let σRaw :
      absoluteValueDecompositionGroup L
        (wΩL.1.comp
          (f := algebraMap C (SeparableClosure ℚ))
          (algebraMap C (SeparableClosure ℚ)).injective) :=
    ⟨σ.1, by
      rw [hwC]
      exact σ.2⟩
  obtain ⟨τ, hτ⟩ := hraw σRaw
  refine ⟨τ, ?_⟩
  apply Subtype.ext
  change (raw τ).1 = σRaw.1
  exact congrArg
    (fun ρ :
      absoluteValueDecompositionGroup L
        (wΩL.1.comp
          (f := algebraMap C (SeparableClosure ℚ))
          (algebraMap C (SeparableClosure ℚ)).injective) => ρ.1)
    hτ

noncomputable def finitePlaceSeparableClosureCyclotomicRestriction
    (v : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    let wΩ :=
      numberFieldTowerFinitePlaceExtensionToSeparableClosure
        K L v (chosenFinitePlaceExtension (L := L) v)
    absoluteValueDecompositionGroup K wΩ.1 →*
      Gal(rationalCyclotomicZHatField / ℚ) :=
  by
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    letI : Normal ℚ rationalCyclotomicZHatField :=
      rationalCyclotomicZHatField_normal
    exact
      (AlgEquiv.restrictNormalHom
          rationalCyclotomicZHatField).comp
        ((AlgEquiv.restrictScalarsHom ℚ).comp
          (absoluteValueDecompositionGroup K
            (numberFieldTowerFinitePlaceExtensionToSeparableClosure
              K L v
                (chosenFinitePlaceExtension (L := L) v)).1).subtype)

noncomputable def finitePlaceSeparableClosurePadicCyclotomicDegree
    (v : HeightOneSpectrum (𝓞 K))
    (p : Nat.Primes) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    let wΩ :=
      numberFieldTowerFinitePlaceExtensionToSeparableClosure
        K L v (chosenFinitePlaceExtension (L := L) v)
    absoluteValueDecompositionGroup K wΩ.1 →*
      Multiplicative ℤ_[p.1] :=
  by
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    exact
      (rationalCyclotomicPadicCoordinate p).toMonoidHom.comp
        (finitePlaceSeparableClosureCyclotomicRestriction
          (K := K) (L := L) v)

omit [FiniteDimensional K L] in

theorem
    finitePlaceSeparableClosureTopCyclotomicRestriction_padicDegree
    (v : HeightOneSpectrum (𝓞 K))
    (p : Nat.Primes) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    letI : IsScalarTower L
        (numberFieldCyclotomicZHatCompositum L)
        (SeparableClosure ℚ) :=
      numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
    (finitePlaceSeparableClosurePadicCyclotomicDegree
        (K := K) (L := L) v p).comp
        (finitePlaceSeparableClosureTopDecompositionInclusion
          (K := K) (L := L) v) =
      (numberFieldCyclotomicPadicDecompositionCoordinate L
        (finitePlaceCyclotomicCompositumExtension
          (K := K) (L := L) v).1 p).toMonoidHom.comp
        (finitePlaceSeparableClosureTopCyclotomicRestriction
          (K := K) (L := L) v) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseScalarTower K L
  let : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  let C :=
    numberFieldCyclotomicZHatCompositum L
  let T :=
    rationalCyclotomicZHatField
  let : Algebra T C :=
    rationalCyclotomicZHatCompositum_algebra L
  let : IsScalarTower ℚ T C :=
    rationalCyclotomicZHatCompositum_scalarTower L
  let : Normal ℚ T :=
    rationalCyclotomicZHatField_normal
  let : Normal L C :=
    IsGalois.to_normal
  apply MonoidHom.ext
  intro τ
  apply congrArg (rationalCyclotomicPadicCoordinate p)
  apply AlgEquiv.ext
  intro x
  let τK : SeparableClosure ℚ ≃ₐ[K] SeparableClosure ℚ :=
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
      (K := K) (M := L) τ.1
  let τQ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ :=
    τK.restrictScalars ℚ
  let τC : C ≃ₐ[L] C :=
    AlgEquiv.restrictNormalHom C τ.1
  change
    AlgEquiv.restrictNormalHom T τQ x =
      numberFieldCyclotomicZHatCompositumRestriction L τC x
  have hTC (z : T) :
      algebraMap C (SeparableClosure ℚ) (algebraMap T C z) =
        algebraMap T (SeparableClosure ℚ) z := by
    rfl
  have hC :
      algebraMap T C
          (numberFieldCyclotomicZHatCompositumRestriction L τC x) =
        τC (algebraMap T C x) := by
    change
      algebraMap T C
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ C τC) T) x) =
        (MulSemiringAction.toAlgEquiv ℚ C τC)
          (algebraMap T C x)
    exact
      AlgEquiv.restrictNormal_commutes
        (MulSemiringAction.toAlgEquiv ℚ C τC) T x
  have hΩC :
      algebraMap C (SeparableClosure ℚ) (τC (algebraMap T C x)) =
        τ.1
          (algebraMap C (SeparableClosure ℚ)
            (algebraMap T C x)) := by
    exact
      AlgEquiv.restrictNormal_commutes τ.1 C
        (algebraMap T C x)
  apply (algebraMap T (SeparableClosure ℚ)).injective
  calc
    algebraMap T (SeparableClosure ℚ)
          (AlgEquiv.restrictNormalHom T τQ x) =
        τQ (algebraMap T (SeparableClosure ℚ) x) :=
      AlgEquiv.restrictNormal_commutes τQ T x
    _ = τ.1 (algebraMap T (SeparableClosure ℚ) x) := rfl
    _ = τ.1
          (algebraMap C (SeparableClosure ℚ)
            (algebraMap T C x)) :=
      congrArg τ.1 (hTC x).symm
    _ = algebraMap C (SeparableClosure ℚ)
          (τC (algebraMap T C x)) := hΩC.symm
    _ = algebraMap C (SeparableClosure ℚ)
          (algebraMap T C
            (numberFieldCyclotomicZHatCompositumRestriction L τC x)) :=
      congrArg (algebraMap C (SeparableClosure ℚ)) hC.symm
    _ = algebraMap T (SeparableClosure ℚ)
          (numberFieldCyclotomicZHatCompositumRestriction L τC x) :=
      hTC _

omit [FiniteDimensional K L] in

theorem
    finitePlaceSeparableClosureTop_padicDegree_range
    (v : HeightOneSpectrum (𝓞 K))
    (p : Nat.Primes) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    letI : IsScalarTower L
        (numberFieldCyclotomicZHatCompositum L)
        (SeparableClosure ℚ) :=
      numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
    ((finitePlaceSeparableClosurePadicCyclotomicDegree
        (K := K) (L := L) v p).comp
        (finitePlaceSeparableClosureTopDecompositionInclusion
          (K := K) (L := L) v)).range =
      (numberFieldCyclotomicPadicDecompositionCoordinate L
        (finitePlaceCyclotomicCompositumExtension
          (K := K) (L := L) v).1 p).toMonoidHom.range := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseScalarTower K L
  let : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  rw [
    finitePlaceSeparableClosureTopCyclotomicRestriction_padicDegree
      (K := K) (L := L) v p]
  apply le_antisymm
  · rintro y ⟨τ, rfl⟩
    exact
      ⟨finitePlaceSeparableClosureTopCyclotomicRestriction
          (K := K) (L := L) v τ,
        rfl⟩
  · rintro y ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ :=
      finitePlaceSeparableClosureTopCyclotomicRestriction_surjective
        (K := K) (L := L) v σ
    refine ⟨τ, ?_⟩
    exact congrArg
      (numberFieldCyclotomicPadicDecompositionCoordinate L
        (finitePlaceCyclotomicCompositumExtension
          (K := K) (L := L) v).1 p)
      hτ

omit [FiniteDimensional K L] in

theorem
    finitePlaceSeparableClosureRestrictionKernel_padicDegree_range
    (v : HeightOneSpectrum (𝓞 K))
    (p : Nat.Primes) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    letI : IsScalarTower L
        (numberFieldCyclotomicZHatCompositum L)
        (SeparableClosure ℚ) :=
      numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
    let restriction :=
      finitePlaceSeparableClosureDecompositionRestriction
        (K := K) (L := L) v
    let inclusion :=
      finitePlaceSeparableClosureTopDecompositionInclusion
        (K := K) (L := L) v
    let degree :=
      finitePlaceSeparableClosurePadicCyclotomicDegree
        (K := K) (L := L) v p
    (restriction.ker.map degree).toAddSubgroup' =
      (degree.comp inclusion).range.toAddSubgroup' := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseScalarTower K L
  let : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  dsimp only
  let restriction :=
    finitePlaceSeparableClosureDecompositionRestriction
      (K := K) (L := L) v
  let inclusion :=
    finitePlaceSeparableClosureTopDecompositionInclusion
      (K := K) (L := L) v
  let degree :=
    finitePlaceSeparableClosurePadicCyclotomicDegree
      (K := K) (L := L) v p
  rw [
    ←
      finitePlaceSeparableClosureTopDecompositionInclusion_range
        (K := K) (L := L) v,
    MonoidHom.range_comp]

omit [FiniteDimensional K L] in

theorem
    finitePlaceSeparableClosureRestrictionKernel_padicDegree_isClosed
    (v : HeightOneSpectrum (𝓞 K))
    (p : Nat.Primes) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    letI : IsScalarTower L
        (numberFieldCyclotomicZHatCompositum L)
        (SeparableClosure ℚ) :=
      numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
    let restriction :=
      finitePlaceSeparableClosureDecompositionRestriction
        (K := K) (L := L) v
    let degree :=
      finitePlaceSeparableClosurePadicCyclotomicDegree
        (K := K) (L := L) v p
    IsClosed
      ((((restriction.ker.map degree).toAddSubgroup' :
          AddSubgroup ℤ_[p.1]) :
        Set ℤ_[p.1])) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseScalarTower K L
  let : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  dsimp only
  rw [
    finitePlaceSeparableClosureRestrictionKernel_padicDegree_range
      (K := K) (L := L) v p,
    finitePlaceSeparableClosureTop_padicDegree_range
      (K := K) (L := L) v p]
  change
    IsClosed
      ((fun z : ℤ_[p.1] => Multiplicative.ofAdd z) ⁻¹'
        ((numberFieldCyclotomicPadicDecompositionCoordinate L
          (finitePlaceCyclotomicCompositumExtension
            (K := K) (L := L) v).1 p).range :
          Set (Multiplicative ℤ_[p.1])))
  exact
    (numberFieldCyclotomicPadicDecompositionCoordinate_range_isClosed
      L
      (finitePlaceCyclotomicCompositumExtension
        (K := K) (L := L) v).1 p).preimage
      continuous_ofAdd

omit [FiniteDimensional K L] in

theorem
    finitePlaceSeparableClosureRestrictionKernel_padicDegree_isOpen
    (v : HeightOneSpectrum (𝓞 K))
    (p : Nat.Primes) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    letI : IsScalarTower L
        (numberFieldCyclotomicZHatCompositum L)
        (SeparableClosure ℚ) :=
      numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
    let restriction :=
      finitePlaceSeparableClosureDecompositionRestriction
        (K := K) (L := L) v
    let degree :=
      finitePlaceSeparableClosurePadicCyclotomicDegree
        (K := K) (L := L) v p
    IsOpen
      ((((restriction.ker.map degree).toAddSubgroup' :
          AddSubgroup ℤ_[p.1]) :
        Set ℤ_[p.1])) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseScalarTower K L
  let : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  dsimp only
  have hclosed :=
    finitePlaceSeparableClosureRestrictionKernel_padicDegree_isClosed
      (K := K) (L := L) v p
  dsimp only at hclosed
  rw [
    finitePlaceSeparableClosureRestrictionKernel_padicDegree_range
      (K := K) (L := L) v p,
    finitePlaceSeparableClosureTop_padicDegree_range
      (K := K) (L := L) v p] at hclosed ⊢
  let H : AddSubgroup ℤ_[p.1] :=
    (numberFieldCyclotomicPadicDecompositionCoordinate L
      (finitePlaceCyclotomicCompositumExtension
        (K := K) (L := L) v).1 p).range.toAddSubgroup'
  change IsClosed (H : Set ℤ_[p.1]) at hclosed
  have hindex : H.index ≠ 0 := by
    exact
      numberFieldCyclotomicPadicDecompositionCoordinate_range_index_ne_zero_of_base_isEquiv
        L
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v))
        (finitePlaceCyclotomicCompositumExtension
          (K := K) (L := L) v).1
        (finitePlaceCyclotomicCompositumExtension_base_isEquiv
          (K := K) (L := L) v)
        p
  let finiteIndexH : H.FiniteIndex := ⟨hindex⟩
  exact AddSubgroup.isOpen_of_isClosed_of_finiteIndex H hclosed

theorem exists_positivePadicDegree_lift_of_surjective
    {D A : Type} [Group D] [Group A]
    (p : ℕ) [Fact p.Prime]
    (restriction : D →* A)
    (hrestriction : Function.Surjective restriction)
    (degree : D →* Multiplicative ℤ_[p])
    (hdegree :
      IsOpen
        ((((restriction.ker.map degree).toAddSubgroup' :
            AddSubgroup ℤ_[p]) :
          Set ℤ_[p])))
    (σ : A) :
    ∃ τ : D,
      restriction τ = σ ∧
        ∃ n : ℕ, 0 < n ∧
          degree τ =
            (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
  obtain ⟨s, hs⟩ := hrestriction σ
  let H : AddSubgroup ℤ_[p] :=
    (restriction.ker.map degree).toAddSubgroup'
  have hHopen : IsOpen (H : Set ℤ_[p]) := by
    simpa only [H] using hdegree
  obtain ⟨n, hn, hmem⟩ :=
    PadicInt.exists_positive_natCast_sub_mem_of_isOpen_addSubgroup
      p H hHopen (Multiplicative.toAdd (degree s))
  have hcorrection :
      (n : ℤ_[p]) -
          Multiplicative.toAdd (degree s) ∈ H := by
    simpa only [neg_sub] using H.neg_mem hmem
  change
    Multiplicative.ofAdd
        ((n : ℤ_[p]) -
          Multiplicative.toAdd (degree s)) ∈
      restriction.ker.map degree at hcorrection
  obtain ⟨k, hk, hdk⟩ := hcorrection
  refine ⟨s * k, ?_, ⟨n, hn, ?_⟩⟩
  · rw [map_mul, hs]
    change restriction k = 1 at hk
    rw [hk, mul_one]
  · apply Multiplicative.ext
    rw [map_mul]
    change
      Multiplicative.toAdd (degree s) +
          Multiplicative.toAdd (degree k) =
        n • (1 : ℤ_[p])
    have hdk' := congrArg Multiplicative.toAdd hdk
    change
      Multiplicative.toAdd (degree k) =
        (n : ℤ_[p]) -
          Multiplicative.toAdd (degree s) at hdk'
    rw [hdk']
    simp only [nsmul_eq_mul, mul_one]
    abel

omit [FiniteDimensional K L] in

theorem
    exists_finitePlaceSeparableClosureLift_with_positivePadicCyclotomicDegree
    (v : HeightOneSpectrum (𝓞 K))
    (p : Nat.Primes)
    (σ :
      absoluteValueDecompositionGroup K
        (chosenFinitePlaceExtension (L := L) v).1) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseScalarTower K L
    letI : IsScalarTower L
        (numberFieldCyclotomicZHatCompositum L)
        (SeparableClosure ℚ) :=
      numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
    let wΩ :=
      numberFieldTowerFinitePlaceExtensionToSeparableClosure
        K L v (chosenFinitePlaceExtension (L := L) v)
    ∃ τ : absoluteValueDecompositionGroup K wΩ.1,
      finitePlaceSeparableClosureDecompositionRestriction
          (K := K) (L := L) v τ =
        σ ∧
      ∃ n : ℕ, 0 < n ∧
        finitePlaceSeparableClosurePadicCyclotomicDegree
            (K := K) (L := L) v p τ =
          (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseScalarTower K L
  let : IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) :=
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower L
  dsimp only
  exact
    exists_positivePadicDegree_lift_of_surjective
      p
      (finitePlaceSeparableClosureDecompositionRestriction
        (K := K) (L := L) v)
      (finitePlaceSeparableClosureDecompositionRestriction_surjective
        (K := K) (L := L) v)
      (finitePlaceSeparableClosurePadicCyclotomicDegree
        (K := K) (L := L) v p)
      (finitePlaceSeparableClosureRestrictionKernel_padicDegree_isOpen
        (K := K) (L := L) v p)
      σ

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.FinitePadicCyclicData
section
open scoped IsMulCommutative NumberField
open NumberField
open IdeleGroup RelativeIdeleGroup
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology
open KummerTheory ClassFormation

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

local instance numberFieldTowerExtensionNormal :
    (extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).Normal :=
  numberFieldTowerExtensionSubgroup_normal K L

local instance finitePadicTowerExtensionQuotientFinite :
    Finite
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  numberFieldTowerExtensionQuotient_finite K L

noncomputable local instance numberFieldTowerExtensionQuotientIsMulCommutative :
    IsMulCommutative
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let e :
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
          extensionSubgroup
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) ≃*
        Gal(L / K) :=
    numberFieldTowerExtensionQuotientEquivGaloisGroup K L
  exact
    { is_comm :=
        ⟨fun x y => by
          apply e.injective
          rw [map_mul, map_mul]
          exact
            (inferInstance :
              IsMulCommutative (Gal(L / K))).is_comm.comm
                (e x) (e y)⟩ }

local instance numberFieldTowerBaseSubgroupCompactSpace :
    CompactSpace
      (numberFieldTowerBaseSubgroup K L).toSubgroup :=
  isCompact_iff_compactSpace.mp
    (numberFieldTowerBaseSubgroup K L).isClosed'.isCompact

private def continuousSubgroupSubtype
    {A : Type*} [Group A] [TopologicalSpace A]
    (H : Subgroup A) : H →ₜ* A where
  toMonoidHom := H.subtype
  continuous_toFun := continuous_subtype_val

noncomputable def numberFieldTowerFiniteQuotientCoordinate :
    (numberFieldTowerBaseSubgroup K L).toSubgroup →ₜ*
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let N :=
    extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  exact
    { toMonoidHom := QuotientGroup.mk' N
      continuous_toFun := QuotientGroup.continuous_mk }

noncomputable def rationalSeparableClosurePadicCyclotomicDegree
    (p : Nat.Primes) :
    Gal(SeparableClosure ℚ / ℚ) →ₜ*
      Multiplicative ℤ_[p.1] :=
  (rationalCyclotomicPadicCoordinate p).comp
    rationalAbsoluteGaloisRestrictionToCyclotomicZHat

theorem rationalSeparableClosurePadicCyclotomicDegree_ker
    (p : Nat.Primes) :
    (rationalSeparableClosurePadicCyclotomicDegree
        p).toMonoidHom.ker =
      (rationalCyclotomicPadicField p).fixingSubgroup := by
  let : Algebra ℚ rationalCyclotomicZHatField :=
    rationalCyclotomicZHatField.algebra'
  let : @Normal ℚ rationalCyclotomicZHatField _ _
      rationalCyclotomicZHatField.algebra' :=
    rationalCyclotomicZHatField_normal
  let E :=
    rationalCyclotomicPadicFieldWithinZHat p
  ext σ
  change
    rationalCyclotomicPadicCoordinate p
        (rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ) =
      1 ↔
    σ ∈ (IntermediateField.lift E).fixingSubgroup
  constructor
  · intro hσ
    have hr :
        rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ ∈
          E.fixingSubgroup := by
      rw [
        rationalCyclotomicPadicFieldWithinZHat_fixingSubgroup]
      exact hσ
    refine (IntermediateField.mem_fixingSubgroup_iff
      (IntermediateField.lift E) σ).2 ?_
    intro x hx
    let xC : rationalCyclotomicZHatField :=
      ⟨x, IntermediateField.lift_le E hx⟩
    have hxE : xC ∈ E :=
      (IntermediateField.mem_lift xC).1 hx
    have hfix :
        (rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ) xC =
          xC :=
      (IntermediateField.mem_fixingSubgroup_iff
        E
          (rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ)).1 hr xC hxE
    calc
      σ x =
          algebraMap rationalCyclotomicZHatField (SeparableClosure ℚ)
            ((rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ) xC) := by
              exact
                (AlgEquiv.restrictNormal_commutes
                  σ rationalCyclotomicZHatField xC).symm
      _ = algebraMap rationalCyclotomicZHatField
            (SeparableClosure ℚ) xC := by
            rw [hfix]
      _ = x := rfl
  · intro hσ
    have hr :
        rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ ∈
          E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply Subtype.ext
      have hfix :
          σ x.1 = x.1 :=
        (IntermediateField.mem_fixingSubgroup_iff
          (IntermediateField.lift E) σ).1 hσ x.1
            ((IntermediateField.mem_lift x).2 hx)
      exact
        (AlgEquiv.restrictNormal_commutes
          σ rationalCyclotomicZHatField x).trans hfix
    rw [
      rationalCyclotomicPadicFieldWithinZHat_fixingSubgroup]
      at hr
    exact hr

noncomputable def numberFieldTowerBaseSubgroupPadicCyclotomicDegree
    (p : Nat.Primes) :
    (numberFieldTowerBaseSubgroup K L).toSubgroup →ₜ*
      Multiplicative ℤ_[p.1] :=
  (rationalSeparableClosurePadicCyclotomicDegree p).comp
    (continuousSubgroupSubtype
      (numberFieldTowerBaseSubgroup K L).toSubgroup)

noncomputable def numberFieldTowerFinitePadicCoordinate
    (p : Nat.Primes) :
    (numberFieldTowerBaseSubgroup K L).toSubgroup →ₜ*
      (((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
          extensionSubgroup
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) ×
        Multiplicative ℤ_[p.1]) := by
  let finiteCoordinate :=
    numberFieldTowerFiniteQuotientCoordinate
      (K := K) (L := L)
  let padicDegree :=
    numberFieldTowerBaseSubgroupPadicCyclotomicDegree
      (K := K) (L := L) p
  exact
    { toFun := fun τ =>
        (finiteCoordinate τ, padicDegree τ)
      map_one' := by
        simp only [map_one]
        rfl
      map_mul' := by
        intro σ τ
        simp only [map_mul, Prod.mul_def]
      continuous_toFun :=
        finiteCoordinate.continuous_toFun.prodMk
          padicDegree.continuous_toFun }

noncomputable def numberFieldTowerFinitePadicImage
    (p : Nat.Primes) :
    ClosedSubgroup
      (((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
          extensionSubgroup
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) ×
        Multiplicative ℤ_[p.1]) := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let N :=
    extensionSubgroup
      H
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  letI extensionSubgroupClosed : IsClosed (N : Set H.toSubgroup) :=
    extensionSubgroup_isClosed
      H
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let coordinate :=
    numberFieldTowerFinitePadicCoordinate
      (K := K) (L := L) p
  refine
    { toSubgroup := coordinate.toMonoidHom.range
      isClosed' := ?_ }
  change IsClosed (Set.range coordinate)
  exact
    (isCompact_range coordinate.continuous_toFun).isClosed

noncomputable def numberFieldTowerFinitePadicImageDegree
    (p : Nat.Primes) :
    (numberFieldTowerFinitePadicImage
        (K := K) (L := L) p).toSubgroup →ₜ*
      Multiplicative ℤ_[p.1] := by
  exact
    { toFun := fun z => z.1.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun :=
        continuous_snd.comp continuous_subtype_val }

theorem numberFieldTowerFinitePadicImageDegree_ker_finite
    (p : Nat.Primes) :
    Finite
      (numberFieldTowerFinitePadicImageDegree
        (K := K) (L := L) p).toMonoidHom.ker := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let N :=
    extensionSubgroup
      H
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let Q := H.toSubgroup ⧸ N
  let degree :=
    numberFieldTowerFinitePadicImageDegree
      (K := K) (L := L) p
  let first :
      degree.toMonoidHom.ker → Q :=
    fun z => z.1.1.1
  apply Finite.of_injective first
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact hxy
  · have hx : x.1.1.2 = 1 := x.2
    have hy : y.1.1.2 = 1 := y.2
    exact hx.trans hy.symm

noncomputable def numberFieldTowerFinitePadicRangeRestriction
    (p : Nat.Primes) :
    (numberFieldTowerBaseSubgroup K L).toSubgroup →ₜ*
      (numberFieldTowerFinitePadicImage
        (K := K) (L := L) p).toSubgroup := by
  let coordinate :=
    numberFieldTowerFinitePadicCoordinate
      (K := K) (L := L) p
  exact
    { toMonoidHom := coordinate.toMonoidHom.rangeRestrict
      continuous_toFun :=
        coordinate.continuous_toFun.subtype_mk
          (fun τ => ⟨τ, rfl⟩) }

theorem numberFieldTowerFinitePadicImageDegree_rangeRestriction_apply
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    numberFieldTowerFinitePadicImageDegree
        (K := K) (L := L) p
        (numberFieldTowerFinitePadicRangeRestriction
          (K := K) (L := L) p τ) =
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
        (K := K) (L := L) p τ :=
  rfl

theorem numberFieldTowerFinitePadicRangeRestriction_surjective
    (p : Nat.Primes) :
    Function.Surjective
      (numberFieldTowerFinitePadicRangeRestriction
        (K := K) (L := L) p) := by
  exact
    (numberFieldTowerFinitePadicCoordinate
      (K := K) (L := L) p).toMonoidHom.rangeRestrict_surjective

noncomputable def numberFieldTowerFinitePadicCyclicPreimage
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    ClosedSubgroup
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let γ :=
    rangeRestriction τ
  let Γ :=
    ClassFormation.padicCyclicClosure γ
  exact
    { toSubgroup :=
        Γ.toSubgroup.comap
          rangeRestriction.toMonoidHom
      isClosed' :=
        Γ.isClosed'.preimage
          rangeRestriction.continuous_toFun }

theorem numberFieldTowerFinitePadicCyclicPreimage_normal
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    (numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ).toSubgroup.Normal := by
  let P :=
    numberFieldTowerFinitePadicImage
      (K := K) (L := L) p
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let γ : P.toSubgroup :=
    rangeRestriction τ
  let Γ :=
    ClassFormation.padicCyclicClosure γ
  change
    (Γ.toSubgroup.comap
      rangeRestriction.toMonoidHom).Normal
  exact
    Γ.toSubgroup.normal_of_isMulCommutative.comap
      rangeRestriction.toMonoidHom

theorem numberFieldTowerFinitePadicCyclicPreimage_isOpen
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (hτ :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ ≠
        1) :
    IsOpen
      ((numberFieldTowerFinitePadicCyclicPreimage
          (K := K) (L := L) p τ :
        ClosedSubgroup
          (numberFieldTowerBaseSubgroup K L).toSubgroup) :
        Set (numberFieldTowerBaseSubgroup K L).toSubgroup) := by
  let P :=
    numberFieldTowerFinitePadicImage
      (K := K) (L := L) p
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let degree :=
    numberFieldTowerFinitePadicImageDegree
      (K := K) (L := L) p
  let : CompactSpace P.toSubgroup :=
    isCompact_iff_compactSpace.mp P.isClosed'.isCompact
  let γ : P.toSubgroup :=
    rangeRestriction τ
  let finiteDegreeKernel : Finite degree.toMonoidHom.ker :=
    numberFieldTowerFinitePadicImageDegree_ker_finite
      (K := K) (L := L) p
  have hγ : degree γ ≠ 1 := by
    simpa only [degree, γ, rangeRestriction,
      numberFieldTowerFinitePadicImageDegree_rangeRestriction_apply] using hτ
  have hΓ :
      IsOpen
        ((ClassFormation.padicCyclicClosure γ :
            Subgroup P.toSubgroup) :
          Set P.toSubgroup) :=
    ClassFormation.padicCyclicClosure_isOpen_of_degree_ne_one
      p.1 degree γ hγ
  exact
    hΓ.preimage rangeRestriction.continuous_toFun

theorem numberFieldTowerFinitePadicCyclicImageDegree_injective
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (n : ℕ) (hn : 0 < n)
    (hdegree :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ =
        (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n)
    (hprimary :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) τ ∈
        CommGroup.primaryComponent
          ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
            extensionSubgroup
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          p.1) :
    let P :=
      numberFieldTowerFinitePadicImage
        (K := K) (L := L) p
    let γ : P.toSubgroup :=
      numberFieldTowerFinitePadicRangeRestriction
        (K := K) (L := L) p τ
    Function.Injective
      (((numberFieldTowerFinitePadicImageDegree
          (K := K) (L := L) p).comp
        (continuousSubgroupSubtype
          (ClassFormation.padicCyclicClosure γ).toSubgroup)) :
        ClassFormation.padicCyclicClosure γ →
          Multiplicative ℤ_[p.1]) := by
  dsimp only
  let H :=
    numberFieldTowerBaseSubgroup K L
  let T :=
    numberFieldTowerTopSubgroup L
  let N :=
    extensionSubgroup H T
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let Q := H.toSubgroup ⧸ N
  let P :=
    numberFieldTowerFinitePadicImage
      (K := K) (L := L) p
  let γ : P.toSubgroup :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p τ
  let finiteProjection :
      P.toSubgroup →ₜ* Q :=
    { toFun := fun z => z.1.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun :=
        continuous_fst.comp continuous_subtype_val }
  let degree :=
    numberFieldTowerFinitePadicImageDegree
      (K := K) (L := L) p
  let extensionSubgroupClosed : IsClosed (N : Set H.toSubgroup) :=
    extensionSubgroup_isClosed H T
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let extensionSubgroupFiniteIndex : N.FiniteIndex :=
    N.finiteIndex_of_finite_quotient
  let quotientDiscreteTopology : DiscreteTopology Q :=
    QuotientGroup.discreteTopology
      (N.isOpen_of_isClosed_of_finiteIndex
        extensionSubgroupClosed)
  obtain ⟨m, hm⟩ := hprimary
  apply
    ClassFormation.padicCyclicClosure_degree_injective_of_primePower_finiteCoordinate
        p.1 finiteProjection degree
        (γ := γ) (m := m) (n := n)
  · intro x y hxy
    apply Subtype.ext
    exact hxy
  · exact hn
  · exact hm
  · exact hdegree

theorem
    numberFieldTowerFinitePadicCyclicPreimage_inf_padicKernel_le_extensionSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (n : ℕ) (hn : 0 < n)
    (hdegree :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ =
        (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n)
    (hprimary :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) τ ∈
        CommGroup.primaryComponent
          ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
            extensionSubgroup
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          p.1) :
    (numberFieldTowerFinitePadicCyclicPreimage
          (K := K) (L := L) p τ).toSubgroup ⊓
        (numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p).toMonoidHom.ker ≤
      extensionSubgroup
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let T :=
    numberFieldTowerTopSubgroup L
  let N :=
    extensionSubgroup H T
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let P :=
    numberFieldTowerFinitePadicImage
      (K := K) (L := L) p
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let γ : P.toSubgroup :=
    rangeRestriction τ
  let Γ :=
    ClassFormation.padicCyclicClosure γ
  let degree :=
    numberFieldTowerFinitePadicImageDegree
      (K := K) (L := L) p
  have hinjective :=
    numberFieldTowerFinitePadicCyclicImageDegree_injective
      (K := K) (L := L) p τ n hn hdegree hprimary
  intro u hu
  let z : Γ.toSubgroup :=
    ⟨rangeRestriction u, hu.1⟩
  have hz : z = 1 := by
    apply hinjective
    change
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p u =
        1
    exact hu.2
  have hfinite :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) u =
        1 := by
    have hzfinite :=
      congrArg (fun w : Γ.toSubgroup => w.1.1.1) hz
    exact hzfinite
  exact
    (QuotientGroup.eq_one_iff (N := N) u).mp hfinite

noncomputable def numberFieldTowerFinitePadicCyclicFixedSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    ClosedSubgroup (Gal(SeparableClosure ℚ / ℚ)) := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  exact
    { toSubgroup :=
        U.toSubgroup.map H.toSubgroup.subtype
      isClosed' := by
        change
          IsClosed
            (Subtype.val ''
              (U : Set H.toSubgroup))
        exact
          H.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap
            (U : Set H.toSubgroup) U.isClosed' }

theorem numberFieldTowerFinitePadicCyclicFixedSubgroup_generator_mem
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    (τ : Gal(SeparableClosure ℚ / ℚ)) ∈
      (numberFieldTowerFinitePadicCyclicFixedSubgroup
        (K := K) (L := L) p τ).toSubgroup := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let γ :=
    rangeRestriction τ
  let Γ :=
    ClassFormation.padicCyclicClosure γ
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  change
    (τ : Gal(SeparableClosure ℚ / ℚ)) ∈
      U.toSubgroup.map H.toSubgroup.subtype
  refine ⟨τ, ?_, rfl⟩
  change rangeRestriction τ ∈ Γ.toSubgroup
  exact
    (ClassFormation.padicCyclicClosureGenerator γ).2

theorem numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    (numberFieldTowerFinitePadicCyclicFixedSubgroup
          (K := K) (L := L) p τ).toSubgroup ≤
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  rintro _ ⟨u, _, rfl⟩
  exact u.2

theorem
    numberFieldTowerFinitePadicCyclicFixedSubgroup_extension_normal
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    (extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerFinitePadicCyclicFixedSubgroup
        (K := K) (L := L) p τ)
      (numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
        (K := K) (L := L) p τ)).Normal := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  let S :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup
      (K := K) (L := L) p τ
  let hSH :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
      (K := K) (L := L) p τ
  have hU : U.toSubgroup.Normal :=
    numberFieldTowerFinitePadicCyclicPreimage_normal
      (K := K) (L := L) p τ
  have hext :
      extensionSubgroup H S hSH =
        U.toSubgroup := by
    ext u
    rw [mem_extensionSubgroup_iff]
    change
      u.1 ∈ U.toSubgroup.map H.toSubgroup.subtype ↔
        u ∈ U.toSubgroup
    constructor
    · rintro ⟨z, hz, hzu⟩
      have hzu' : z = u :=
        Subtype.ext hzu
      exact hzu' ▸ hz
    · intro hu
      exact ⟨u, hu, rfl⟩
  exact hext.symm ▸ hU

theorem
    numberFieldTowerFinitePadicCyclicFixedSubgroup_extensionSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    extensionSubgroup
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerFinitePadicCyclicFixedSubgroup
          (K := K) (L := L) p τ)
        (numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
          (K := K) (L := L) p τ) =
      (numberFieldTowerFinitePadicCyclicPreimage
        (K := K) (L := L) p τ).toSubgroup := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  ext u
  rw [mem_extensionSubgroup_iff]
  change
    u.1 ∈ U.toSubgroup.map H.toSubgroup.subtype ↔
      u ∈ U.toSubgroup
  constructor
  · rintro ⟨z, hz, hzu⟩
    have hzu' : z = u :=
      Subtype.ext hzu
    exact hzu' ▸ hz
  · intro hu
    exact ⟨u, hu, rfl⟩

theorem
    numberFieldTowerFinitePadicCyclicFixedSubgroup_inf_absolutePadicKernel_le_topSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (n : ℕ) (hn : 0 < n)
    (hdegree :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ =
        (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n)
    (hprimary :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) τ ∈
        CommGroup.primaryComponent
          ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
            extensionSubgroup
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          p.1) :
    (numberFieldTowerFinitePadicCyclicFixedSubgroup
          (K := K) (L := L) p τ).toSubgroup ⊓
        (rationalSeparableClosurePadicCyclotomicDegree
          p).toMonoidHom.ker ≤
      (numberFieldTowerTopSubgroup L).toSubgroup := by
  let T :=
    numberFieldTowerTopSubgroup L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  have hrelative :=
    numberFieldTowerFinitePadicCyclicPreimage_inf_padicKernel_le_extensionSubgroup
      (K := K) (L := L) p τ n hn hdegree hprimary
  intro σ hσ
  obtain ⟨u, huU, huσ⟩ := hσ.1
  have huDegree :
      u ∈
        (numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p).toMonoidHom.ker := by
    change
      rationalSeparableClosurePadicCyclotomicDegree
          p u.1 =
        1
    calc
      rationalSeparableClosurePadicCyclotomicDegree p u.1 =
          rationalSeparableClosurePadicCyclotomicDegree p σ :=
        congrArg
          (rationalSeparableClosurePadicCyclotomicDegree p) huσ
      _ = 1 := hσ.2
  have huN :=
    hrelative ⟨huU, huDegree⟩
  change σ ∈ T.toSubgroup
  exact huσ ▸ huN

theorem numberFieldTowerFinitePadicCyclicFixedSubgroup_isOpen
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (hτ :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ ≠
        1) :
    IsOpen
      ((numberFieldTowerFinitePadicCyclicFixedSubgroup
          (K := K) (L := L) p τ :
        ClosedSubgroup
          (Gal(SeparableClosure ℚ / ℚ))) :
        Set (Gal(SeparableClosure ℚ / ℚ))) := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  change
    IsOpen
      (Subtype.val '' (U : Set H.toSubgroup))
  exact
    (numberFieldTowerBaseSubgroup_isOpen K L).isOpenMap_subtype_val
      (U : Set H.toSubgroup)
      (numberFieldTowerFinitePadicCyclicPreimage_isOpen
        (K := K) (L := L) p τ hτ)

noncomputable def
    numberFieldTowerFinitePadicCyclicGaloisSubextension
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (hτ :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ ≠
        1) :
    FiniteGaloisSubextension
      (numberFieldTowerBaseSubgroup K L) where
  field :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup
      (K := K) (L := L) p τ
  below :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
      (K := K) (L := L) p τ
  normal :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup_extension_normal
      (K := K) (L := L) p τ
  finite := by
    rw [
      numberFieldTowerFinitePadicCyclicFixedSubgroup_extensionSubgroup
        (K := K) (L := L) p τ]
    exact
      Subgroup.quotient_finite_of_isOpen
        (numberFieldTowerFinitePadicCyclicPreimage
          (K := K) (L := L) p τ).toSubgroup
        (numberFieldTowerFinitePadicCyclicPreimage_isOpen
          (K := K) (L := L) p τ hτ)

noncomputable def numberFieldTowerFinitePadicAuxiliaryAbstractField
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (hτ :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ ≠
        1) :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  ((numberFieldTowerFinitePadicCyclicGaloisSubextension
      (K := K) (L := L) p τ hτ).toFiniteAbstractFieldExtension
    (K := numberFieldTowerFiniteAbstractField K L)).field

noncomputable def
    numberFieldTowerFinitePadicAuxiliaryCompositumSubextension
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    FiniteAbelianSubextension
      (numberFieldTowerFinitePadicCyclicFixedSubgroup
        (K := K) (L := L) p τ) :=
  (numberFieldTowerFiniteAbelianSubextension K L).baseChange
    (numberFieldTowerFinitePadicCyclicFixedSubgroup
      (K := K) (L := L) p τ)
    (numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
      (K := K) (L := L) p τ)

theorem
    numberFieldTowerFinitePadicAuxiliaryCompositumSubextension_isUnramified
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (n : ℕ) (hn : 0 < n)
    (hdegree :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ =
        (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n)
    (hprimary :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) τ ∈
        CommGroup.primaryComponent
          ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
            extensionSubgroup
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          p.1) :
    (numberFieldTowerFinitePadicAuxiliaryCompositumSubextension
        (K := K) (L := L) p τ).toFiniteGaloisExtension.IsUnramified
      rationalCyclotomicDegreeData := by
  let : Algebra ℚ rationalCyclotomicZHatField :=
    rationalCyclotomicZHatField.algebra'
  let : @Normal ℚ rationalCyclotomicZHatField _ _
      rationalCyclotomicZHatField.algebra' :=
    rationalCyclotomicZHatField_normal
  let S :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup
      (K := K) (L := L) p τ
  let T :=
    numberFieldTowerTopSubgroup L
  let P :=
    numberFieldTowerFinitePadicAuxiliaryCompositumSubextension
      (K := K) (L := L) p τ
  apply
    (P.toFiniteGaloisExtension.isUnramified_iff_inertia_le
      rationalCyclotomicDegreeData).2
  intro σ hσ
  change σ ∈ S.toSubgroup ⊓ T.toSubgroup
  refine ⟨hσ.1, ?_⟩
  apply
    numberFieldTowerFinitePadicCyclicFixedSubgroup_inf_absolutePadicKernel_le_topSubgroup
      (K := K) (L := L) p τ n hn hdegree hprimary
  refine ⟨hσ.1, ?_⟩
  change
    rationalSeparableClosurePadicCyclotomicDegree p σ =
      1
  have hdegreeOne :
      rationalCyclotomicZHatFieldGalEquivZHat
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicZHatField σ) =
        1 := by
    exact hσ.2
  apply Multiplicative.toAdd.injective
  change
    zHatToPadicInt p
        (Multiplicative.toAdd
          (rationalCyclotomicZHatFieldGalEquivZHat
            (AlgEquiv.restrictNormalHom
              rationalCyclotomicZHatField σ))) =
      (0 : ℤ_[p.1])
  have hdegreeAdd :=
    congrArg Multiplicative.toAdd hdegreeOne
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatFieldGalEquivZHat
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicZHatField σ)) =
      0 at hdegreeAdd
  rw [hdegreeAdd]
  exact map_zero (zHatToPadicInt p)

end Reciprocity
end GlobalClassFieldTheory
end
end


-- Catalan.Thaine.AuxiliaryResidueHom
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma exists_auxiliary_residue_hom
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (v : HeightOneSpectrum (𝓞 (A3.F p)))
    (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell))) [P.asIdeal.LiesOver v.asIdeal]
    (hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal)
    (red : 𝓞 (A3.F p) →+* ZMod ell) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = v.asIdeal) :
    ∃ redB : 𝓞 (A3.Bsub p ell) →+* ZMod ell,
      Function.Surjective redB ∧ RingHom.ker redB = P.asIdeal ∧
      (∀ x : 𝓞 (A3.F p), redB (algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell)) x) = red x) ∧
      (∀ (sigma : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell) (x : 𝓞 (A3.Bsub p ell)),
        redB (A3.integralAut sigma x) = redB x) ∧
      ∀ s : (ZMod ell)ˣ, redB (auxiliaryUniformizerRatio p ell s) = (s : ZMod ell) := by
  obtain ⟨hf, _, _, hinertia⟩ := auxiliary_prime_fiber p ell hpe v P hellv
  obtain ⟨redB, hsurjB, hkerB, hcomp⟩ := exists_residue_extension_of_inertia_one
    (A3.F p) (A3.Bsub p ell) (ZMod ell) v P hf red hsurj hker
  refine ⟨redB, hsurjB, hkerB, hcomp, ?_, ?_⟩
  · intro sigma x
    have hmem : A3.integralAut sigma x - x ∈ RingHom.ker redB := by
      rw [hkerB]
      exact (hinertia sigma).2 x
    have hzero : redB (A3.integralAut sigma x - x) = 0 := hmem
    have hzero' : redB (A3.integralAut sigma x) - redB x = 0 := by
      calc
        _ = redB (A3.integralAut sigma x - x) := (map_sub redB _ _).symm
        _ = 0 := hzero
    exact sub_eq_zero.mp hzero'
  · intro s
    have hellP : (ell : 𝓞 (A3.Bsub p ell)) ∈ P.asIdeal := by
      simpa only [map_natCast] using (Ideal.mem_of_liesOver P.asIdeal v.asIdeal _).mp hellv
    have hres := (auxiliaryUniformizerRatio_residue p ell s P hellP).2
    have hmem : auxiliaryUniformizerRatio p ell s - ((s : ZMod ell).val : 𝓞 (A3.Bsub p ell)) ∈
        P.asIdeal := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      simpa only [map_natCast] using hres
    have hzero : redB (auxiliaryUniformizerRatio p ell s -
        ((s : ZMod ell).val : 𝓞 (A3.Bsub p ell))) = 0 := by
      change auxiliaryUniformizerRatio p ell s -
        ((s : ZMod ell).val : 𝓞 (A3.Bsub p ell)) ∈ RingHom.ker redB
      rw [hkerB]
      exact hmem
    have hzero' : redB (auxiliaryUniformizerRatio p ell s) -
        redB ((s : ZMod ell).val : 𝓞 (A3.Bsub p ell)) = 0 := by
      calc
        _ = redB (auxiliaryUniformizerRatio p ell s -
          ((s : ZMod ell).val : 𝓞 (A3.Bsub p ell))) := (map_sub redB _ _).symm
        _ = 0 := hzero
    have heq := sub_eq_zero.mp hzero'
    simpa only [map_natCast, ZMod.natCast_zmod_val] using heq

end Catalan.Thaine
end
end


-- Catalan.Thaine.AuxiliaryLocalExponent
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma exists_auxiliary_residue_hom_with_multiplicity
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (v : HeightOneSpectrum (𝓞 (A3.F p)))
    (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell))) [P.asIdeal.LiesOver v.asIdeal]
    (hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal)
    (red : 𝓞 (A3.F p) →+* ZMod ell) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = v.asIdeal) :
    ∃ redB : 𝓞 (A3.Bsub p ell) →+* ZMod ell,
      Function.Surjective redB ∧ RingHom.ker redB = P.asIdeal ∧
      (∀ x : 𝓞 (A3.F p), redB (algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell)) x) = red x) ∧
      ∀ (tau : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell) (s : (ZMod ell)ˣ),
        tau (auxiliaryRoot p ell) = auxiliaryRoot p ell ^ (s : ZMod ell).val →
        ∀ (alpha : 𝓞 (A3.Bsub p ell)) (eta : (𝓞 (A3.Bsub p ell))ˣ), alpha ≠ 0 →
          A3.integralAut tau alpha = (eta : 𝓞 (A3.Bsub p ell)) * alpha →
          redB (eta : 𝓞 (A3.Bsub p ell)) =
            (s : ZMod ell) ^ multiplicity P.asIdeal (Ideal.span {alpha}) := by
  obtain ⟨redB, hsurjB, hkerB, hcomp, hinertia, hratio⟩ :=
    exists_auxiliary_residue_hom p ell hpe v P hellv red hsurj hker
  refine ⟨redB, hsurjB, hkerB, hcomp, ?_⟩
  intro tau s htau alpha eta halpha heta
  have hellP : (ell : 𝓞 (A3.Bsub p ell)) ∈ P.asIdeal := by
    simpa only [map_natCast] using (Ideal.mem_of_liesOver P.asIdeal v.asIdeal _).mp hellv
  have hpres := ((auxiliary_prime_fiber p ell hpe v P hellv).2.2.2 tau).1
  have heq := residue_coboundary_eq_pow_multiplicity (𝓞 (A3.Bsub p ell)) (ZMod ell)
    P (A3.integralAut tau) hpres redB hkerB (hinertia tau)
    (auxiliaryUniformizer p ell) (auxiliaryUniformizerRatio p ell s) alpha eta
    (auxiliary_prime_ramification p ell hpe v P hellv).2
    (auxiliaryUniformizerRatio_residue p ell s P hellP).1
    (auxiliaryUniformizer_action p ell tau s htau) halpha heta
  simpa only [hratio] using heq

end Catalan.Thaine
end
end


-- Catalan.Thaine.CircularPrincipalData
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma exists_circular_invariant_principal_data
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (d : (𝓞 (A3.F p))ˣ) (hd : d ∈ realCircularUnits p)
    (s : (ZMod ell)ˣ) (hs : ∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s) :
    ∃ alpha : 𝓞 (A3.Bsub p ell), alpha ≠ 0 ∧
      (∀ sigma : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
        Ideal.map (A3.integralAut sigma).toRingHom (Ideal.span {alpha}) = Ideal.span {alpha}) ∧
      ∀ (v : HeightOneSpectrum (𝓞 (A3.F p)))
        (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell))),
        P.asIdeal.LiesOver v.asIdeal → (ell : 𝓞 (A3.F p)) ∈ v.asIdeal →
        ∀ red : 𝓞 (A3.F p) →+* ZMod ell, Function.Surjective red → RingHom.ker red = v.asIdeal →
          red ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p)) =
            (s : ZMod ell) ^ multiplicity P.asIdeal (Ideal.span {alpha}) := by
  obtain ⟨eta, tau, alpha, halpha, htau, _, hgen, heta, _, hres⟩ :=
    exists_circular_hilbert90_data p ell hp2 hpe hell d hd s hs
  refine ⟨alpha, halpha, ?_, ?_⟩
  · exact principal_ideal_fixed_of_cyclic_coboundary (A3.F p) (A3.Bsub p ell)
      tau hgen eta alpha heta
  · intro v P hOver hellv red hsurj hker
    have circularLocalPrimeOver : P.asIdeal.LiesOver v.asIdeal := hOver
    obtain ⟨redB, _, hkerB, hcomp, hformula⟩ :=
      exists_auxiliary_residue_hom_with_multiplicity p ell hpe v P hellv red hsurj hker
    have hellP : (ell : 𝓞 (A3.Bsub p ell)) ∈ P.asIdeal := by
      simpa only [map_natCast] using (Ideal.mem_of_liesOver P.asIdeal v.asIdeal _).mp hellv
    have hmem := hres P.asIdeal inferInstance hellP
    have hzero : redB ((eta : 𝓞 (A3.Bsub p ell)) -
        algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell))
          ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p))) = 0 := by
      change _ ∈ RingHom.ker redB
      rwa [hkerB]
    have hzero' : redB (eta : 𝓞 (A3.Bsub p ell)) -
        redB (algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell))
          ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p))) = 0 := by
      calc
        _ = redB ((eta : 𝓞 (A3.Bsub p ell)) -
            algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell))
              ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p))) :=
          (map_sub redB _ _).symm
        _ = 0 := hzero
    rw [hcomp] at hzero'
    have hetaD : redB (eta : 𝓞 (A3.Bsub p ell)) =
        red ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p)) :=
      sub_eq_zero.mp hzero'
    rw [← hetaD]
    exact hformula tau s htau alpha eta halpha heta

end Catalan.Thaine
end
end

