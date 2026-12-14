import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book079KummerTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book081LocalClassFieldTheory

-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.AmbientPrimeWitnessComparison
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

theorem
    ambientEmbeddedPrimeWitness_local
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (z : Group.Abelianization Gal(E / F)) :
    localArtinMonoidHom F E
        (ambientEmbeddedPrimeWitness K F E j e z) =
      z := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    apply (AlgHom.fieldRange i).fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  let hSourceFinite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below) :=
    EI.finite
  let hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  let hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, ambientEmbeddedAbsoluteQuotientFinite K F i⟩
  let qF :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      F E jI
  let RF :=
    (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)
  let _hRFFinite : Finite
      (RF.field.toSubgroup ⧸
        extensionSubgroup RF.field EI.field EI.below) := by
    change Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below)
    exact hSourceFinite
  let RH :=
    H.toFiniteResidueAbstractField (localResidueDatum K)
  let zF : Group.Abelianization EI.extensionQuotient :=
    qF.abelianizationCongr.symm z
  let q :=
    Classical.choose (QuotientGroup.mk_surjective zF)
  have hq :=
    Classical.choose_spec (QuotientGroup.mk_surjective zF)
  let sigma :=
    Classical.choose
      ((localResidueDatum F).frobeniusRestriction_surjective
        RF EI.field EI.below q)
  have hsigma :=
    Classical.choose_spec
      ((localResidueDatum F).frobeniusRestriction_surjective
        RF EI.field EI.below q)
  let sigmaH :=
    intrinsicFrobeniusElementToAmbientEmbeddedField
      K F E j e sigma
  let SF :=
    (localResidueDatum F).frobeniusFixedField
      RF EI.field EI.below sigma
  let hSFB :=
    (localResidueDatum F).frobeniusFixedField_le
      RF EI.field EI.below sigma
  let hSFabsolute :=
    (localResidueDatum F).frobeniusFixedField_absoluteFinite
      (intrinsicFiniteAbstractBase F) EI.field EI.below sigma
  let hSFfinite :=
    (localResidueDatum F).frobeniusFixedField_finite
      RF EI.field EI.below sigma
  let _hSFFinite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) SF hSFB) := by
    change Finite
      (RF.field.toSubgroup ⧸
        extensionSubgroup RF.field SF hSFB)
    exact hSFfinite
  let SigmaF : FiniteAbstractField
      Gal(SeparableClosure F / F) :=
    ⟨SF, hSFabsolute⟩
  let LF :=
    abstractFixedField F (SeparableClosure F) SF
  let SH :=
    (localResidueDatum K).frobeniusFixedField
      RH J₀ hJH sigmaH
  let hSHH :=
    (localResidueDatum K).frobeniusFixedField_le
      RH J₀ hJH sigmaH
  let hSHabsolute :=
    (localResidueDatum K).frobeniusFixedField_absoluteFinite
      H J₀ hJH sigmaH
  let LH :=
    abstractRelativeFixedField K (SeparableClosure K) hSHH
  let iLH : F →ₐ[K] LH :=
    i.codRestrict (LH.restrictScalars K).toSubalgebra (fun x => by
      change i x ∈ IntermediateField.fixedField SH.toSubgroup
      rw [IntermediateField.mem_fixedField_iff]
      intro rho hrho
      have hrhoH : rho ∈ H₀.toSubgroup :=
        hSHH hrho
      change rho (i x) = i x
      change
        rho ∈ (AlgHom.fieldRange i).fixingSubgroup at hrhoH
      rw [IntermediateField.mem_fixingSubgroup_iff] at hrhoH
      exact hrhoH (i x) ⟨x, rfl⟩)
  let phi : LF ≃+* LH := by
    letI : Algebra F LH := iLH.toRingHom.toAlgebra
    exact
      (intrinsicFrobeniusFixedFieldEquivAmbientEmbeddedField
        K F E j e sigma).toRingEquiv
  have hphi (x : LF) :
      ((phi x : LH) : SeparableClosure K) =
        e (x : SeparableClosure F) := by
    exact
      intrinsicFrobeniusFixedFieldEquivAmbientEmbeddedField_apply_val
        K F E j e sigma x
  let : FiniteDimensional F
      (abstractFixedField F (SeparableClosure F) SF) :=
    abstractFixedField_finiteDimensional
      F (SeparableClosure F) SF hSFabsolute
  let : NontriviallyNormedField
      (abstractFixedField F (SeparableClosure F) SF) :=
    finiteExtensionSpectralNormedField
      F (abstractFixedField F (SeparableClosure F) SF)
  let : ValuativeRel
      (abstractFixedField F (SeparableClosure F) SF) :=
    finiteExtensionSpectralValuativeRel
      F (abstractFixedField F (SeparableClosure F) SF)
  let : IsNonarchimedeanLocalField
      (abstractFixedField F (SeparableClosure F) SF) :=
    finiteExtensionSpectralIsNonarchimedeanLocalField
      F (abstractFixedField F (SeparableClosure F) SF)
  let : Valuation.HasExtension
      (ValuativeRel.valuation F)
      (ValuativeRel.valuation
        (abstractFixedField F (SeparableClosure F) SF)) :=
    finiteExtensionSpectralValuation_hasExtension
      F (abstractFixedField F (SeparableClosure F) SF)
  let : FiniteDimensional K LH :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) SH hSHabsolute
  let iH : LH →ₐ[K] SeparableClosure K :=
    LH.val.restrictScalars K
  let : Algebra.IsSeparable K LH := by
    let : IsScalarTower K LH (SeparableClosure K) :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        intro x
        exact (iH.commutes x).symm)
    exact
      Algebra.isSeparable_tower_bot_of_isSeparable
        K LH (SeparableClosure K)
  let : NontriviallyNormedField LH :=
    finiteExtensionSpectralNormedField K LH
  let : ValuativeRel LH :=
    finiteExtensionSpectralValuativeRel K LH
  let : IsNonarchimedeanLocalField LH :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K LH
  let : Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation LH) :=
    finiteExtensionSpectralValuation_hasExtension K LH
  have hsourceRing :
      (localSeparableValuationSubring F).comap LF.val.toRingHom =
        (ValuativeRel.valuation LF).valuationSubring :=
    localSeparableValuationSubring_comap_embedding F LF LF.val
  have htargetRing :
      (localSeparableValuationSubring K).comap iH.toRingHom =
        (ValuativeRel.valuation LH).valuationSubring :=
    localSeparableValuationSubring_comap_embedding K LH iH
  have hmem (x : LF) :
      x ∈ (ValuativeRel.valuation LF).valuationSubring ↔
        phi x ∈ (ValuativeRel.valuation LH).valuationSubring := by
    rw [← hsourceRing, ← htargetRing]
    change
      (x : SeparableClosure F) ∈ localSeparableValuationSubring F ↔
        ((phi x : LH) : SeparableClosure K) ∈
          localSeparableValuationSubring K
    rw [hphi x]
    have hvaluation :=
      localSeparableValuationSubring_eq_comap_finiteExtensionEquiv
        K F i e
    rw [hvaluation]
    rfl
  let pF :=
    chosenValuationOneUnitOfRingEquiv LF LH phi hmem
  have hpFvalue :=
    chosenValuationOneUnitOfRingEquiv_source LF LH phi hmem
  let piF : ambientFixedAddSubgroup
      (intrinsicAbsoluteUnits F) SF :=
    abstractFixedFieldUnitsEquivGaloisFixed
      F (SeparableClosure F) SF
        (Additive.ofMul pF)
  have hpiF :
      (localHenselianValuation F).IsPrimeElement SigmaF piF := by
    exact
      localHenselianValuation_isPrimeElement_abstractFixedField
        F SigmaF pF hpFvalue
  let xPrime : Fˣ :=
    normUnits F LF pF
  have hnormF :
      relativeNorm (intrinsicAbsoluteUnits F)
          (intrinsicAbstractBase F) SF hSFB piF =
        baseUnitsEquivGaloisAmbientFixed F (SeparableClosure F)
          (Additive.ofMul xPrime) := by
    exact
      relativeNorm_intrinsicAbstractBase_abstractFixedFieldUnit
        F SF hSFB pF
  have hconcretePrime :
      concreteNormResidueSymbolOfEmbedding
          F E jI
          (localResidueDatum F)
          (localHenselianValuation F)
          (separableClosureUnits_isClassFormation F) xPrime =
        Group.Abelianization.of (qF q) := by
    have hprime :=
      concreteNormResidueSymbolOfEmbedding_apply_primeNorm
        F E jI
        (localResidueDatum F)
        (localHenselianValuation F)
        (separableClosureUnits_isClassFormation F)
        q sigma hsigma piF hpiF xPrime
        (by
          simpa only [RF, SF, hSFB] using hnormF.symm)
    exact hprime
  have hqz :
      qF.abelianizationCongr (Group.Abelianization.of q) = z := by
    calc
      qF.abelianizationCongr (Group.Abelianization.of q) =
          qF.abelianizationCongr zF :=
        congrArg qF.abelianizationCongr hq
      _ = z :=
        qF.abelianizationCongr.apply_symm_apply z
  have hconcretePrimeZ :
      concreteNormResidueSymbolOfEmbedding
          F E jI
          (localResidueDatum F)
          (localHenselianValuation F)
          (separableClosureUnits_isClassFormation F) xPrime = z := by
    rw [hconcretePrime, ← hqz]
    exact (abelianizationCongr_of qF q).symm
  have hxWitness :
      ambientEmbeddedPrimeWitness K F E j e z = xPrime := by
    rfl
  rw [hxWitness]
  exact
    (DFunLike.congr_fun
      (localArtinMonoidHom_eq_of_embedding F E jI) xPrime).trans
      hconcretePrimeZ

theorem
    ambientEmbeddedPrimeWitness_symbol
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (z : Group.Abelianization Gal(E / F)) :
    ambientEmbeddedPrimeSymbolProperty K F E j e z := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    apply (AlgHom.fieldRange i).fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  let hSourceFinite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below) :=
    EI.finite
  let hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  let hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, ambientEmbeddedAbsoluteQuotientFinite K F i⟩
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  have hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phiF : F ≃ₐ[K] F₀ :=
    (i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)
  let qF :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      F E jI
  let q₀ :=
    abstractExtensionQuotientEquivGaloisGroup
      K (SeparableClosure K) H₀ J₀ hJH hTargetNormal
  let RF :=
    (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)
  let _hRFFinite : Finite
      (RF.field.toSubgroup ⧸
        extensionSubgroup RF.field EI.field EI.below) := by
    change Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below)
    exact hSourceFinite
  let RH :=
    H.toFiniteResidueAbstractField (localResidueDatum K)
  let zF : Group.Abelianization EI.extensionQuotient :=
    qF.abelianizationCongr.symm z
  let q :=
    Classical.choose (QuotientGroup.mk_surjective zF)
  let sigma :=
    Classical.choose
      ((localResidueDatum F).frobeniusRestriction_surjective
        RF EI.field EI.below q)
  let sigmaH :=
    intrinsicFrobeniusElementToAmbientEmbeddedField
      K F E j e sigma
  let qAmbient :=
    (localResidueDatum K).frobeniusRestriction
      RH J₀ hJH sigmaH
  let SF :=
    (localResidueDatum F).frobeniusFixedField
      RF EI.field EI.below sigma
  let hSFabsolute :=
    (localResidueDatum F).frobeniusFixedField_absoluteFinite
      (intrinsicFiniteAbstractBase F) EI.field EI.below sigma
  let LF :=
    abstractFixedField F (SeparableClosure F) SF
  let SH :=
    (localResidueDatum K).frobeniusFixedField
      RH J₀ hJH sigmaH
  let hSHH :=
    (localResidueDatum K).frobeniusFixedField_le
      RH J₀ hJH sigmaH
  let hSHfinite :=
    (localResidueDatum K).frobeniusFixedField_finite
      RH J₀ hJH sigmaH
  let _hSHFinite : Finite
      (H₀.toSubgroup ⧸
        extensionSubgroup H₀ SH hSHH) := by
    change Finite
      (RH.field.toSubgroup ⧸
        extensionSubgroup RH.field SH hSHH)
    exact hSHfinite
  let hSHabsolute :=
    (localResidueDatum K).frobeniusFixedField_absoluteFinite
      H J₀ hJH sigmaH
  let LH :=
    abstractRelativeFixedField K (SeparableClosure K) hSHH
  let iLH : F →ₐ[K] LH :=
    i.codRestrict (LH.restrictScalars K).toSubalgebra (fun x => by
      change i x ∈ IntermediateField.fixedField SH.toSubgroup
      rw [IntermediateField.mem_fixedField_iff]
      intro rho hrho
      have hrhoH : rho ∈ H₀.toSubgroup :=
        hSHH hrho
      change rho (i x) = i x
      change
        rho ∈ (AlgHom.fieldRange i).fixingSubgroup at hrhoH
      rw [IntermediateField.mem_fixingSubgroup_iff] at hrhoH
      exact hrhoH (i x) ⟨x, rfl⟩)
  let phi : LF ≃+* LH := by
    letI : Algebra F LH := iLH.toRingHom.toAlgebra
    exact
      (intrinsicFrobeniusFixedFieldEquivAmbientEmbeddedField
        K F E j e sigma).toRingEquiv
  have hphi (x : LF) :
      ((phi x : LH) : SeparableClosure K) =
        e (x : SeparableClosure F) := by
    exact
      intrinsicFrobeniusFixedFieldEquivAmbientEmbeddedField_apply_val
        K F E j e sigma x
  have hphiComm :
      RingHom.comp (algebraMap F₀ LH) phiF.toRingEquiv.toRingHom =
        RingHom.comp phi.toRingHom
          (algebraMap F LF) := by
    let : Algebra F LH := iLH.toRingHom.toAlgebra
    let phiAlg :=
      intrinsicFrobeniusFixedFieldEquivAmbientEmbeddedField
        K F E j e sigma
    apply RingHom.ext
    intro x
    change
      algebraMap F₀ LH (phiF x) =
        phiAlg (algebraMap F LF x)
    calc
      algebraMap F₀ LH (phiF x) =
          algebraMap F LH x := by
        apply LH.val.injective
        rfl
      _ = phiAlg (algebraMap F LF x) :=
        (phiAlg.commutes x).symm
  let : FiniteDimensional F LF :=
    abstractFixedField_finiteDimensional
      F (SeparableClosure F) SF hSFabsolute
  let : NontriviallyNormedField LF :=
    finiteExtensionSpectralNormedField F LF
  let : ValuativeRel LF :=
    finiteExtensionSpectralValuativeRel F LF
  let : IsNonarchimedeanLocalField LF :=
    finiteExtensionSpectralIsNonarchimedeanLocalField F LF
  let : Valuation.HasExtension
      (ValuativeRel.valuation F) (ValuativeRel.valuation LF) :=
    finiteExtensionSpectralValuation_hasExtension F LF
  let : FiniteDimensional K LH :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) SH hSHabsolute
  let : FiniteDimensional K F₀ :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H₀ hHabsolute
  let hF₀LHFinite : FiniteDimensional F₀ LH :=
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H₀ SH hSHH hHabsolute _hSHFinite
  let iH : LH →ₐ[K] SeparableClosure K :=
    LH.val.restrictScalars K
  let : Algebra.IsSeparable K LH := by
    let : IsScalarTower K LH (SeparableClosure K) :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        intro x
        exact (iH.commutes x).symm)
    exact
      Algebra.isSeparable_tower_bot_of_isSeparable
        K LH (SeparableClosure K)
  let hLHNorm : NontriviallyNormedField LH :=
    finiteExtensionSpectralNormedField K LH
  let hLHVal : ValuativeRel LH :=
    finiteExtensionSpectralValuativeRel K LH
  let hLHLocal : IsNonarchimedeanLocalField LH :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K LH
  let : Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation LH) :=
    finiteExtensionSpectralValuation_hasExtension K LH
  have hmem (x : LF) :
      x ∈ (ValuativeRel.valuation LF).valuationSubring ↔
        phi x ∈ (ValuativeRel.valuation LH).valuationSubring := by
    exact
      valuationSubring_mem_iff_of_separableClosureRingEquiv
        F K LF LH LF.val iH e.toRingEquiv
        (localSeparableValuationSubring_eq_comap_finiteExtensionEquiv
          K F i e)
        phi hphi
        x
  let pF :=
    chosenValuationOneUnitOfRingEquiv LF LH phi hmem
  let xPrime : Fˣ :=
    normUnits F LF pF
  let xPrime0 : F₀ˣ :=
    Units.mapEquiv phiF.toMulEquiv xPrime
  have hxWitness :
      ambientEmbeddedPrimeWitness K F E j e z = xPrime := by
    rfl
  have hpHvalue :=
    chosenValuationOneUnitOfRingEquiv_target LF LH phi hmem
  let pH : LHˣ :=
    Units.mapEquiv phi.toMulEquiv pF
  change
    IsNonarchimedeanLocalField.valuationMap LH
      (Additive.ofMul pH) = 1 at hpHvalue
  let SigmaH : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨SH, hSHabsolute⟩
  let piH : ambientFixedAddSubgroup
      (galoisAmbientUnitsRep K (SeparableClosure K)) SH :=
    abstractRelativeFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H₀ SH hSHH
        (Additive.ofMul pH)
  have hpiH :
      (localHenselianValuation K).IsPrimeElement SigmaH piH := by
    exact
      localHenselianValuation_isPrimeElement_abstractFixedField
        K SigmaH pH hpHvalue
  have hambientPrime :
      abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H₀ J₀ hJH (Additive.ofMul xPrime0) =
        Additive.ofMul
          (q₀.abelianizationCongr
            (Group.Abelianization.of qAmbient)) := by
    exact
      abstractFixedFieldNormResidueSymbol_eq_of_transportedValuationOneUnit
        K F LF H J₀ hJH sigmaH
          (_hLHNorm := hLHNorm)
          (_hLHVal := hLHVal)
          (_hLHLocal := hLHLocal)
          (_hF₀LHFinite := hF₀LHFinite)
          phiF.toRingEquiv phi hphiComm hmem hpiH
  have hxPrime0 :
      Units.mapEquiv phiF.toMulEquiv
          (ambientEmbeddedPrimeWitness K F E j e z) =
        xPrime0 := by
    exact congrArg
      (Units.mapEquiv phiF.toMulEquiv) hxWitness
  have hsymbolWitness :
      abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H₀ J₀ hJH
          (Additive.ofMul
            (Units.mapEquiv phiF.toMulEquiv
              (ambientEmbeddedPrimeWitness K F E j e z))) =
        Additive.ofMul
          (q₀.abelianizationCongr
            (Group.Abelianization.of qAmbient)) := by
    exact
      (congrArg
        (fun y : F₀ˣ =>
          abstractFixedFieldNormResidueSymbol
            K (SeparableClosure K)
            (localResidueDatum K)
            (localHenselianValuation K)
            (separableClosureUnits_isClassFormation K)
            H₀ J₀ hJH (Additive.ofMul y))
        hxPrime0).trans hambientPrime
  unfold ambientEmbeddedPrimeSymbolProperty
  exact hsymbolWitness

theorem
    ambientEmbeddedPrimeTransportValue_eq_target
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (z : Group.Abelianization Gal(E / F)) :
    ambientEmbeddedPrimeTransportValue K F E j e z =
      ambientEmbeddedPrimeTarget K F E j e z := by
  have hsymbol :=
    ambientEmbeddedPrimeWitness_symbol K F E j e z
  unfold ambientEmbeddedPrimeSymbolProperty at hsymbol
  exact
    (ambientEmbeddedPrimeTransportValue_eq_target_of_symbol
      K F E j e z hsymbol)

theorem
    ambientEmbeddedPrimeTarget_eq
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (z : Group.Abelianization Gal(E / F)) :
    ambientEmbeddedPrimeTarget K F E j e z = z := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    apply (AlgHom.fieldRange i).fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  let hSourceFinite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below) :=
    EI.finite
  let hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  let hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, ambientEmbeddedAbsoluteQuotientFinite K F i⟩
  let qF :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      F E jI
  let qE :=
    ambientEmbeddedExtensionQuotientEquivGaloisGroup
      K F E j e
  let RF :=
    (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)
  let _hRFFinite : Finite
      (RF.field.toSubgroup ⧸
        extensionSubgroup RF.field EI.field EI.below) := by
    change Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below)
    exact hSourceFinite
  let RH :=
    H.toFiniteResidueAbstractField (localResidueDatum K)
  let zF : Group.Abelianization EI.extensionQuotient :=
    qF.abelianizationCongr.symm z
  let q :=
    Classical.choose (QuotientGroup.mk_surjective zF)
  have hq :=
    Classical.choose_spec (QuotientGroup.mk_surjective zF)
  let sigma :=
    Classical.choose
      ((localResidueDatum F).frobeniusRestriction_surjective
        RF EI.field EI.below q)
  have hsigma :=
    Classical.choose_spec
      ((localResidueDatum F).frobeniusRestriction_surjective
        RF EI.field EI.below q)
  let sigmaH :=
    intrinsicFrobeniusElementToAmbientEmbeddedField
      K F E j e sigma
  let qAmbient :=
    (localResidueDatum K).frobeniusRestriction
      RH J₀ hJH sigmaH
  have hrestriction :
      qE qAmbient = qF q := by
    calc
      qE qAmbient =
          qF ((localResidueDatum F).frobeniusRestriction
            RF EI.field EI.below sigma) :=
        intrinsicFrobeniusRestriction_compatibility_ambientEmbeddedField
          K F E j e sigma
      _ = qF q := congrArg qF hsigma
  have hqz :
      qF.abelianizationCongr (Group.Abelianization.of q) = z := by
    calc
      qF.abelianizationCongr (Group.Abelianization.of q) =
          qF.abelianizationCongr zF :=
        congrArg qF.abelianizationCongr hq
      _ = z :=
        qF.abelianizationCongr.apply_symm_apply z
  have htarget :
      ambientEmbeddedPrimeTarget K F E j e z =
        qE.abelianizationCongr
          (Group.Abelianization.of qAmbient) := by
    rfl
  rw [htarget]
  calc
    qE.abelianizationCongr
        (Group.Abelianization.of qAmbient) =
        Group.Abelianization.of (qE qAmbient) :=
      abelianizationCongr_of qE qAmbient
    _ = Group.Abelianization.of (qF q) :=
      congrArg Group.Abelianization.of hrestriction
    _ = qF.abelianizationCongr
          (Group.Abelianization.of q) :=
      (abelianizationCongr_of qF q).symm
    _ = z := hqz

theorem
    ambientEmbeddedPrimeWitness_ambient
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (z : Group.Abelianization Gal(E / F)) :
    ambientEmbeddedNormResidueAbelianElement K F E j e
        (ambientEmbeddedPrimeWitness K F E j e z) =
      z := by
  calc
    ambientEmbeddedNormResidueAbelianElement K F E j e
        (ambientEmbeddedPrimeWitness K F E j e z) =
        ambientEmbeddedPrimeTransportValue K F E j e z := rfl
    _ = ambientEmbeddedPrimeTarget K F E j e z :=
      ambientEmbeddedPrimeTransportValue_eq_target K F E j e z
    _ = z :=
      ambientEmbeddedPrimeTarget_eq K F E j e z

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.EnlargedSUnitRestriction
section
open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

theorem le_fullSUnitKummerExtension_of_enlargedS
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    E ≤
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S) := by
  have hgenerate :=
    kummerRadicalExtension_enlargedSUnitKummerSubgroup_eq
      (K := K) (Omega := Omega) E n hmu hexponent S
  have hmono := kummerRadicalExtension_mono
    (K := K) (Omega := Omega) n
    (sUnitKummerSubgroup_le_fullSUnitKummerSubgroup
      (K := K) (L := E) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S))
  intro x hx
  apply hmono
  rw [hgenerate]
  exact hx

noncomputable abbrev enlargedSUnitKummerAlgebra
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Algebra E
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S)) :=
  (IntermediateField.inclusion
    (le_fullSUnitKummerExtension_of_enlargedS
      (K := K) (Omega := Omega) E n hmu hexponent S)).toAlgebra

noncomputable def enlargedSUnitKummerRestrictionHom
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K) →*
      Gal(E/K) := by
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
  let : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu hexponent S
  letI : IsScalarTower K E N := by infer_instance
  exact
    AlgEquiv.restrictNormalHom
      (F := K) (K₁ := N) (E := E)

theorem enlargedSUnitKummerRestrictionHom_surjective
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu hexponent S) := by
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
  let _ : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu hexponent S
  let : IsScalarTower K E N := by infer_instance
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
  simpa [enlargedSUnitKummerRestrictionHom, N] using
    (AlgEquiv.restrictNormalHom_surjective
      (F := K) (K₁ := E) (E := N))

noncomputable def enlargedSUnitKummerEmbeddedExtension
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S)) := by
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
  let : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu hexponent S
  let : IsScalarTower K E N := by infer_instance
  exact (IsScalarTower.toAlgHom K E N).fieldRange

theorem enlargedSUnitKummerRestrictionHom_ker_eq_fixingSubgroup
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (enlargedSUnitKummerRestrictionHom
      (K := K) (Omega := Omega) E n hmu hexponent S).ker =
      (enlargedSUnitKummerEmbeddedExtension
        (K := K) (Omega := Omega) E n hmu
        hexponent S).fixingSubgroup := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  let _ : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu hexponent S
  let _ : IsScalarTower K E N := by infer_instance
  let M : IntermediateField K N :=
    (IsScalarTower.toAlgHom K E N).fieldRange
  change
    (AlgEquiv.restrictNormalHom
      (F := K) (K₁ := N) (E := E)).ker =
        M.fixingSubgroup
  ext sigma
  rw [MonoidHom.mem_ker,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hsigma y hy
    rcases hy with ⟨x, rfl⟩
    have hx :
        sigma.restrictNormal E x = x := by
      change
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := N) (E := E) sigma) x =
            (1 : Gal(E/K)) x
      rw [hsigma]
    calc
      sigma (algebraMap E N x) =
          algebraMap E N (sigma.restrictNormal E x) :=
        (AlgEquiv.restrictNormal_commutes sigma E x).symm
      _ = algebraMap E N x :=
        congrArg (algebraMap E N) hx
  · intro hsigma
    apply AlgEquiv.ext
    intro x
    apply (algebraMap E N).injective
    change
      algebraMap E N (sigma.restrictNormal E x) =
        algebraMap E N x
    exact
      (AlgEquiv.restrictNormal_commutes sigma E x).trans
        (hsigma (algebraMap E N x) ⟨x, rfl⟩)

theorem fixedField_enlargedSUnitKummerRestrictionHom_ker
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField.fixedField
        (enlargedSUnitKummerRestrictionHom
          (K := K) (Omega := Omega) E n hmu
          hexponent S).ker =
      enlargedSUnitKummerEmbeddedExtension
        (K := K) (Omega := Omega) E n hmu
        hexponent S := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  rw [
    enlargedSUnitKummerRestrictionHom_ker_eq_fixingSubgroup
      (K := K) (Omega := Omega) E n hmu
      hexponent S]
  exact
    IsGalois.fixedField_fixingSubgroup
      (enlargedSUnitKummerEmbeddedExtension
        (K := K) (Omega := Omega) E n hmu
        hexponent S)

noncomputable def enlargedSUnitKummerCyclicFixedField
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    IntermediateField K
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S)) :=
  IntermediateField.fixedField
    (Subgroup.zpowers
      (sigma :
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K)))

theorem enlargedSUnitKummerEmbeddedExtension_le_cyclicFixedField
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    enlargedSUnitKummerEmbeddedExtension
        (K := K) (Omega := Omega) E n hmu
        hexponent S ≤
      enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        hexponent S sigma := by
  apply (IntermediateField.le_iff_le _ _).2
  rw [
    ← enlargedSUnitKummerRestrictionHom_ker_eq_fixingSubgroup
      (K := K) (Omega := Omega) E n hmu
      hexponent S]
  exact Subgroup.zpowers_le.mpr sigma.2

theorem enlargedSUnitKummerCyclicFixedField_isGalois
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    IsGalois
      (enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        hexponent S sigma)
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S)) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : Finite Gal(N/K) :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  change
    IsGalois
      (IntermediateField.fixedField
        (Subgroup.zpowers (sigma : Gal(N/K)))) N
  exact IsGalois.of_fixed_field N _

theorem enlargedSUnitKummerCyclicFixedField_finrank
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    Module.finrank
        (enlargedSUnitKummerCyclicFixedField
          (K := K) (Omega := Omega) E n hmu
          hexponent S sigma)
        (fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)) =
      orderOf
        (sigma :
          Gal(fullSUnitKummerExtension
            (K := K) (Omega := Omega) n
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := E) n hmu S)/K)) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  change
    Module.finrank
        (IntermediateField.fixedField
          (Subgroup.zpowers (sigma : Gal(N/K)))) N =
      orderOf (sigma : Gal(N/K))
  rw [IntermediateField.finrank_fixedField_eq_card,
    Nat.card_zpowers]

theorem enlargedSUnitKummerCyclicFixedField_isCyclic
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    IsCyclic
      ((fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)) ≃ₐ[
        enlargedSUnitKummerCyclicFixedField
          (K := K) (Omega := Omega) E n hmu
          hexponent S sigma]
        (fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S))) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let P : Subgroup Gal(N/K) :=
    Subgroup.zpowers (sigma : Gal(N/K))
  have hP : IsCyclic P :=
    Subgroup.isCyclic_zpowers (sigma : Gal(N/K))
  exact
    (IntermediateField.subgroupEquivAlgEquiv P).isCyclic.mp
      hP

theorem orderOf_enlargedSUnitKummerRestrictionKernel_dvd
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    orderOf
        (sigma :
          Gal(fullSUnitKummerExtension
            (K := K) (Omega := Omega) n
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := E) n hmu S)/K)) ∣
      (n : ℕ) :=
  orderOf_dvd_of_pow_eq_one
    (fullSUnitKummerExtension_galois_pow_eq_one
      (K := K) (Omega := Omega) n hmu
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
      (sigma :
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K)))

theorem exists_orderOf_enlargedSUnitKummerRestrictionKernel_eq_prime_pow
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p v : ℕ) (hp : p.Prime)
    (hn : (n : ℕ) = p ^ v)
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    ∃ k ≤ v,
      orderOf
          (sigma :
            Gal(fullSUnitKummerExtension
              (K := K) (Omega := Omega) n
              (enlargeByFiniteKummerRadicalSupport
                (K := K) (L := E) n hmu S)/K)) =
        p ^ k := by
  apply (Nat.dvd_prime_pow hp).1
  rw [← hn]
  exact
    orderOf_enlargedSUnitKummerRestrictionKernel_dvd
      (K := K) (Omega := Omega) E n hmu
      hexponent S sigma

set_option synthInstance.maxHeartbeats 250000 in

theorem enlargedSUnitKummerCyclicFixedField_ne_top
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker)
    (hsigma :
      (sigma :
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K)) ≠ 1) :
    enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        hexponent S sigma ≠ ⊤ := by
  intro htop
  have hdegree :=
    enlargedSUnitKummerCyclicFixedField_finrank
      (K := K) (Omega := Omega) E n hmu
      hexponent S sigma
  rw [htop, IntermediateField.finrank_top] at hdegree
  exact hsigma (orderOf_eq_one_iff.mp hdegree.symm)

set_option synthInstance.maxHeartbeats 250000 in

theorem exists_pos_orderOf_enlargedSUnitKummerRestrictionKernel_eq_prime_pow
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p v : ℕ) (hp : p.Prime)
    (hn : (n : ℕ) = p ^ v)
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker)
    (hsigma :
      (sigma :
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K)) ≠ 1) :
    ∃ k, 0 < k ∧ k ≤ v ∧
      orderOf
          (sigma :
            Gal(fullSUnitKummerExtension
              (K := K) (Omega := Omega) n
              (enlargeByFiniteKummerRadicalSupport
                (K := K) (L := E) n hmu S)/K)) =
        p ^ k := by
  obtain ⟨k, hkv, horder⟩ :=
    exists_orderOf_enlargedSUnitKummerRestrictionKernel_eq_prime_pow
      (K := K) (Omega := Omega) E n hmu
      hexponent S p v hp hn sigma
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hkzero
    apply hsigma
    apply orderOf_eq_one_iff.mp
    rw [horder, hkzero, pow_zero]
  exact ⟨k, hk, hkv, horder⟩

end KummerTheory
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PowerIndex
section
noncomputable section

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory

namespace LocalFieldTheory.DiscreteValuationField

section CompleteDVF

universe u v

variable {K : Type u} [Field K]

noncomputable instance finite_residueRootsOfUnityGroup
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] :
    Finite
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :=
  Finite.of_equiv F.residueFieldˣ
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits
      F).symm.toEquiv

noncomputable instance finite_valuationSubringUnits_nthPowerKernel
    (F : CompleteDVF.{u, v} K) (n : ℕ) [NeZero n] :
    Finite ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) := by
  apply LocalFieldTheory.finite_nthPowerKernel_of_injective F.valuationSubringˣ Kˣ n
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits F)
  intro a b hab
  apply Units.ext
  apply Subtype.ext
  simpa only [CompleteDVF.coe_valuationSubringUnitsToFieldUnits_apply] using
    congrArg (fun z : Kˣ => (z : K)) hab

noncomputable instance finite_principalUnits_nthPowerKernel
    (F : CompleteDVF.{u, v} K) (n : ℕ) [NeZero n] :
    Finite
      ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) := by
  apply LocalFieldTheory.finite_nthPowerKernel_of_injective
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)
    F.valuationSubringˣ n
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1).subtype
  exact Subtype.val_injective

noncomputable instance finite_valuationSubringUnits_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Finite (F.valuationSubringˣ ⧸ (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) := by
  let e :
      F.valuationSubringˣ ≃*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F).symm
  exact LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv
    F.valuationSubringˣ
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)
    n e

theorem finite_fieldUnits_nthPowerQuotient_of_finite_principalUnits
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  let eField :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃*
        Kˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  let eUnits :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
        F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  let e :
      Kˣ ≃* F.valuationSubringˣ × Multiplicative ℤ :=
    eField.symm.trans
      (MulEquiv.prodCongr eUnits (MulEquiv.refl (Multiplicative ℤ)))
  exact LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv_units_prod_int
    Kˣ F.valuationSubringˣ e

theorem card_fieldUnits_nthPowerQuotient_eq_mul_unit_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite (F.valuationSubringˣ ⧸ (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range)] :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) := by
  let eField :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃*
        Kˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  let eUnits :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
        F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  let e :
      Kˣ ≃* F.valuationSubringˣ × Multiplicative ℤ :=
    eField.symm.trans
      (MulEquiv.prodCongr eUnits (MulEquiv.refl (Multiplicative ℤ)))
  exact
    LocalFieldTheory.card_nthPowerQuotient_eq_mul_of_mulEquiv_units_prod_int
      Kˣ F.valuationSubringˣ (NeZero.ne n) e

theorem card_unit_nthPowerQuotient_eq_mul_roots_principalUnit_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ⧸
            (powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).range) *
        Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) := by
  let e :
      F.valuationSubringˣ ≃*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F).symm
  exact
    LocalFieldTheory.card_nthPowerQuotient_eq_mul_of_mulEquiv_prod
      F.valuationSubringˣ
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) n e

theorem card_residueRoots_nthPowerQuotient_eq_nthPowerKernel
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ) :
    Nat.card
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ⧸
          (powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).range) =
      Nat.card
        ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) := by
  classical
  let e :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ≃*
        F.residueFieldˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits
      F
  have :
      Finite (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :=
    Finite.of_equiv F.residueFieldˣ e.symm.toEquiv
  exact
    LocalFieldTheory.card_nthPowerQuotient_eq_nthPowerKernel
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) n

theorem card_unit_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ) [NeZero n] :
    Nat.card
        ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) =
      Nat.card
          ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) *
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) := by
  let e :
      F.valuationSubringˣ ≃*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F).symm
  exact
    LocalFieldTheory.card_nthPowerKernel_eq_mul_of_mulEquiv_prod
      F.valuationSubringˣ
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) n e

theorem card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n] :
    Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) := by
  let eField :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃*
        Kˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  let eUnits :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
        F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  let e :
      Kˣ ≃* F.valuationSubringˣ × Multiplicative ℤ :=
    eField.symm.trans
      (MulEquiv.prodCongr eUnits (MulEquiv.refl (Multiplicative ℤ)))
  exact
    LocalFieldTheory.card_nthPowerKernel_eq_of_mulEquiv_units_prod_int
      Kˣ F.valuationSubringˣ (NeZero.ne n) e

theorem card_fieldUnits_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n] :
    Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) =
      Nat.card
          ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) *
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) := by
  rw [card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n]
  rw [card_unit_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel
    (F := F) n]

theorem card_unit_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card
          ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) *
        Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) := by
  rw [card_unit_nthPowerQuotient_eq_mul_roots_principalUnit_nthPowerQuotient,
    card_residueRoots_nthPowerQuotient_eq_nthPowerKernel]

theorem card_unit_nthPowerQuotient_eq_mul_unitKernel_of_principalUnit_index
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {n c : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) * c) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) * c := by
  rw [card_unit_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient]
  rw [hprincipal]
  rw [card_unit_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel]
  ring

theorem card_unit_nthPowerQuotient_eq_mul_unitKernel_residue_pow
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
          Nat.card F.residueField ^ a) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) *
        Nat.card F.residueField ^ a :=
  card_unit_nthPowerQuotient_eq_mul_unitKernel_of_principalUnit_index
    (F := F) hprincipal

theorem card_unit_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n c : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) * c) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) * c := by
  rw [card_unit_nthPowerQuotient_eq_mul_unitKernel_of_principalUnit_index
    (F := F) hprincipal]
  rw [card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n]

theorem card_unit_nthPowerQuotient_eq_mul_fieldKernel_residue_pow
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
          Nat.card F.residueField ^ a) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        Nat.card F.residueField ^ a :=
  card_unit_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F := F) hπ hprincipal

theorem card_fieldUnits_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n *
        (Nat.card
            ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) *
          Nat.card
            ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
              (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)) := by
  rw [card_fieldUnits_nthPowerQuotient_eq_mul_unit_nthPowerQuotient
    (F := F) hπ n]
  rw [card_unit_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient
    (F := F) n]

theorem card_principalUnit_nthPowerQuotient_eq_subquotient_of_image_eq
    (F : CompleteDVF.{u, v} K) (n m : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotient
        1 m)]
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) m).subgroupOf ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotient
          1 m) := by
  let U :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration
      F
  let : Finite
      (U.principalUnitSubgroup 1 ⧸
        (U.principalUnitSubgroup m).subgroupOf
          (U.principalUnitSubgroup 1)) :=
    Finite.of_equiv (U.principalUnitSubquotient 1 m)
      (U.principalUnitSubquotientConcreteEquiv 1 m).toEquiv
  calc
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          (U.principalUnitSubgroup 1 ⧸
            (U.principalUnitSubgroup m).subgroupOf
              (U.principalUnitSubgroup 1)) := by
      exact Nat.card_congr
        (QuotientGroup.quotientMulEquivOfEq hpow).toEquiv
    _ = Nat.card (U.principalUnitSubquotient 1 m) :=
      Nat.card_congr
        (U.principalUnitSubquotientConcreteEquiv 1 m).symm.toEquiv

theorem card_principalUnit_nthPowerQuotient_eq_residue_pow_of_image_eq
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n m : ℕ} (hm : 1 ≤ m)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) m).subgroupOf ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card F.residueField ^ (m - 1) := by
  let : Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotient
        1 m) :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.finite_principalUnitSubquotient_of_finite_residue
      F 1 m
  rw [card_principalUnit_nthPowerQuotient_eq_subquotient_of_image_eq
    (F := F) n m hpow]
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.card_principalUnitSubquotient_one_eq_residue_pow_of_uniformizer
      F hπ hm

theorem card_principalUnit_nthPowerQuotient_eq_additive_nsmulQuotient_of_logEquiv
    (F : CompleteDVF.{u, v} K)
    (A : Type*) [AddCommGroup A]
    (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) :=
  LocalFieldTheory.card_nthPowerQuotient_eq_additive_nsmulQuotient_of_mulEquiv
    (A := A) (G := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) n e

theorem card_principalUnit_nthPowerKernel_eq_additive_nsmulKernel_of_logEquiv
    (F : CompleteDVF.{u, v} K)
    (A : Type*) [AddCommGroup A]
    (n : ℕ) [NeZero n]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A) :
    Nat.card ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) =
      Nat.card (LocalFieldTheory.nsmulAddKernel A n) :=
  LocalFieldTheory.card_nthPowerKernel_eq_additive_nsmulKernel_of_mulEquiv
    (A := A) (G := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) n e

theorem card_principalUnit_nthPowerQuotient_eq_additive_quotient_of_logEquiv_nsmulAddSubgroup_eq
    (F : CompleteDVF.{u, v} K)
    (A : Type*) [AddCommGroup A]
    (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (B : AddSubgroup A)
    [Finite (A ⧸ B)]
    (hB : LocalFieldTheory.nsmulAddSubgroup A n = B) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card (A ⧸ B) := by
  rw [card_principalUnit_nthPowerQuotient_eq_additive_nsmulQuotient_of_logEquiv
    (F := F) (A := A) n e]
  rw [hB]

theorem card_principalUnit_nthPowerQuotient_eq_mul_kernel_of_logEquiv
    (F : CompleteDVF.{u, v} K)
    (A : Type*) [AddCommGroup A]
    (n c : ℕ) [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * c) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) * c := by
  rw [card_principalUnit_nthPowerQuotient_eq_additive_nsmulQuotient_of_logEquiv
    (F := F) (A := A) n e]
  rw [hadd]
  rw [card_principalUnit_nthPowerKernel_eq_additive_nsmulKernel_of_logEquiv
    (F := F) (A := A) n e]

theorem card_principalUnit_nthPowerQuotient_eq_mul_kernel_residue_pow_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    (A : Type*) [AddCommGroup A]
    (n a : ℕ) [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card F.residueField ^ a) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
        Nat.card F.residueField ^ a :=
  card_principalUnit_nthPowerQuotient_eq_mul_kernel_of_logEquiv
    (F := F) (A := A) n (Nat.card F.residueField ^ a) e hadd

theorem card_principalUnit_nthPowerQuotient_eq_mul_kernel_residue_pow_of_image_eq_succ_of_kernel_one
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hkernel :
      Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) = 1)
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (a + 1)).subgroupOf
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
        Nat.card F.residueField ^ a := by
  rw [hkernel, one_mul]
  simpa using
    card_principalUnit_nthPowerQuotient_eq_residue_pow_of_image_eq
      (F := F) hπ (n := n) (m := a + 1)
      (Nat.succ_le_succ (Nat.zero_le a)) hpow

theorem PowerIndex.unitQuotient_residuePow_of_principalImage
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hkernel :
      Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) = 1)
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (a + 1)).subgroupOf
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) *
        Nat.card F.residueField ^ a :=
  card_unit_nthPowerQuotient_eq_mul_unitKernel_residue_pow
    (F := F)
    (hprincipal :=
      card_principalUnit_nthPowerQuotient_eq_mul_kernel_residue_pow_of_image_eq_succ_of_kernel_one
        (F := F) hπ (n := n) (a := a) hkernel hpow)

theorem card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    (A : Type*) [AddCommGroup A]
    {n c : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * c) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) * c :=
  card_unit_nthPowerQuotient_eq_mul_unitKernel_of_principalUnit_index
    (F := F)
    (hprincipal :=
      card_principalUnit_nthPowerQuotient_eq_mul_kernel_of_logEquiv
        (F := F) (A := A) n c e hadd)

theorem card_unit_nthPowerQuotient_eq_mul_unitKernel_residue_pow_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    (A : Type*) [AddCommGroup A]
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card F.residueField ^ a) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) *
        Nat.card F.residueField ^ a :=
  card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
    (F := F) (A := A) (n := n) (c := Nat.card F.residueField ^ a) e hadd

theorem card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n c : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) * c) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) * c) := by
  rw [card_fieldUnits_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient
    (F := F) hπ n]
  rw [hprincipal]
  rw [card_fieldUnits_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel
    (F := F) hπ n]
  ring

theorem card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (A : Type*) [AddCommGroup A]
    {n c : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * c) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) * c) :=
  card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F := F) hπ
    (hprincipal :=
      card_principalUnit_nthPowerQuotient_eq_mul_kernel_of_logEquiv
        (F := F) (A := A) n c e hadd)

theorem card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_residue_pow
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
          Nat.card F.residueField ^ a) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n *
        (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
          Nat.card F.residueField ^ a) :=
  card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F := F) hπ hprincipal

theorem card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_residue_pow_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (A : Type*) [AddCommGroup A]
    {n a : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card F.residueField ^ a) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n *
        (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
          Nat.card F.residueField ^ a) :=
  card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
    (F := F) hπ (A := A) (n := n) (c := Nat.card F.residueField ^ a)
    e hadd

theorem PowerIndex.fieldQuotient_residuePow_of_principalImage
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hkernel :
      Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) = 1)
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (a + 1)).subgroupOf
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n *
        (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
          Nat.card F.residueField ^ a) :=
  card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_residue_pow
    (F := F) hπ
    (hprincipal :=
      card_principalUnit_nthPowerQuotient_eq_mul_kernel_residue_pow_of_image_eq_succ_of_kernel_one
        (F := F) hπ (n := n) (a := a) hkernel hpow)

end CompleteDVF

end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.Core
section
open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

theorem galoisRank_le_totalPlaceCard_enlargedS
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+) (hn : 1 < (n : ℕ))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    r ≤
      totalPlaceCard (K := K)
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : Finite Gal(N/K) :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  have hcardE :
      Nat.card Gal(E/K) = (n : ℕ) ^ r := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_pi]
    simp
  have hcardN :
      Nat.card Gal(N/K) =
        (n : ℕ) ^ totalPlaceCard (K := K) S' :=
    card_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  have hexponentE :
      ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1 :=
    galois_pow_eq_one_of_equiv_pi_zmod E n r eG
  have hcardLe :
      Nat.card Gal(E/K) ≤ Nat.card Gal(N/K) :=
    Nat.card_le_card_of_surjective
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponentE S)
      (enlargedSUnitKummerRestrictionHom_surjective
        (K := K) (Omega := Omega) E n hmu
        hexponentE S)
  rw [hcardE, hcardN] at hcardLe
  exact (Nat.pow_le_pow_iff_right hn).mp hcardLe

theorem card_enlargedSUnitKummerRestrictionHom_ker
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+) (hn : 1 < (n : ℕ))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        (enlargedSUnitKummerRestrictionHom
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod E n r eG)
          S).ker =
      (n : ℕ) ^
        (totalPlaceCard (K := K)
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := E) n hmu S) - r) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : Finite Gal(N/K) :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  have hexponentE :
      ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1 :=
    galois_pow_eq_one_of_equiv_pi_zmod E n r eG
  let f : Gal(N/K) →* Gal(E/K) :=
    enlargedSUnitKummerRestrictionHom
      (K := K) (Omega := Omega) E n hmu hexponentE S
  have hf :
      Function.Surjective f :=
    enlargedSUnitKummerRestrictionHom_surjective
      (K := K) (Omega := Omega) E n hmu hexponentE S
  have hcardE :
      Nat.card Gal(E/K) = (n : ℕ) ^ r := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_pi]
    simp
  have hcardN :
      Nat.card Gal(N/K) =
        (n : ℕ) ^ totalPlaceCard (K := K) S' :=
    card_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  have hquotient :
      Nat.card (Gal(N/K) ⧸ f.ker) =
        Nat.card Gal(E/K) :=
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective
        f hf).toEquiv
  have hfactor :
      (n : ℕ) ^ totalPlaceCard (K := K) S' =
        (n : ℕ) ^ r * Nat.card f.ker := by
    rw [← hcardN, ← hcardE, ← hquotient]
    exact
      Subgroup.card_eq_card_quotient_mul_card_subgroup
        f.ker
  have hr :
      r ≤ totalPlaceCard (K := K) S' :=
    galoisRank_le_totalPlaceCard_enlargedS
      (K := K) (Omega := Omega) E n hn hmu r eG S
  have hsplit :
      (n : ℕ) ^ totalPlaceCard (K := K) S' =
        (n : ℕ) ^ r *
          (n : ℕ) ^
            (totalPlaceCard (K := K) S' - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hcancel :
      (n : ℕ) ^ r * Nat.card f.ker =
        (n : ℕ) ^ r *
          (n : ℕ) ^
            (totalPlaceCard (K := K) S' - r) :=
    hfactor.symm.trans hsplit
  exact Nat.eq_of_mul_eq_mul_left
    (pow_pos n.pos r) hcancel

theorem
    exists_enlargedSUnitKummerRestrictionKernelEquivPiZMod
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nonempty
      ((enlargedSUnitKummerRestrictionHom
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod E n r eG)
          S).ker ≃*
        (Fin
            (totalPlaceCard (K := K)
              (enlargeByFiniteKummerRadicalSupport
                (K := K) (L := E) n hmu S) - r) →
          Multiplicative (ZMod (n : ℕ)))) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  let G := Gal(N/K)
  let H := Gal(E/K)
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  have hnOne : 1 < (n : ℕ) := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  have hexponentE :
      ∀ sigma : H, sigma ^ (n : ℕ) = 1 :=
    galois_pow_eq_one_of_equiv_pi_zmod E n r eG
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : Finite G :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  let : IsMulCommutative G :=
    KummerTheory.kummerRadicalExtension_isMulCommutative
      n hmu (fullSUnitKummerSubgroup (K := K) n S').1
  let : Module (ZMod (n : ℕ)) (Additive G) :=
    additiveZModModuleOfPowEqOne (n : ℕ)
      (fullSUnitKummerExtension_galois_pow_eq_one
        (K := K) (Omega := Omega) n hmu S')
  let : Module (ZMod (n : ℕ)) (Additive H) :=
    additiveZModModuleOfPowEqOne (n : ℕ) hexponentE
  have hfreeG : Module.Free (ZMod (n : ℕ)) (Additive G) :=
    fullSUnitKummerExtension_galois_moduleFree
      (K := K) (Omega := Omega) n hnK hmu S'
  let eH :
      Additive H ≃ₗ[ZMod (n : ℕ)]
        (Fin r → ZMod (n : ℕ)) :=
    additivePiLinearEquiv (n : ℕ) eG
  have hfreeH : Module.Free (ZMod (n : ℕ)) (Additive H) :=
    Module.Free.of_equiv eH.symm
  let f : G →* H :=
    enlargedSUnitKummerRestrictionHom
      (K := K) (Omega := Omega) E n hmu
        hexponentE S
  have hf : Function.Surjective f :=
    enlargedSUnitKummerRestrictionHom_surjective
      (K := K) (Omega := Omega) E n hmu
        hexponentE S
  have hcard :
      Nat.card f.ker =
        (n : ℕ) ^
          (totalPlaceCard (K := K) S' - r) :=
    card_enlargedSUnitKummerRestrictionHom_ker
      (K := K) (Omega := Omega) E n hnOne
        hmu r eG S
  exact
    exists_kernelMulEquiv_pi_zmod_of_primePower
      (G := G) (H := H)
      (n : ℕ) p v
      (totalPlaceCard (K := K) S' - r)
      hp hv hn hfreeG hfreeH f hf hcard

noncomputable def
    chosenEnlargedSUnitKummerRestrictionKernelEquivPiZMod
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod E n r eG)
        S).ker ≃*
      (Fin
          (totalPlaceCard (K := K)
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := E) n hmu S) - r) →
        Multiplicative (ZMod (n : ℕ))) :=
  Classical.choice
    (exists_enlargedSUnitKummerRestrictionKernelEquivPiZMod
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)

end KummerTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.AmbientPrimeComparison
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel
open scoped IsMulCommutative

theorem
    exists_localArtin_ambientEmbedded_prime
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (z : Group.Abelianization Gal(E / F)) :
    ∃ x : Fˣ,
      localArtinMonoidHom F E x = z ∧
        ambientEmbeddedNormResidueAbelianElement K F E j e x = z := by
  exact
    ⟨ambientEmbeddedPrimeWitness K F E j e z,
      ambientEmbeddedPrimeWitness_local K F E j e z,
      ambientEmbeddedPrimeWitness_ambient K F E j e z⟩

theorem
    ambientEmbeddedNormResidueAbelianElement_eq_of_normClass_eq
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (a x : Fˣ)
    (h : normClass F E a = normClass F E x) :
    ambientEmbeddedNormResidueAbelianElement K F E j e a =
      ambientEmbeddedNormResidueAbelianElement K F E j e x := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    apply (AlgHom.fieldRange i).fixingSubgroup_le
    intro y hy
    rcases hy with ⟨z, rfl⟩
    exact ⟨algebraMap F E z, rfl⟩
  let hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  let hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  have hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phiF : F ≃ₐ[K] F₀ :=
    (i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)
  let E₀ :=
    abstractRelativeFixedField K (SeparableClosure K) hJH
  have hfixedE :
      abstractFixedField K (SeparableClosure K) J₀ =
        AlgHom.fieldRange j :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange j)
  let phiE : E ≃+* E₀ := by
    change
      E ≃+*
        abstractFixedField K (SeparableClosure K) J₀
    exact
      ((j.equivFieldRange).trans
        (IntermediateField.equivOfEq hfixedE.symm)).toRingEquiv
  let q₀ :=
    abstractExtensionQuotientEquivGaloisGroup
      K (SeparableClosure K) H₀ J₀ hJH hTargetNormal
  let qE :=
    ambientEmbeddedExtensionQuotientEquivGaloisGroup
      K F E j e
  let aF0 : F₀ˣ :=
    Units.mapEquiv phiF.toMulEquiv a
  let xF0 : F₀ˣ :=
    Units.mapEquiv phiF.toMulEquiv x
  have hnormClass0 :
      normClass F₀ E₀ aF0 =
        normClass F₀ E₀ xF0 := by
    exact
      normClass_mapEquiv F E F₀ E₀
        phiF.toRingEquiv phiE
        (by
          apply RingHom.ext
          intro y
          rfl)
        a x h
  have hambientSame :
      abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H₀ J₀ hJH (Additive.ofMul aF0) =
        abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H₀ J₀ hJH (Additive.ofMul xF0) :=
    abstractFixedFieldNormResidueSymbol_eq_of_normClass_eq
      K (SeparableClosure K)
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      H₀ J₀ hJH aF0 xF0 hnormClass0
  change
    qE.abelianizationCongr
        (q₀.abelianizationCongr.symm
          (Additive.toMul
            (abstractFixedFieldNormResidueSymbol
              K (SeparableClosure K)
              (localResidueDatum K)
              (localHenselianValuation K)
              (separableClosureUnits_isClassFormation K)
              H₀ J₀ hJH (Additive.ofMul aF0)))) =
      qE.abelianizationCongr
        (q₀.abelianizationCongr.symm
          (Additive.toMul
            (abstractFixedFieldNormResidueSymbol
              K (SeparableClosure K)
              (localResidueDatum K)
              (localHenselianValuation K)
              (separableClosureUnits_isClassFormation K)
              H₀ J₀ hJH (Additive.ofMul xF0))))
  rw [hambientSame]

theorem
    abelianLocalArtin_eq_ambientEmbeddedNormResidueSymbol_of_equiv
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (a : Fˣ) :
    abelianLocalArtinMonoidHom F E a =
      ambientEmbeddedNormResidueElement K F E j e a := by
  obtain ⟨x, hxLocal, hxAmbient⟩ :=
    exists_localArtin_ambientEmbedded_prime K F E j e
      (localArtinMonoidHom F E a)
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun y => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  have hnormClass :
      normClass F E a = normClass F E x := by
    apply
      (concreteReciprocityEquivOfEmbedding
        F E jI
        (localResidueDatum F)
        (localHenselianValuation F)
        (separableClosureUnits_isClassFormation F)).symm.injective
    change
      concreteNormResidueSymbolOfEmbedding
          F E jI
          (localResidueDatum F)
          (localHenselianValuation F)
          (separableClosureUnits_isClassFormation F) a =
        concreteNormResidueSymbolOfEmbedding
          F E jI
          (localResidueDatum F)
          (localHenselianValuation F)
          (separableClosureUnits_isClassFormation F) x
    have ha :=
      DFunLike.congr_fun
        (localArtinMonoidHom_eq_of_embedding F E jI) a
    have hx :=
      DFunLike.congr_fun
        (localArtinMonoidHom_eq_of_embedding F E jI) x
    rw [← ha, ← hx]
    exact hxLocal.symm
  have hxNormResidue :=
    ambientEmbeddedNormResidueAbelianElement_eq_of_normClass_eq
      K F E j e a x hnormClass
  change
    (Group.Abelianization.equivOfComm (H := Gal(E / F))).symm
        (localArtinMonoidHom F E a) =
      (Group.Abelianization.equivOfComm (H := Gal(E / F))).symm
        (ambientEmbeddedNormResidueAbelianElement K F E j e a)
  apply congrArg (Group.Abelianization.equivOfComm (H := Gal(E / F))).symm
  calc
    localArtinMonoidHom F E a =
        ambientEmbeddedNormResidueAbelianElement K F E j e x :=
      hxAmbient.symm
    _ = ambientEmbeddedNormResidueAbelianElement K F E j e a :=
      hxNormResidue.symm

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.RestrictionKernel
section
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section GeneralKummer

variable {K : Type*} [Field K]
    [NumberField K]

def sUnitKummerPrimeCount
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (r : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) : ℕ :=
  totalPlaceCard (K := K)
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S) - r

noncomputable def sUnitKummerKernelGenerator
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :=
  (chosenEnlargedSUnitKummerRestrictionKernelEquivPiZMod
    (K := K) (Omega := Omega) E n hmu
    p v hp hv hn r eG S).symm
      (Pi.mulSingle i
        (Multiplicative.ofAdd (1 : ZMod (n : ℕ))))

set_option synthInstance.maxHeartbeats 250000 in

theorem iSup_zpowers_sUnitKummerKernelGenerator_eq_top
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (⨆ i :
        Fin
          (sUnitKummerPrimeCount
            (K := K) E n hmu r S),
      Subgroup.zpowers
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)) =
      ⊤ := by
  let e :=
    chosenEnlargedSUnitKummerRestrictionKernelEquivPiZMod
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  let P :
      Subgroup
        (enlargedSUnitKummerRestrictionHom
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod
            (K := K) E n r eG) S).ker :=
    ⨆ i,
      Subgroup.zpowers
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
  change P = ⊤
  apply top_unique
  intro sigma _
  have hsingle
      (i :
        Fin
          (sUnitKummerPrimeCount
            (K := K) E n hmu r S))
      (z : Multiplicative (ZMod (n : ℕ))) :
      e.symm (Pi.mulSingle i z) ∈ P := by
    obtain ⟨m, hm⟩ :=
      ZMod.natCast_zmod_surjective z.toAdd
    have hz :
        z =
          (Multiplicative.ofAdd
            (1 : ZMod (n : ℕ))) ^ m := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]
      simpa using hm.symm
    have hpower : e.symm (Pi.mulSingle i z) =
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) ^ m :=
      (congrArg (fun t : Multiplicative (ZMod (n : ℕ)) =>
        e.symm (Pi.mulSingle i t)) hz).trans
        ((congrArg e.symm
          (Pi.mulSingle_pow i (Multiplicative.ofAdd (1 : ZMod (n : ℕ))) m)).trans
          (map_pow e.symm
            (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n : ℕ)))) m))
    have hmem :=
      P.pow_mem
        ((le_iSup
          (fun i =>
            Subgroup.zpowers
              (sUnitKummerKernelGenerator
                (K := K) (Omega := Omega) E n hmu
                p v hp hv hn r eG S i)) i)
          (Subgroup.mem_zpowers
            (sUnitKummerKernelGenerator
              (K := K) (Omega := Omega) E n hmu
              p v hp hv hn r eG S i)))
        m
    exact hpower.symm ▸ hmem
  have hesigma :
      e sigma ∈ P.map e.toMonoidHom := by
    apply Subgroup.pi_mem_of_mulSingle_mem (e sigma)
    intro i
    refine
      ⟨e.symm (Pi.mulSingle i (e sigma i)),
        hsingle i (e sigma i), ?_⟩
    exact e.apply_symm_apply _
  obtain ⟨tau, htau, htauSigma⟩ := hesigma
  have htauEq : tau = sigma :=
    e.injective htauSigma
  exact show sigma ∈ (P : Set _) from htauEq ▸ htau

set_option synthInstance.maxHeartbeats 250000 in

theorem orderOf_sUnitKummerKernelGenerator
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    orderOf
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) =
      (n : ℕ) := by
  let e :=
    chosenEnlargedSUnitKummerRestrictionKernelEquivPiZMod
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  let I := Fin
    (totalPlaceCard (K := K)
      (enlargeByFiniteKummerRadicalSupport (K := K) (L := E) n hmu S) - r)
  let j : I := i
  let c : I → Multiplicative (ZMod (n : ℕ)) :=
    Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (n : ℕ)))
  change orderOf (e.symm c) = (n : ℕ)
  have hone : orderOf (Multiplicative.ofAdd (1 : ZMod (n : ℕ))) = (n : ℕ) :=
    (orderOf_ofAdd_eq_addOrderOf (1 : ZMod (n : ℕ))).trans
      (ZMod.addOrderOf_one (n : ℕ))
  have hc : orderOf c = (n : ℕ) :=
    (orderOf_piMulSingle
      (M := fun _ : I => Multiplicative (ZMod (n : ℕ)))
      j (Multiplicative.ofAdd (1 : ZMod (n : ℕ)))).trans hone
  exact (e.symm.orderOf_eq c).trans hc

noncomputable def sUnitKummerCoordinateFixedField
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :=
  enlargedSUnitKummerCyclicFixedField
    (K := K) (Omega := Omega) E n hmu
    (galois_pow_eq_one_of_equiv_pi_zmod
      (K := K) E n r eG) S
    (sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i)

theorem sUnitKummerCoordinateFixedField_finrank
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    Module.finrank
        (sUnitKummerCoordinateFixedField
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
        (fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)) =
      (n : ℕ) := by
  unfold sUnitKummerCoordinateFixedField
  rw [enlargedSUnitKummerCyclicFixedField_finrank
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i),
    Subgroup.orderOf_coe,
    orderOf_sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i]

end GeneralKummer

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ValuedFieldTheory.LocalField.Padic.ClosedAddSubgroup
section
open scoped Topology

namespace PadicInt

theorem addSubgroup_isOpen_of_isClosed_of_ne_bot
    (p : ℕ) [hp : Fact p.Prime]
    (H : AddSubgroup ℤ_[p])
    (hclosed : IsClosed (H : Set ℤ_[p]))
    (hne : H ≠ ⊥) :
    IsOpen (H : Set ℤ_[p]) := by
  obtain ⟨⟨x, hxH⟩, hx⟩ :=
    AddSubgroup.ne_bot_iff_exists_ne_zero.mp hne
  have hx0 : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hmul (a : ℤ_[p]) : x * a ∈ H := by
    refine PadicInt.denseRange_intCast.induction_on a ?_ ?_
    · change IsClosed ((fun y : ℤ_[p] ↦ x * y) ⁻¹' (H : Set ℤ_[p]))
      exact hclosed.preimage (continuous_const.mul continuous_id)
    · intro z
      simpa only [zsmul_eq_mul, mul_comm] using H.zsmul_mem hxH z
  have hspan_le :
      (Ideal.span ({x} : Set ℤ_[p])).toAddSubgroup ≤ H := by
    intro y hy
    change y ∈ Ideal.span ({x} : Set ℤ_[p]) at hy
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    exact hmul a
  have hspan_ne :
      (Ideal.span ({x} : Set ℤ_[p]) : Ideal ℤ_[p]) ≠ ⊥ := by
    intro hzero
    have hxmem :
        x ∈ (Ideal.span ({x} : Set ℤ_[p]) : Ideal ℤ_[p]) :=
      Ideal.subset_span (by simp)
    rw [hzero] at hxmem
    exact hx0 (by simpa using hxmem)
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p hspan_ne
  have hpow_open :
      IsOpen
        ((Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p]) :
            Ideal ℤ_[p]) :
          Set ℤ_[p]) := by
    have hset :
        ((Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p]) :
            Ideal ℤ_[p]) :
          Set ℤ_[p]) =
          Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
      ext y
      change y ∈
          (Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p]) :
            Ideal ℤ_[p]) ↔
        dist y 0 ≤ (p : ℝ) ^ (-n : ℤ)
      rw [dist_zero_right,
        PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [hset]
    exact IsUltrametricDist.isOpen_closedBall
      (0 : ℤ_[p]) (by
        apply zpow_ne_zero
        exact_mod_cast hp.out.ne_zero)
  have hspan_open :
      IsOpen
        ((Ideal.span ({x} : Set ℤ_[p]) : Ideal ℤ_[p]) :
          Set ℤ_[p]) := by
    rw [hn]
    exact hpow_open
  exact AddSubgroup.isOpen_mono hspan_le hspan_open

theorem exists_positive_natCast_sub_mem_of_isOpen_addSubgroup
    (p : ℕ) [Fact p.Prime]
    (H : AddSubgroup ℤ_[p])
    (hopen : IsOpen (H : Set ℤ_[p]))
    (z : ℤ_[p]) :
    ∃ n : ℕ, 0 < n ∧ z - (n : ℤ_[p]) ∈ H := by
  have htranslate :
      Function.Surjective (fun y : ℤ_[p] ↦ y + 1) := by
    intro y
    exact ⟨y - 1, sub_add_cancel y 1⟩
  have hdense :
      DenseRange (fun n : ℕ ↦ (n : ℤ_[p]) + 1) := by
    exact
      htranslate.denseRange.comp
        PadicInt.denseRange_natCast
        (continuous_id.add continuous_const)
  let U : Set ℤ_[p] := {y | z - y ∈ H}
  have hUopen : IsOpen U := by
    exact hopen.preimage (continuous_const.sub continuous_id)
  have hUne : U.Nonempty := by
    refine ⟨z, ?_⟩
    change z - z ∈ H
    simpa only [sub_self] using H.zero_mem
  obtain ⟨n, hn⟩ := hdense.exists_mem_open hUopen hUne
  refine ⟨n + 1, Nat.zero_lt_succ n, ?_⟩
  simpa only [U, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] using hn

theorem multiplicative_positiveNatDegree_ne_one
    (p : ℕ) [Fact p.Prime]
    (n : ℕ) (hn : 0 < n) :
    (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n ≠ 1 := by
  intro h
  have h' := congrArg Multiplicative.toAdd h
  change n • (1 : ℤ_[p]) = 0 at h'
  have hn0 : (n : ℤ_[p]) = 0 := by
    simpa only [nsmul_one] using h'
  have : n = 0 := by
    exact_mod_cast hn0
  exact (Nat.ne_of_gt hn) this

end PadicInt
end

