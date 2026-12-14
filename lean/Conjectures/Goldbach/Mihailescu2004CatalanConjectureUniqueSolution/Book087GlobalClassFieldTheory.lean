import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book082GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book085LocalClassFieldTheory

-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.NormRestriction
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped IsMulCommutative ValuativeRel

theorem AmbientEmbeddedFixedFieldPresentation.quotientRestriction
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K K'] [Algebra K L] [Algebra K L']
    [Algebra K' L'] [Algebra L L']
    [IsScalarTower K K' L'] [IsScalarTower K L L']
    [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation K')]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    {jLower : L →ₐ[K] SeparableClosure K}
    {jUpper : L' →ₐ[K] SeparableClosure K}
    (lower : AmbientEmbeddedFixedFieldPresentation K K L jLower)
    (upper : AmbientEmbeddedFixedFieldPresentation K K' L' jUpper)
    (hH'H : upper.base.field.toSubgroup ≤ lower.base.field.toSubgroup)
    (hJ'J : upper.extension.field.toSubgroup ≤
      lower.extension.field.toSubgroup)
    [hJnormal :
      (extensionSubgroup lower.base.field lower.extension.field
        lower.extension.below).Normal]
    [_hJfinite : Finite
      (lower.base.field.toSubgroup ⧸
        extensionSubgroup lower.base.field lower.extension.field
          lower.extension.below)]
    [hJ'normal :
      (extensionSubgroup upper.base.field upper.extension.field
        upper.extension.below).Normal]
    [_hJ'finite : Finite
      (upper.base.field.toSubgroup ⧸
        extensionSubgroup upper.base.field upper.extension.field
          upper.extension.below)]
    [_hHabsolute : Finite
      ((baseField Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          lower.base.field (le_baseField lower.base.field))]
    [_hH'absolute : Finite
      ((baseField Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          upper.base.field (le_baseField upper.base.field))]
    [_hH'finite : Finite
      (lower.base.field.toSubgroup ⧸
        extensionSubgroup lower.base.field upper.base.field hH'H)]
    (restrictActual : Gal(L' / K') →* Gal(L / K))
    (hbase : ∀ x : L,
      jUpper (algebraMap L L' x) = jLower x)
    (hcompat : ∀ (τ : Gal(L' / K')) (x : L),
      jLower (restrictActual τ x) =
        jUpper (τ (algebraMap L L' x)))
    (z : Group.Abelianization
      (upper.base.field.toSubgroup ⧸
        extensionSubgroup upper.base.field upper.extension.field
          upper.extension.below)) :
    restrictActual
        ((Group.Abelianization.equivOfComm (H := Gal(L' / K'))).symm
          ((upper.extension.extensionQuotientMulEquiv.symm.trans
            upper.quotientEquiv).abelianizationCongr z)) =
      (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
        ((lower.extension.extensionQuotientMulEquiv.symm.trans
          lower.quotientEquiv).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            lower.base.field upper.base.field
            lower.extension.field upper.extension.field
            lower.extension.below upper.extension.below
            hH'H hJ'J z)) := by
  let qLower :=
    lower.extension.extensionQuotientMulEquiv.symm.trans
      lower.quotientEquiv
  let qUpper :=
    upper.extension.extensionQuotientMulEquiv.symm.trans
      upper.quotientEquiv
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  change
    restrictActual
        ((Group.Abelianization.equivOfComm (H := Gal(L' / K'))).symm
          (qUpper.abelianizationCongr
            (Group.Abelianization.of (QuotientGroup.mk sigma)))) =
      (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
        (qLower.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            lower.base.field upper.base.field
            lower.extension.field upper.extension.field
            lower.extension.below upper.extension.below
            hH'H hJ'J (Group.Abelianization.of (QuotientGroup.mk sigma))))
  rw [normResidueNaturalityAbelianizedRestriction_of_mk,
    abelianizationCongr_of, abelianizationCongr_of]
  change
    restrictActual (qUpper (QuotientGroup.mk sigma)) =
      qLower (QuotientGroup.mk (Subgroup.inclusion hH'H sigma))
  have hqUpper_mk :
      qUpper (QuotientGroup.mk sigma) =
        upper.quotientEquiv
          (upper.extension.extensionQuotientMk sigma) := by
    dsimp [qUpper]
    have hmk :
        upper.extension.extensionQuotientMulEquiv.symm
            (QuotientGroup.mk sigma) =
          upper.extension.extensionQuotientMk sigma := by
      exact
        upper.extension.extensionQuotientMulEquiv.symm_apply_eq.mpr
          (upper.extension.extensionQuotientMk_apply sigma).symm
    rw [hmk]
  have hqLower_mk :
      qLower (QuotientGroup.mk (Subgroup.inclusion hH'H sigma)) =
        lower.quotientEquiv
          (lower.extension.extensionQuotientMk
            (Subgroup.inclusion hH'H sigma)) := by
    dsimp [qLower]
    have hmk :
        lower.extension.extensionQuotientMulEquiv.symm
            (QuotientGroup.mk (Subgroup.inclusion hH'H sigma)) =
          lower.extension.extensionQuotientMk
            (Subgroup.inclusion hH'H sigma) := by
      exact
        lower.extension.extensionQuotientMulEquiv.symm_apply_eq.mpr
          (lower.extension.extensionQuotientMk_apply
            (Subgroup.inclusion hH'H sigma)).symm
    rw [hmk]
  apply AlgEquiv.ext
  intro x
  apply jLower.injective
  calc
    jLower
        (restrictActual
          (qUpper (QuotientGroup.mk sigma)) x) =
        jUpper
          ((qUpper (QuotientGroup.mk sigma))
            (algebraMap L L' x)) :=
      hcompat (qUpper (QuotientGroup.mk sigma)) x
    _ = jUpper
          (upper.quotientEquiv
            (upper.extension.extensionQuotientMk sigma)
            (algebraMap L L' x)) := by
      rw [hqUpper_mk]
    _ = sigma.1.1
        (jUpper (algebraMap L L' x)) :=
      upper.quotientEquiv_mk_apply sigma (algebraMap L L' x)
    _ = (Subgroup.inclusion hH'H sigma).1.1
        (jLower x) := by
      rw [hbase x]
      change sigma.1.1 (jLower x) = sigma.1.1 (jLower x)
      rfl
    _ = jLower
        (lower.quotientEquiv
          (lower.extension.extensionQuotientMk
            (Subgroup.inclusion hH'H sigma)) x) :=
      (lower.quotientEquiv_mk_apply
        (Subgroup.inclusion hH'H sigma) x).symm
    _ = jLower
        (qLower (QuotientGroup.mk
          (Subgroup.inclusion hH'H sigma)) x) := by
      rw [hqLower_mk]

theorem AmbientEmbeddedFixedFieldPresentation.fixedFieldNormResidueTransport
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K K'] [Algebra K L] [Algebra K L']
    [Algebra K' L'] [Algebra L L']
    [IsScalarTower K K' L'] [IsScalarTower K L L']
    [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation K')]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    {jLower : L →ₐ[K] SeparableClosure K}
    {jUpper : L' →ₐ[K] SeparableClosure K}
    (lower : AmbientEmbeddedFixedFieldPresentation K K L jLower)
    (upper : AmbientEmbeddedFixedFieldPresentation K K' L' jUpper)
    (hH'H : upper.base.field.toSubgroup ≤ lower.base.field.toSubgroup)
    (hJ'J : upper.extension.field.toSubgroup ≤
      lower.extension.field.toSubgroup)
    [hJnormal :
      (extensionSubgroup lower.base.field lower.extension.field
        lower.extension.below).Normal]
    [_hJfinite : Finite
      (lower.base.field.toSubgroup ⧸
        extensionSubgroup lower.base.field lower.extension.field
          lower.extension.below)]
    [hJ'normal :
      (extensionSubgroup upper.base.field upper.extension.field
        upper.extension.below).Normal]
    [_hJ'finite : Finite
      (upper.base.field.toSubgroup ⧸
        extensionSubgroup upper.base.field upper.extension.field
          upper.extension.below)]
    [_hHabsolute : Finite
      ((baseField Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          lower.base.field (le_baseField lower.base.field))]
    [_hH'absolute : Finite
      ((baseField Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          upper.base.field (le_baseField upper.base.field))]
    [_hH'finite : Finite
      (lower.base.field.toSubgroup ⧸
        extensionSubgroup lower.base.field upper.base.field hH'H)]
    (hbase : ∀ x : L,
      jUpper (algebraMap L L' x) = jLower x)
    (a : K'ˣ) :
    normResidueNaturalityAbelianizedRestriction
        lower.base.field upper.base.field
        lower.extension.field upper.extension.field
        lower.extension.below upper.extension.below
        hH'H hJ'J
        ((upper.extension.extensionQuotientMulEquiv.symm.trans
          upper.fixedFieldQuotientEquiv).abelianizationCongr.symm
          (Additive.toMul
            (abstractFixedFieldNormResidueSymbol
              K (SeparableClosure K)
              (localResidueDatum K)
              (localHenselianValuation K)
              (separableClosureUnits_isClassFormation K)
              upper.base.field upper.extension.field
              upper.extension.below
              (Additive.ofMul
                (Units.mapEquiv upper.baseEquiv.toMulEquiv a))))) =
      (lower.extension.extensionQuotientMulEquiv.symm.trans
        lower.fixedFieldQuotientEquiv).abelianizationCongr.symm
        (Additive.toMul
          (abstractFixedFieldNormResidueSymbol
            K (SeparableClosure K)
            (localResidueDatum K)
            (localHenselianValuation K)
            (separableClosureUnits_isClassFormation K)
            lower.base.field lower.extension.field
            lower.extension.below
            (Additive.ofMul
              (Units.mapEquiv lower.baseEquiv.toMulEquiv
                (normUnits K K' a))))) := by
  let H := lower.base.field
  let H' := upper.base.field
  let J := lower.extension.field
  let J' := upper.extension.field
  let hJH : J.toSubgroup ≤ H.toSubgroup := lower.extension.below
  let hJ'H' : J'.toSubgroup ≤ H'.toSubgroup := upper.extension.below
  let qActualLower :=
    lower.extension.extensionQuotientMulEquiv.symm.trans
      lower.fixedFieldQuotientEquiv
  let qActualUpper :=
    upper.extension.extensionQuotientMulEquiv.symm.trans
      upper.fixedFieldQuotientEquiv
  let FLower :=
    abstractFixedField K (SeparableClosure K) H
  let phiLower : K ≃ₐ[K] FLower :=
    lower.baseEquiv
  let FUpper :=
    abstractFixedField K (SeparableClosure K) H'
  let : Algebra FLower FUpper :=
    RingHom.toAlgebra
      (IntermediateField.inclusion
        (abstractFixedField_le K (SeparableClosure K) hH'H))
  let phiUpper : K' ≃ₐ[K] FUpper :=
    upper.baseEquiv
  have hphiComm :
      RingHom.comp (algebraMap FLower FUpper)
          phiLower.toRingEquiv.toRingHom =
        RingHom.comp phiUpper.toRingEquiv.toRingHom
          (algebraMap K K') := by
    apply RingHom.ext
    intro x
    apply FUpper.val.injective
    change
      ((phiLower x : FLower) : SeparableClosure K) =
        ((phiUpper (algebraMap K K' x) : FUpper) : SeparableClosure K)
    rw [lower.baseEquiv_apply, upper.baseEquiv_apply,
      lower.baseEmbedding_eq, upper.baseEmbedding_eq]
    change
      jLower (algebraMap K L x) =
        jUpper (algebraMap K' L' (algebraMap K K' x))
    calc
      jLower (algebraMap K L x) =
          jUpper (algebraMap L L' (algebraMap K L x)) :=
        (hbase (algebraMap K L x)).symm
      _ = jUpper (algebraMap K' L' (algebraMap K K' x)) := by
        rw [← IsScalarTower.algebraMap_apply K L L',
          ← IsScalarTower.algebraMap_apply K K' L']
  let aUpper : FUpperˣ :=
    Units.mapEquiv phiUpper.toMulEquiv a
  let aLower : FLowerˣ :=
    Units.mapEquiv phiLower.toMulEquiv (normUnits K K' a)
  have hbaseNorm :
      abstractFixedFieldNormUnits
          K (SeparableClosure K) H H' hH'H
          (Additive.ofMul aUpper) =
        Additive.ofMul aLower := by
    exact
      congrArg Additive.toMul
        (normUnits_mapEquiv
          K K' FLower FUpper
          phiLower.toRingEquiv phiUpper.toRingEquiv
          hphiComm a)
  let symbolUpper :=
    abstractFixedFieldNormResidueSymbol
      K (SeparableClosure K)
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      H' J' hJ'H'
  let symbolLower :=
    abstractFixedFieldNormResidueSymbol
      K (SeparableClosure K)
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      H J hJH
  have hnaturality :=
    DFunLike.congr_fun
      (abstractFixedFieldNormResidueSymbol_norm_restriction
        K (SeparableClosure K)
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K)
        H H' J J' hJH hJ'H' hH'H hJ'J)
      (Additive.ofMul aUpper)
  have hrawActual :
      normResidueNaturalityAbelianizedRestriction
          H H' J J' hJH hJ'H' hH'H hJ'J
          (qActualUpper.abelianizationCongr.symm
            (Additive.toMul
              (symbolUpper (Additive.ofMul aUpper)))) =
        qActualLower.abelianizationCongr.symm
          (Additive.toMul
            (symbolLower (Additive.ofMul aLower))) := by
    change
      (abstractFixedFieldAbelianizedRestriction
          K (SeparableClosure K) H H' J J'
          hJH hJ'H' hH'H hJ'J)
          (symbolUpper (Additive.ofMul aUpper)) =
        symbolLower
          (abstractFixedFieldNormUnits
            K (SeparableClosure K) H H' hH'H
            (Additive.ofMul aUpper)) at hnaturality
    rw [hbaseNorm] at hnaturality
    have hmul := congrArg Additive.toMul hnaturality
    change
      qActualLower.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            H H' J J' hJH hJ'H' hH'H hJ'J
            (qActualUpper.abelianizationCongr.symm
              (Additive.toMul
                (symbolUpper (Additive.ofMul aUpper))))) =
        Additive.toMul
          (symbolLower (Additive.ofMul aLower)) at hmul
    exact qActualLower.abelianizationCongr.eq_symm_apply.mpr hmul
  simpa only [H, H', J, J', hJH, hJ'H', qActualLower, qActualUpper,
    aUpper, aLower, symbolUpper, symbolLower] using
    hrawActual

theorem ambientEmbeddedNormResidueElement_norm_restriction
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K K'] [Algebra K L] [Algebra K L']
    [Algebra K' L'] [Algebra L L']
    [IsScalarTower K K' L'] [IsScalarTower K L L']
    [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation K')]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (j : L' →ₐ[K] SeparableClosure K)
    (eLower :
      @AlgEquiv K (SeparableClosure K) (SeparableClosure K)
        _ _ _
        (separableClosure K (AlgebraicClosure K)).algebra
        (((j.comp (IsScalarTower.toAlgHom K L L')).comp
          (IsScalarTower.toAlgHom K K L)).toRingHom.toAlgebra))
    (eUpper :
      letI : Algebra K' (SeparableClosure K) :=
        (j.comp (IsScalarTower.toAlgHom K K' L')).toRingHom.toAlgebra
      SeparableClosure K' ≃ₐ[K'] SeparableClosure K)
    (a : K'ˣ) :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (ambientEmbeddedNormResidueElement K K' L' j eUpper a) =
      ambientEmbeddedNormResidueElement K K L
        (j.comp (IsScalarTower.toAlgHom K L L')) eLower
        (normUnits K K' a) := by
  let : FiniteDimensional K L' :=
    FiniteDimensional.trans K K' L'
  let : Algebra.IsSeparable K L' :=
    Algebra.IsSeparable.trans K K' L'
  let iUpper : K' →ₐ[K] SeparableClosure K :=
    j.comp (IsScalarTower.toAlgHom K K' L')
  let jLower : L →ₐ[K] SeparableClosure K :=
    j.comp (IsScalarTower.toAlgHom K L L')
  let iLower : K →ₐ[K] SeparableClosure K :=
    jLower.comp (IsScalarTower.toAlgHom K K L)
  let lower :=
    ambientEmbeddedFixedFieldPresentation K K L jLower eLower
  let upper :=
    ambientEmbeddedFixedFieldPresentation K K' L' j eUpper
  let H := lower.base.field
  let H' := upper.base.field
  let J := lower.extension.field
  let J' := upper.extension.field
  have hRangeHH :
      AlgHom.fieldRange iLower ≤
        AlgHom.fieldRange iUpper := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    refine ⟨algebraMap K K' y, ?_⟩
    change
      j (algebraMap K' L' (algebraMap K K' y)) =
        j (algebraMap L L' (algebraMap K L y))
    rw [← IsScalarTower.algebraMap_apply K K' L',
      ← IsScalarTower.algebraMap_apply K L L']
  let hH'H : H'.toSubgroup ≤ H.toSubgroup := by
    change upper.base.field.toSubgroup ≤ lower.base.field.toSubgroup
    rw [lower.base_field_eq, upper.base_field_eq,
      lower.baseEmbedding_eq, upper.baseEmbedding_eq]
    change
      (AlgHom.fieldRange iUpper).fixingSubgroup ≤
        (AlgHom.fieldRange iLower).fixingSubgroup
    exact
      (AlgHom.fieldRange iLower).fixingSubgroup_le
        hRangeHH
  have hRangeJJ :
      AlgHom.fieldRange jLower ≤
        AlgHom.fieldRange j := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap L L' y, rfl⟩
  let hJ'J : J'.toSubgroup ≤ J.toSubgroup := by
    change upper.extension.field.toSubgroup ≤ lower.extension.field.toSubgroup
    rw [lower.extension_field_eq, upper.extension_field_eq]
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange jLower).fixingSubgroup
    exact
      (AlgHom.fieldRange jLower).fixingSubgroup_le
        hRangeJJ
  let hJH : J.toSubgroup ≤ H.toSubgroup := lower.extension.below
  let hJ'H' : J'.toSubgroup ≤ H'.toSubgroup := upper.extension.below
  let hJnormal :
      (extensionSubgroup H J hJH).Normal :=
    lower.extension.normal
  let hJfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H J hJH) :=
    lower.extension.finite
  let hJ'normal :
      (extensionSubgroup H' J' hJ'H').Normal :=
    upper.extension.normal
  let hJ'finite : Finite
      (H'.toSubgroup ⧸ extensionSubgroup H' J' hJ'H') :=
    upper.extension.finite
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H (le_baseField H)) :=
    lower.base.finite
  let hH'absolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H' (le_baseField H')) :=
    upper.base.finite
  let hH'finite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H H' hH'H) := by
    let inclusion :=
      Subgroup.quotientSubgroupOfEmbeddingOfLE
        H'.toSubgroup (le_baseField H)
    exact Finite.of_injective inclusion inclusion.injective
  let FLower :=
    abstractFixedField K (SeparableClosure K) H
  let phiLower : K ≃ₐ[K] FLower :=
    lower.baseEquiv
  let FUpper :=
    abstractFixedField K (SeparableClosure K) H'
  let phiUpper : K' ≃ₐ[K] FUpper :=
    upper.baseEquiv
  let restrictActual :
      Gal(L' / K') →* Gal(L / K) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K)
  have hcompat : ∀ (τ : Gal(L' / K')) (x : L),
      jLower (restrictActual τ x) =
        j (τ (algebraMap L L' x)) := by
    intro τ x
    exact congrArg j
      (AlgEquiv.restrictNormal_commutes
        ((AlgEquiv.restrictScalarsHom K) τ) L x)
  have hbase : ∀ x : L,
      j (algebraMap L L' x) = jLower x := by
    intro x
    rfl
  let aUpper : FUpperˣ :=
    Units.mapEquiv phiUpper.toMulEquiv a
  let aNorm : Kˣ :=
    normUnits K K' a
  let aLower : FLowerˣ :=
    Units.mapEquiv phiLower.toMulEquiv aNorm
  let symbolUpper :=
    abstractFixedFieldNormResidueSymbol
      K (SeparableClosure K)
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      H' J' hJ'H'
  let symbolLower :=
    abstractFixedFieldNormResidueSymbol
      K (SeparableClosure K)
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      H J hJH
  let upperSymbolValue :=
    Additive.toMul
      (symbolUpper (Additive.ofMul aUpper))
  let lowerSymbolValue :=
    Additive.toMul
      (symbolLower (Additive.ofMul aLower))
  let upperQuotientValue :=
    upper.fixedFieldQuotientEquiv.abelianizationCongr.symm
      upperSymbolValue
  let lowerQuotientValue :=
    lower.fixedFieldQuotientEquiv.abelianizationCongr.symm
      lowerSymbolValue
  have hraw :
      normResidueNaturalityAbelianizedRestriction
          H H' J J' hJH hJ'H' hH'H hJ'J
          ((upper.extension.extensionQuotientMulEquiv.symm.trans
            upper.fixedFieldQuotientEquiv).abelianizationCongr.symm
            upperSymbolValue) =
        (lower.extension.extensionQuotientMulEquiv.symm.trans
          lower.fixedFieldQuotientEquiv).abelianizationCongr.symm
          lowerSymbolValue := by
    simpa only [H, H', J, J', hJH, hJ'H',
      aUpper, aLower, aNorm, symbolUpper, symbolLower,
      upperSymbolValue, lowerSymbolValue] using
      AmbientEmbeddedFixedFieldPresentation.fixedFieldNormResidueTransport
        K K' L L' lower upper hH'H hJ'J
        hbase a
  have htarget
      (z : Group.Abelianization upper.extension.extensionQuotient) :
      restrictActual
          ((Group.Abelianization.equivOfComm (H := Gal(L' / K'))).symm
            (upper.quotientEquiv.abelianizationCongr z)) =
        (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (lower.quotientEquiv.abelianizationCongr
            (lower.extension.extensionQuotientMulEquiv.abelianizationCongr.symm
              (normResidueNaturalityAbelianizedRestriction
                H H' J J' hJH hJ'H' hH'H hJ'J
                (upper.extension.extensionQuotientMulEquiv.abelianizationCongr
                  z)))) := by
    simpa only [← abelianizationCongr_trans,
      ← abelianizationCongr_symm,
      MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply] using
      AmbientEmbeddedFixedFieldPresentation.quotientRestriction
        K K' L L' lower upper hH'H hJ'J restrictActual hbase hcompat
        (upper.extension.extensionQuotientMulEquiv.abelianizationCongr z)
  have hambient :
      lower.extension.extensionQuotientMulEquiv.abelianizationCongr.symm
          (normResidueNaturalityAbelianizedRestriction
            H H' J J' hJH hJ'H' hH'H hJ'J
            (upper.extension.extensionQuotientMulEquiv.abelianizationCongr
              upperQuotientValue)) =
        lowerQuotientValue := by
    refine
      lower.extension.extensionQuotientMulEquiv.abelianizationCongr.symm_apply_eq.mpr ?_
    calc
      normResidueNaturalityAbelianizedRestriction
          H H' J J' hJH hJ'H' hH'H hJ'J
          (upper.extension.extensionQuotientMulEquiv.abelianizationCongr
            upperQuotientValue) =
          normResidueNaturalityAbelianizedRestriction
            H H' J J' hJH hJ'H' hH'H hJ'J
            ((upper.extension.extensionQuotientMulEquiv.symm.trans
              upper.fixedFieldQuotientEquiv).abelianizationCongr.symm
              upperSymbolValue) := by
        simp only [← abelianizationCongr_trans,
          ← abelianizationCongr_symm, MulEquiv.symm_trans_apply,
          MulEquiv.symm_symm, upperQuotientValue]
      _ = (lower.extension.extensionQuotientMulEquiv.symm.trans
            lower.fixedFieldQuotientEquiv).abelianizationCongr.symm
            lowerSymbolValue := hraw
      _ = lower.extension.extensionQuotientMulEquiv.abelianizationCongr
            lowerQuotientValue := by
        simp only [← abelianizationCongr_trans,
          ← abelianizationCongr_symm, MulEquiv.symm_trans_apply,
          MulEquiv.symm_symm, lowerQuotientValue]
  have hupperEval :
      upper.normResidueAbelianElement a =
        upper.quotientEquiv.abelianizationCongr
          upperQuotientValue := by
    exact upper.normResidueAbelianElement_apply a
  have hlowerEval :
      lower.normResidueAbelianElement aNorm =
        lower.quotientEquiv.abelianizationCongr
          lowerQuotientValue := by
    exact lower.normResidueAbelianElement_apply aNorm
  let ambientUpper : Gal(L' / K') :=
    ambientEmbeddedNormResidueElement K K' L' j eUpper a
  let ambientLower : Gal(L / K) :=
    ambientEmbeddedNormResidueElement K K L jLower eLower aNorm
  have htransport :
      restrictActual ambientUpper = ambientLower := by
    dsimp only [ambientUpper, ambientLower,
      ambientEmbeddedNormResidueElement,
      ambientEmbeddedNormResidueAbelianElement]
    change
      restrictActual
          ((Group.Abelianization.equivOfComm (H := Gal(L' / K'))).symm
            (upper.normResidueAbelianElement a)) =
        (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (lower.normResidueAbelianElement aNorm)
    rw [hupperEval, hlowerEval]
    calc
      restrictActual
          ((Group.Abelianization.equivOfComm (H := Gal(L' / K'))).symm
            (upper.quotientEquiv.abelianizationCongr
              upperQuotientValue)) =
        (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
            (lower.quotientEquiv.abelianizationCongr
              (lower.extension.extensionQuotientMulEquiv.abelianizationCongr.symm
                (normResidueNaturalityAbelianizedRestriction
                  H H' J J' hJH hJ'H' hH'H hJ'J
                  (upper.extension.extensionQuotientMulEquiv.abelianizationCongr
                    upperQuotientValue)))) :=
        htarget upperQuotientValue
      _ = (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
            (lower.quotientEquiv.abelianizationCongr
              lowerQuotientValue) :=
        congrArg
          (fun z =>
            (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
              (lower.quotientEquiv.abelianizationCongr z))
          hambient
  change
    restrictActual ambientUpper = ambientLower
  exact htransport

theorem abelianLocalArtinMonoidHom_norm_restriction
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K K'] [Algebra K L] [Algebra K L']
    [Algebra K' L'] [Algebra L L']
    [IsScalarTower K K' L'] [IsScalarTower K L L']
    [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation K')]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L'] :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (abelianLocalArtinMonoidHom K' L') =
      (abelianLocalArtinMonoidHom K L).comp
        (normUnits K K') := by
  apply MonoidHom.ext
  intro a
  let : FiniteDimensional K L' :=
    FiniteDimensional.trans K K' L'
  let : Algebra.IsSeparable K L' :=
    Algebra.IsSeparable.trans K K' L'
  let j : L' →ₐ[K] SeparableClosure K :=
    IsSepClosed.lift
  let jLower : L →ₐ[K] SeparableClosure K :=
    j.comp (IsScalarTower.toAlgHom K L L')
  let iLower : K →ₐ[K] SeparableClosure K :=
    jLower.comp (IsScalarTower.toAlgHom K K L)
  let eLower :
      @AlgEquiv K (SeparableClosure K) (SeparableClosure K)
        _ _ _
        (separableClosure K (AlgebraicClosure K)).algebra
        iLower.toRingHom.toAlgebra := by
    refine @AlgEquiv.ofRingEquiv
      K (SeparableClosure K) (SeparableClosure K)
      _ _ _
      (separableClosure K (AlgebraicClosure K)).algebra
      iLower.toRingHom.toAlgebra
      (RingEquiv.refl (SeparableClosure K)) ?_
    intro x
    change algebraMap K (SeparableClosure K) x = iLower x
    exact (iLower.commutes x).symm
  let iUpper : K' →ₐ[K] SeparableClosure K :=
    j.comp (IsScalarTower.toAlgHom K K' L')
  let eUpper :
      letI : Algebra K' (SeparableClosure K) :=
        iUpper.toRingHom.toAlgebra
      SeparableClosure K' ≃ₐ[K'] SeparableClosure K := by
    letI : Algebra K' (SeparableClosure K) :=
      iUpper.toRingHom.toAlgebra
    letI : Algebra.IsSeparable K' (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable
        K K' (SeparableClosure K)
    letI : IsSepClosure K' (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    exact
      IsSepClosure.equiv K'
        (SeparableClosure K') (SeparableClosure K)
  let restrictActual :
      Gal(L' / K') →* Gal(L / K) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K)
  let aNorm : Kˣ :=
    normUnits K K' a
  let ambientUpper : Gal(L' / K') :=
    ambientEmbeddedNormResidueElement K K' L' j eUpper a
  let ambientLower : Gal(L / K) :=
    ambientEmbeddedNormResidueElement K K L jLower eLower aNorm
  have hUpper :
      abelianLocalArtinMonoidHom K' L' a = ambientUpper :=
    abelianLocalArtin_eq_ambientEmbeddedNormResidueSymbol_of_equiv
      K K' L' j eUpper a
  have hLower :
      abelianLocalArtinMonoidHom K L aNorm = ambientLower :=
    abelianLocalArtin_eq_ambientEmbeddedNormResidueSymbol_of_equiv
      K K L jLower eLower aNorm
  have htransport :
      restrictActual ambientUpper = ambientLower := by
    simpa only [restrictActual, ambientUpper, ambientLower, aNorm, jLower] using
      ambientEmbeddedNormResidueElement_norm_restriction
        K K' L L' j eLower eUpper a
  change
    restrictActual (abelianLocalArtinMonoidHom K' L' a) =
      abelianLocalArtinMonoidHom K L aNorm
  calc
    restrictActual (abelianLocalArtinMonoidHom K' L' a) =
        restrictActual ambientUpper := by
      exact congrArg restrictActual hUpper
    _ = ambientLower := htransport
    _ = abelianLocalArtinMonoidHom K L aNorm := hLower.symm

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.NormRestriction
section
open scoped Classical IsMulCommutative NNReal NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

public theorem finitePlaceArtinNormUnits_map_ringEquiv
    {F M F' M' : Type}
    [Field F] [Field M] [Field F'] [Field M']
    [Algebra F M] [Algebra F' M']
    (eF : F ≃+* F') (eM : M ≃+* M')
    (he :
      RingHom.comp (algebraMap F' M') eF =
        RingHom.comp eM (algebraMap F M))
    (x : Mˣ) :
    Units.mapEquiv eF.toMulEquiv
        (LocalFieldTheory.normUnits F M x) =
      LocalFieldTheory.normUnits F' M'
        (Units.mapEquiv eM.toMulEquiv x) := by
  apply Units.ext
  change
    eF (Algebra.norm F (x : M)) =
      Algebra.norm F' (eM (x : M))
  rw [Algebra.norm_eq_of_equiv_equiv eF eM he]
  exact eF.apply_symm_apply _

public abbrev finitePlaceNormCompletion
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :=
  (NumberField.HeightOneSpectrum.adicAbv F v).Completion

public abbrev finitePlaceNormLocalizedCompletion
    (F M : Type) [Field F] [Field M] [Algebra F M]
    [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) M) :=
  AlgebraicNumberTheory.Valuations.LocalizedCompletion
    (NumberField.HeightOneSpectrum.adicAbv F v) w

public noncomputable def finitePlaceRelativeNormUnits
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    (finitePlaceNormCompletion K' W)ˣ →*
      (finitePlaceNormCompletion K v)ˣ := by
  letI : Algebra
      (finitePlaceNormCompletion K v)
      (finitePlaceNormCompletion K' W) :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  exact LocalFieldTheory.normUnits
    (finitePlaceNormCompletion K v)
    (finitePlaceNormCompletion K' W)

public noncomputable def finitePlaceConcreteNormUnits
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    (W.adicCompletion K')ˣ →* (v.adicCompletion K)ˣ := by
  letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    (finitePlaceAdicCompletionMap
      K K' v ⟨W, hW⟩).toAlgebra
  exact LocalFieldTheory.normUnits
    (v.adicCompletion K) (W.adicCompletion K')

public theorem finitePlaceArtinConcreteNormUnits
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (x : (W.adicCompletion K')ˣ) :
      finitePlaceCompletionUnitsContinuousMulEquiv v
        (finitePlaceRelativeNormUnits
          (K := K) (K' := K') v W hW
          ((finitePlaceCompletionUnitsContinuousMulEquiv W).symm x)) =
      finitePlaceConcreteNormUnits
        (K := K) (K' := K') v W hW x := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let C := vK.Completion
  let D := vK'.Completion
  let eC :
      C ≃+* v.adicCompletion K :=
    (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let eD :
      D ≃+* W.adicCompletion K' :=
    (relativeFinitePlaceCompletionAlgEquiv W).toRingEquiv
  let eCUnits :
      Cˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let eDUnits :
      Dˣ ≃* (W.adicCompletion K')ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv W
  have hCUnits :
      eCUnits = Units.mapEquiv eC.toMulEquiv := by
    change
      Units.mapEquiv
          (finitePlaceCompletionRingEquiv v).toMulEquiv =
        Units.mapEquiv eC.toMulEquiv
    rw [finitePlaceCompletionRingEquiv_eq_relative]
  have hDUnits :
      eDUnits = Units.mapEquiv eD.toMulEquiv := by
    change
      Units.mapEquiv
          (finitePlaceCompletionRingEquiv W).toMulEquiv =
        Units.mapEquiv eD.toMulEquiv
    rw [finitePlaceCompletionRingEquiv_eq_relative]
  let concreteBaseMap :
      v.adicCompletion K →+* W.adicCompletion K' :=
    finitePlaceAdicCompletionMap K K' v ⟨W, hW⟩
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    concreteBaseMap.toAlgebra
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  have hBaseMap (y : C) :
      eD (algebraMap C D y) =
        concreteBaseMap (eC y) := by
    change
      eD (eD.symm (concreteBaseMap (eC y))) =
        concreteBaseMap (eC y)
    rw [eD.apply_symm_apply]
  have hBaseCompatible :
      RingHom.comp
          (algebraMap
            (v.adicCompletion K) (W.adicCompletion K'))
          eC =
        RingHom.comp eD (algebraMap C D) := by
    apply RingHom.ext
    intro y
    exact (hBaseMap y).symm
  change
    eCUnits
        (LocalFieldTheory.normUnits C D
          (eDUnits.symm x)) =
      LocalFieldTheory.normUnits
        (v.adicCompletion K) (W.adicCompletion K') x
  rw [hCUnits, hDUnits]
  calc
    Units.mapEquiv eC.toMulEquiv
        (LocalFieldTheory.normUnits C D
          (Units.mapEquiv eD.symm.toMulEquiv x)) =
      LocalFieldTheory.normUnits
        (v.adicCompletion K) (W.adicCompletion K')
        (Units.mapEquiv eD.toMulEquiv
          (Units.mapEquiv eD.symm.toMulEquiv x)) :=
      finitePlaceArtinNormUnits_map_ringEquiv
        eC eD hBaseCompatible
        (Units.mapEquiv eD.symm.toMulEquiv x)
    _ =
      LocalFieldTheory.normUnits
        (v.adicCompletion K) (W.adicCompletion K') x := by
      congr 1
      change
        (Units.mapEquiv eD.toMulEquiv)
            ((Units.mapEquiv eD.toMulEquiv).symm x) = x
      exact (Units.mapEquiv eD.toMulEquiv).apply_symm_apply x

public theorem finitePlaceArtinHasExtension_of_norm
    {A B C D : Type}
    [NormedField A] [NormedField B]
    [NormedField C] [NormedField D]
    [Algebra C D]
    [Valued C ℝ≥0] [Valued D ℝ≥0]
    [ValuativeRel C] [ValuativeRel D]
    [(Valued.v : Valuation C ℝ≥0).Compatible]
    [(Valued.v : Valuation D ℝ≥0).Compatible]
    (eC : C ≃+* A) (eD : D ≃+* B)
    (baseMap : A →+* B)
    (hAlgebraMap : ∀ x : C,
      algebraMap C D x =
        eD.symm (baseMap (eC x)))
    (hDNorm : ∀ y : B, ‖eD.symm y‖ = ‖y‖)
    (hCNorm : ∀ x : C, ‖eC x‖ = ‖x‖)
    (hBaseNorm : ∀ x : A,
      ‖baseMap x‖ ≤ 1 ↔ ‖x‖ ≤ 1)
    (hDValuation : ∀ x : D,
      (Valued.v : Valuation D ℝ≥0) x = ‖x‖₊)
    (hCValuation : ∀ x : C,
      (Valued.v : Valuation C ℝ≥0) x = ‖x‖₊) :
    (ValuativeRel.valuation C).HasExtension
      (ValuativeRel.valuation D) := by
  let vC : Valuation C ℝ≥0 := Valued.v
  let vD : Valuation D ℝ≥0 := Valued.v
  apply Valuation.HasExtension.ofComapInteger
  ext x
  simp only [Subring.mem_comap, Valuation.mem_integer_iff]
  rw [
    ← (ValuativeRel.valuation D).vle_one_iff,
    vD.vle_one_iff,
    ← (ValuativeRel.valuation C).vle_one_iff,
    vC.vle_one_iff]
  rw [hDValuation, hCValuation]
  have hTargetNorm :
      ‖algebraMap C D x‖ =
        ‖baseMap (eC x)‖ := by
    rw [hAlgebraMap]
    exact hDNorm (baseMap (eC x))
  have hTargetNormNN :
      ‖algebraMap C D x‖₊ =
        ‖baseMap (eC x)‖₊ := by
    apply NNReal.eq
    exact hTargetNorm
  have hSourceNormNN :
      ‖eC x‖₊ = ‖x‖₊ := by
    apply NNReal.eq
    exact hCNorm x
  rw [hTargetNormNN, ← hSourceNormNN]
  exact_mod_cast hBaseNorm (eC x)

public theorem finitePlaceArtinCompletionHasExtension
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
    let C := vK.Completion
    let D := vK'.Completion
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v
    let hvK'na : IsNonarchimedean (vK' : K' → ℝ) :=
      NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W
    letI : IsUltrametricDist C :=
      finitePlaceArtinCompletionIsUltrametricDist vK hvKna
    letI : Valued C ℝ≥0 :=
      finitePlaceArtinCompletionValued vK hvKna
    letI : ValuativeRel C :=
      finitePlaceArtinCompletionValuativeRel vK hvKna
    let vC : Valuation C ℝ≥0 := Valued.v
    letI : vC.Compatible :=
      Valuation.Compatible.ofValuation vC
    letI : IsUltrametricDist D :=
      finitePlaceArtinCompletionIsUltrametricDist vK' hvK'na
    letI : Valued D ℝ≥0 :=
      finitePlaceArtinCompletionValued vK' hvK'na
    letI : ValuativeRel D :=
      finitePlaceArtinCompletionValuativeRel vK' hvK'na
    let vD : Valuation D ℝ≥0 := Valued.v
    letI : vD.Compatible :=
      Valuation.Compatible.ofValuation vD
    letI : Algebra C D :=
      (finitePlaceArtinRelativeCompletionRingHom
        (K := K) (K' := K') v W hW).toAlgebra
    (ValuativeRel.valuation C).HasExtension
      (ValuativeRel.valuation D) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let C := vK.Completion
  let D := vK'.Completion
  let eC :
      C ≃+* v.adicCompletion K :=
    (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let eD :
      D ≃+* W.adicCompletion K' :=
    (relativeFinitePlaceCompletionAlgEquiv W).toRingEquiv
  let concreteBaseMap :
      v.adicCompletion K →+* W.adicCompletion K' :=
    finitePlaceAdicCompletionMap K K' v ⟨W, hW⟩
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    concreteBaseMap.toAlgebra
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let : IsUltrametricDist C :=
    finitePlaceArtinCompletionIsUltrametricDist vK hvKna
  let : Valued C ℝ≥0 :=
    finitePlaceArtinCompletionValued vK hvKna
  let vC : Valuation C ℝ≥0 := Valued.v
  let : ValuativeRel C :=
    finitePlaceArtinCompletionValuativeRel vK hvKna
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let hvK'na : IsNonarchimedean (vK' : K' → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W
  let : IsUltrametricDist D :=
    finitePlaceArtinCompletionIsUltrametricDist vK' hvK'na
  let : Valued D ℝ≥0 :=
    finitePlaceArtinCompletionValued vK' hvK'na
  let vD : Valuation D ℝ≥0 := Valued.v
  let : ValuativeRel D :=
    finitePlaceArtinCompletionValuativeRel vK' hvK'na
  let : vD.Compatible :=
    Valuation.Compatible.ofValuation vD
  exact
    finitePlaceArtinHasExtension_of_norm
      eC eD concreteBaseMap
      (by intro x; rfl)
      (relativeFinitePlaceCompletionAlgEquiv_symm_norm W)
      (fun x =>
        (relativeFinitePlaceCompletionRingHom_isometry
          v).norm_map_of_map_zero
            (map_zero
              (relativeFinitePlaceCompletionRingHom v)) x)
      (finitePlaceAdicCompletionMap_norm_le_one_iff
        K K' v ⟨W, hW⟩)
      (fun _ => rfl)
      (fun _ => rfl)

public theorem finitePlaceLocalArtin_norm_restriction_apply
    {C D E E' : Type}
    [Field C] [ValuativeRel C] [TopologicalSpace C]
    [IsNonarchimedeanLocalField C]
    [Field D] [ValuativeRel D] [TopologicalSpace D]
    [IsNonarchimedeanLocalField D]
    [Field E] [Field E']
    [Algebra C D] [Algebra C E] [Algebra C E']
    [Algebra D E'] [Algebra E E']
    [IsScalarTower C D E'] [IsScalarTower C E E']
    [FiniteDimensional C D] [Algebra.IsSeparable C D]
    [Valuation.HasExtension
      (ValuativeRel.valuation C) (ValuativeRel.valuation D)]
    [FiniteDimensional C E] [IsAbelianGalois C E]
    [FiniteDimensional D E'] [IsAbelianGalois D E']
    (y : Dˣ) :
    AlgEquiv.restrictNormalHom E
        ((AlgEquiv.restrictScalarsHom C)
          (LocalClassFieldTheory.abelianLocalArtinMonoidHom
            D E' y)) =
      LocalClassFieldTheory.abelianLocalArtinMonoidHom C E
        (LocalFieldTheory.normUnits C D y) :=
  DFunLike.congr_fun
    (LocalClassFieldTheory.abelianLocalArtinMonoidHom_norm_restriction
      C D E E') y

public abbrev finitePlaceNormLocalizedAut
    (F M : Type) [Field F] [Field M] [Algebra F M]
    [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) M) :=
  let vF := NumberField.HeightOneSpectrum.adicAbv F v
  letI hwF :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := F) w.1
  letI : SMul F w.1.Completion := hwF.toSMul
  letI : Algebra vF.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vF w.1 w.2
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vF w
  E ≃ₐ[vF.Completion] E

section FinitePlaceNormRestrictionInstances

variable {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')


local instance finitePlaceNormLowerExtensionAlgebra :
    Algebra K w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra
    (K := K) w.1

local instance finitePlaceNormLowerExtensionSMul :
    SMul K w.1.Completion :=
  (finitePlaceNormLowerExtensionAlgebra v w).toSMul

local instance finitePlaceNormLowerCompletionAlgebra :
    Algebra (finitePlaceNormCompletion K v) w.1.Completion :=
  AbsoluteValue.completionAlgebra (NumberField.HeightOneSpectrum.adicAbv K v) w.1 w.2

local instance finitePlaceNormLowerGlobalAlgebra :
    Algebra K (finitePlaceNormLocalizedCompletion K L v w) :=
  LocalClassFieldTheory.localizedCompletionGlobalAlgebra (NumberField.HeightOneSpectrum.adicAbv K v) w

local instance finitePlaceNormUpperExtensionAlgebra :
    Algebra K' w'.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra
    (K := K') w'.1

local instance finitePlaceNormUpperExtensionSMul :
    SMul K' w'.1.Completion :=
  (finitePlaceNormUpperExtensionAlgebra W w').toSMul

local instance finitePlaceNormUpperCompletionAlgebra :
    Algebra (finitePlaceNormCompletion K' W) w'.1.Completion :=
  AbsoluteValue.completionAlgebra (NumberField.HeightOneSpectrum.adicAbv K' W) w'.1 w'.2

local instance finitePlaceNormUpperGlobalAlgebra :
    Algebra K' (finitePlaceNormLocalizedCompletion K' L' W w') :=
  LocalClassFieldTheory.localizedCompletionGlobalAlgebra (NumberField.HeightOneSpectrum.adicAbv K' W) w'

local instance finitePlaceNormLowerNontriviallyNormedField :
    NontriviallyNormedField (finitePlaceNormCompletion K v) :=
  absoluteValueExtension_completionNontriviallyNormedField
    (NumberField.HeightOneSpectrum.adicAbv K v) (RayClass.adicAbv_isNontrivial v)

local instance finitePlaceNormLowerLocallyCompactSpace :
    LocallyCompactSpace (finitePlaceNormCompletion K v) :=
  AbsoluteValue.Completion.locallyCompactSpace
    (finitePlaceCompletionBaseMap_isometry v)

local instance finitePlaceNormUpperNontriviallyNormedField :
    NontriviallyNormedField (finitePlaceNormCompletion K' W) :=
  absoluteValueExtension_completionNontriviallyNormedField
    (NumberField.HeightOneSpectrum.adicAbv K' W) (RayClass.adicAbv_isNontrivial W)

local instance finitePlaceNormUpperLocallyCompactSpace :
    LocallyCompactSpace (finitePlaceNormCompletion K' W) :=
  AbsoluteValue.Completion.locallyCompactSpace
    (finitePlaceCompletionBaseMap_isometry W)

local instance finitePlaceNormLowerLocalizedFiniteDimensional :
    FiniteDimensional (finitePlaceNormCompletion K v) (finitePlaceNormLocalizedCompletion K L v w) :=
  AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
    (NumberField.HeightOneSpectrum.adicAbv K v) (RayClass.adicAbv_isNontrivial v) w

local instance finitePlaceNormLowerLocalizedAbelianGalois :
    IsAbelianGalois (finitePlaceNormCompletion K v) (finitePlaceNormLocalizedCompletion K L v w) :=
  LocalClassFieldTheory.localizedCompletion_isAbelianGalois
    (NumberField.HeightOneSpectrum.adicAbv K v) (RayClass.adicAbv_isNontrivial v) w

local instance finitePlaceNormUpperLocalizedFiniteDimensional :
    FiniteDimensional (finitePlaceNormCompletion K' W) (finitePlaceNormLocalizedCompletion K' L' W w') :=
  AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
    (NumberField.HeightOneSpectrum.adicAbv K' W) (RayClass.adicAbv_isNontrivial W) w'

local instance finitePlaceNormUpperLocalizedAbelianGalois :
    IsAbelianGalois (finitePlaceNormCompletion K' W) (finitePlaceNormLocalizedCompletion K' L' W w') :=
  LocalClassFieldTheory.localizedCompletion_isAbelianGalois
    (NumberField.HeightOneSpectrum.adicAbv K' W) (RayClass.adicAbv_isNontrivial W) w'

local instance finitePlaceNormLowerUltrametric :
    IsUltrametricDist (finitePlaceNormCompletion K v) :=
  finitePlaceArtinCompletionIsUltrametricDist (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

local instance finitePlaceNormLowerValued :
    Valued (finitePlaceNormCompletion K v) ℝ≥0 :=
  finitePlaceArtinCompletionValued (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

local instance finitePlaceNormLowerValuationNontrivial :
    (Valued.v : Valuation (finitePlaceNormCompletion K v) ℝ≥0).IsNontrivial :=
  (inferInstance :
    (NormedField.valuation (K := (finitePlaceNormCompletion K v))).IsNontrivial)

local instance finitePlaceNormLowerValuativeRel :
    ValuativeRel (finitePlaceNormCompletion K v) :=
  finitePlaceArtinCompletionValuativeRel (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

local instance finitePlaceNormLowerValuationCompatible :
    (Valued.v : Valuation (finitePlaceNormCompletion K v) ℝ≥0).Compatible :=
  Valuation.Compatible.ofValuation
    (Valued.v : Valuation (finitePlaceNormCompletion K v) ℝ≥0)

local instance finitePlaceNormLowerValuativeRelNontrivial :
    ValuativeRel.IsNontrivial (finitePlaceNormCompletion K v) :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation (finitePlaceNormCompletion K v) ℝ≥0)).2 inferInstance

local instance finitePlaceNormLowerLocalField :
    IsNonarchimedeanLocalField (finitePlaceNormCompletion K v) :=
  finitePlaceArtinCompletionIsNonarchimedeanLocalField (NumberField.HeightOneSpectrum.adicAbv K v)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

local instance finitePlaceNormUpperUltrametric :
    IsUltrametricDist (finitePlaceNormCompletion K' W) :=
  finitePlaceArtinCompletionIsUltrametricDist (NumberField.HeightOneSpectrum.adicAbv K' W)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W)

local instance finitePlaceNormUpperValued :
    Valued (finitePlaceNormCompletion K' W) ℝ≥0 :=
  finitePlaceArtinCompletionValued (NumberField.HeightOneSpectrum.adicAbv K' W)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W)

local instance finitePlaceNormUpperValuationNontrivial :
    (Valued.v : Valuation (finitePlaceNormCompletion K' W) ℝ≥0).IsNontrivial :=
  (inferInstance :
    (NormedField.valuation (K := (finitePlaceNormCompletion K' W))).IsNontrivial)

local instance finitePlaceNormUpperValuativeRel :
    ValuativeRel (finitePlaceNormCompletion K' W) :=
  finitePlaceArtinCompletionValuativeRel (NumberField.HeightOneSpectrum.adicAbv K' W)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W)

local instance finitePlaceNormUpperValuationCompatible :
    (Valued.v : Valuation (finitePlaceNormCompletion K' W) ℝ≥0).Compatible :=
  Valuation.Compatible.ofValuation
    (Valued.v : Valuation (finitePlaceNormCompletion K' W) ℝ≥0)

local instance finitePlaceNormUpperValuativeRelNontrivial :
    ValuativeRel.IsNontrivial (finitePlaceNormCompletion K' W) :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation (finitePlaceNormCompletion K' W) ℝ≥0)).2 inferInstance

local instance finitePlaceNormUpperLocalField :
    IsNonarchimedeanLocalField (finitePlaceNormCompletion K' W) :=
  finitePlaceArtinCompletionIsNonarchimedeanLocalField (NumberField.HeightOneSpectrum.adicAbv K' W)
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W)

public noncomputable def finitePlaceNormRestrictedArtin
    [NumberField L]
    (hW : finitePlaceBelow (K := K) W = v)
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (y : ((finitePlaceNormCompletion K' W))ˣ) :
    finitePlaceNormLocalizedAut K L v w := by
  exact
    finitePlaceCrossLocalRestrictionMonoidHom
      (K := K) (L := L) (K' := K') (L' := L')
      v W hW w w' hcentres
      (finitePlaceLocalArtinMonoidHom
        (K := K') (L := L') W w'
        (finitePlaceCompletionUnitsContinuousMulEquiv W y))

public noncomputable def finitePlaceNormLowerArtin
    (hW : finitePlaceBelow (K := K) W = v)
    (y : ((finitePlaceNormCompletion K' W))ˣ) :
    finitePlaceNormLocalizedAut K L v w := by
  exact
    finitePlaceLocalArtinMonoidHom
      (K := K) (L := L) v w
      (finitePlaceCompletionUnitsContinuousMulEquiv v
      (finitePlaceRelativeNormUnits
          (K := K) (K' := K') v W hW y))

public noncomputable def finitePlaceNormUpperRawArtin
    (y : ((finitePlaceNormCompletion K' W))ˣ) :
    finitePlaceNormLocalizedAut K' L' W w' :=
  LocalClassFieldTheory.abelianLocalArtinMonoidHom
    (finitePlaceNormCompletion K' W) (finitePlaceNormLocalizedCompletion K' L' W w') y

public noncomputable def finitePlaceNormLowerRawArtin
    (hW : finitePlaceBelow (K := K) W = v)
    (y : ((finitePlaceNormCompletion K' W))ˣ) :
    finitePlaceNormLocalizedAut K L v w :=
  LocalClassFieldTheory.abelianLocalArtinMonoidHom
    (finitePlaceNormCompletion K v) (finitePlaceNormLocalizedCompletion K L v w)
    (finitePlaceRelativeNormUnits
      (K := K) (K' := K') v W hW y)

public theorem finitePlaceNormUpperArtin_eq_raw
    (y : ((finitePlaceNormCompletion K' W))ˣ) :
    finitePlaceLocalArtinMonoidHom
        (K := K') (L := L') W w'
        (finitePlaceCompletionUnitsContinuousMulEquiv W y) =
      finitePlaceNormUpperRawArtin
        (K' := K') (L' := L') W w' y := by
  rw [
    finitePlaceLocalArtinMonoidHom_apply
      (K := K') (L := L') W w'
        (finitePlaceCompletionUnitsContinuousMulEquiv W y)]
  have hy :
      (↑(finitePlaceCompletionUnitsContinuousMulEquiv W) :
          ((finitePlaceNormCompletion K' W))ˣ ≃* (W.adicCompletion K')ˣ).symm
          (finitePlaceCompletionUnitsContinuousMulEquiv W y) =
        y :=
    (finitePlaceCompletionUnitsContinuousMulEquiv W).symm_apply_apply y
  rw [hy]
  rfl

public theorem finitePlaceNormLowerArtin_eq_raw
    (hW : finitePlaceBelow (K := K) W = v)
    (y : ((finitePlaceNormCompletion K' W))ˣ) :
    finitePlaceNormLowerArtin
        (K := K) (L := L) (K' := K')
        v W w hW y =
      finitePlaceNormLowerRawArtin
        (K := K) (L := L) (K' := K')
        v W w hW y := by
  unfold finitePlaceNormLowerArtin
  rw [
    finitePlaceLocalArtinMonoidHom_apply
      (K := K) (L := L) v w
        (finitePlaceCompletionUnitsContinuousMulEquiv v
          (finitePlaceRelativeNormUnits
            (K := K) (K' := K') v W hW y))]
  have hy :
      (↑(finitePlaceCompletionUnitsContinuousMulEquiv v) :
          ((finitePlaceNormCompletion K v))ˣ ≃* (v.adicCompletion K)ˣ).symm
          (finitePlaceCompletionUnitsContinuousMulEquiv v
            (finitePlaceRelativeNormUnits
              (K := K) (K' := K') v W hW y)) =
        finitePlaceRelativeNormUnits
          (K := K) (K' := K') v W hW y :=
    (finitePlaceCompletionUnitsContinuousMulEquiv v).symm_apply_apply _
  rw [hy]
  rfl

public theorem finitePlaceNormRawArtin_naturality
    [NumberField L]
    (hW : finitePlaceBelow (K := K) W = v)
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (y : ((finitePlaceNormCompletion K' W))ˣ) :
    finitePlaceCrossLocalRestrictionMonoidHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W hW w w' hcentres
        (finitePlaceNormUpperRawArtin
          (K' := K') (L' := L') W w' y) =
      finitePlaceNormLowerRawArtin
        (K := K) (L := L) (K' := K')
        v W w hW y := by
  let C := finitePlaceNormCompletion K v
  let D := finitePlaceNormCompletion K' W
  let E := finitePlaceNormLocalizedCompletion K L v w
  let E' := finitePlaceNormLocalizedCompletion K' L' W w'
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  let : ContinuousSMul C D :=
    continuousSMul_of_algebraMap C D <|
      finitePlaceArtinRelativeCompletionRingHom_continuous
        (K := K) (K' := K') v W hW
  let : FiniteDimensional C D :=
    FiniteDimensional.of_locallyCompactSpace C
  let : CharZero C :=
    charZero_of_injective_algebraMap
      (algebraMap K C).injective
  let : Algebra.IsIntegral C D :=
    Algebra.IsIntegral.of_finite C D
  let : Algebra.IsSeparable C D :=
    Algebra.IsSeparable.of_integral C D
  let : Algebra E E' :=
    (finitePlaceArtinLocalizedCompletionRingHom
      (K := K) (L := L) (K' := K') (L' := L')
      v W w w' hcentres).toAlgebra
  let : Algebra C E' :=
    ((algebraMap D E').comp (algebraMap C D)).toAlgebra
  let : IsScalarTower C D E' :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C E E' :=
    IsScalarTower.of_algebraMap_eq' <| by
      apply RingHom.ext
      intro x
      exact
        finitePlaceArtinLocalizedCompletion_towerPoint
          (K := K) (L := L) (K' := K') (L' := L')
          v W hW w w' hcentres x
  let :
      (ValuativeRel.valuation C).HasExtension
        (ValuativeRel.valuation D) :=
    finitePlaceArtinCompletionHasExtension
      (K := K) (K' := K') v W hW
  let hGaloisE : IsGalois C E :=
    (inferInstance : IsAbelianGalois C E).toIsGalois
  let : Normal C E := hGaloisE.to_normal
  unfold finitePlaceNormUpperRawArtin
  unfold finitePlaceNormLowerRawArtin
  change
    AlgEquiv.restrictNormalHom E
        ((AlgEquiv.restrictScalarsHom C)
          (LocalClassFieldTheory.abelianLocalArtinMonoidHom
            D E' y)) =
      LocalClassFieldTheory.abelianLocalArtinMonoidHom C E
        (LocalFieldTheory.normUnits C D y)
  exact finitePlaceLocalArtin_norm_restriction_apply y

public theorem finitePlaceNormLocalizedArtin_naturality
    [NumberField L]
    (hW : finitePlaceBelow (K := K) W = v)
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (y : ((finitePlaceNormCompletion K' W))ˣ) :
    finitePlaceNormRestrictedArtin
        (K := K) (L := L) (K' := K') (L' := L')
        v W w w' hW hcentres y =
      finitePlaceNormLowerArtin
        (K := K) (L := L) (K' := K')
        v W w hW y := by
  calc
    _ =
        finitePlaceCrossLocalRestrictionMonoidHom
          (K := K) (L := L) (K' := K') (L' := L')
          v W hW w w' hcentres
          (finitePlaceNormUpperRawArtin
            (K' := K') (L' := L') W w' y) := by
      unfold finitePlaceNormRestrictedArtin
      exact congrArg
        (finitePlaceCrossLocalRestrictionMonoidHom
          (K := K) (L := L) (K' := K') (L' := L')
          v W hW w w' hcentres)
        (finitePlaceNormUpperArtin_eq_raw
          (K' := K') (L' := L') W w' y)
    _ =
        finitePlaceNormLowerRawArtin
          (K := K) (L := L) (K' := K')
          v W w hW y :=
      finitePlaceNormRawArtin_naturality
        (K := K) (L := L) (K' := K') (L' := L')
        v W w w' hW hcentres y
    _ =
        finitePlaceNormLowerArtin
          (K := K) (L := L) (K' := K')
          v W w hW y :=
      (finitePlaceNormLowerArtin_eq_raw
        (K := K) (L := L) (K' := K')
        v W w hW y).symm

public theorem
    finitePlaceLocalArtinMonoidHom_norm_restriction_localized
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (y : (finitePlaceNormCompletion K' W)ˣ) :
    finitePlaceCrossLocalRestrictionMonoidHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W hW w w' hcentres
        (finitePlaceLocalArtinMonoidHom
          (K := K') (L := L') W w'
          (finitePlaceCompletionUnitsContinuousMulEquiv W y)) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w
        (finitePlaceCompletionUnitsContinuousMulEquiv v
          (finitePlaceRelativeNormUnits
            (K := K) (K' := K') v W hW y)) := by
  calc
    _ =
        finitePlaceNormRestrictedArtin
          (K := K) (L := L) (K' := K') (L' := L')
          v W w w' hW hcentres y :=
      rfl
    _ =
        finitePlaceNormLowerArtin
          (K := K) (L := L) (K' := K')
          v W w hW y :=
      finitePlaceNormLocalizedArtin_naturality
        (K := K) (L := L) (K' := K') (L' := L')
        v W w w' hW hcentres y
    _ = _ :=
      rfl

theorem finitePlaceLocalArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (x : (W.adicCompletion K')ˣ) :
    letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
      (finitePlaceAdicCompletionMap
        K K' v ⟨W, hW⟩).toAlgebra
    finitePlaceCrossLocalRestrictionMonoidHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W hW w w' hcentres
        (finitePlaceLocalArtinMonoidHom
          (K := K') (L := L') W w' x) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K') x) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let C := vK.Completion
  let D := vK'.Completion
  let eCUnits :
      Cˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let eDUnits :
      Dˣ ≃* (W.adicCompletion K')ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv W
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    (finitePlaceAdicCompletionMap
      K K' v ⟨W, hW⟩).toAlgebra
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  calc
    finitePlaceCrossLocalRestrictionMonoidHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W hW w w' hcentres
        (finitePlaceLocalArtinMonoidHom
          (K := K') (L := L') W w' x) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w
        (eCUnits
          (finitePlaceRelativeNormUnits
            (K := K) (K' := K') v W hW
            (eDUnits.symm x))) :=
      by
        have h :=
          finitePlaceLocalArtinMonoidHom_norm_restriction_localized
            (K := K) (L := L) (K' := K') (L' := L')
            v W hW w w' hcentres (eDUnits.symm x)
        change
          finitePlaceCrossLocalRestrictionMonoidHom
              (K := K) (L := L) (K' := K') (L' := L')
              v W hW w w' hcentres
              (finitePlaceLocalArtinMonoidHom
                (K := K') (L := L') W w'
                (eDUnits (eDUnits.symm x))) =
            finitePlaceLocalArtinMonoidHom
              (K := K) (L := L) v w
              (eCUnits
                (finitePlaceRelativeNormUnits
                  (K := K) (K' := K') v W hW
                  (eDUnits.symm x))) at h
        rw [eDUnits.apply_symm_apply] at h
        exact h
    _ =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K') x) :=
      congrArg
        (finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v w)
        (finitePlaceArtinConcreteNormUnits
          (K := K) (K' := K') v W hW x)

end FinitePlaceNormRestrictionInstances

theorem
    finitePlaceArtinMonoidHomOfExtension_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      letI : NumberField L :=
        NumberField.of_module_finite K L
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w) :
    letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
      (finitePlaceAdicCompletionMap
        K K' v ⟨W, hW⟩).toAlgebra
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (finitePlaceArtinMonoidHomOfExtension
          (K := K') (L := L') W w') =
      (finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    (finitePlaceAdicCompletionMap
      K K' v ⟨W, hW⟩).toAlgebra
  let globalRestriction :
      (L' ≃ₐ[K'] L') →* (L ≃ₐ[K] L) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K)
  let localUpper :=
    finitePlaceLocalArtinMonoidHom
      (K := K') (L := L') W w'
  let localLower :=
    finitePlaceLocalArtinMonoidHom
      (K := K) (L := L) v w
  let localRestriction :=
    finitePlaceCrossLocalRestrictionMonoidHom
      (K := K) (L := L) (K' := K') (L' := L')
      v W hW w w' hcentres
  let norm :=
    LocalFieldTheory.normUnits
      (v.adicCompletion K) (W.adicCompletion K')
  calc
    globalRestriction.comp
        (finitePlaceArtinMonoidHomOfExtension
          (K := K') (L := L') W w') =
      globalRestriction.comp
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K') (L := L') W w').comp localUpper) :=
      congrArg
        (fun f => globalRestriction.comp f)
        (finitePlaceArtinMonoidHomOfExtension_factor
          (K := K') (L := L') W w')
    _ =
        (globalRestriction.comp
          (finitePlaceLocalToGlobalMonoidHom
            (K := K') (L := L') W w')).comp localUpper := by
      rfl
    _ =
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp
          localRestriction).comp localUpper :=
      congrArg
        (fun f :
            finitePlaceNormLocalizedAut K' L' W w' →*
              (L ≃ₐ[K] L) =>
          f.comp localUpper)
        (by
          apply MonoidHom.ext
          intro tau
          exact
            finitePlaceCrossDecompositionTransport
              (K := K) (L := L) (K' := K') (L' := L')
              v W hW w w' hcentres tau)
    _ =
        (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp
          (localRestriction.comp localUpper) := by
      rfl
    _ =
        (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp
          (localLower.comp norm) :=
      congrArg
        (fun f => (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp f)
        (by
          apply MonoidHom.ext
          intro x
          exact
            finitePlaceLocalArtinMonoidHom_norm_restriction
              (K := K) (L := L) (K' := K') (L' := L')
              v W hW w w' hcentres x)
    _ =
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp localLower).comp norm := by
      rfl
    _ =
        (finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v w).comp norm :=
      congrArg
        (fun f => f.comp norm)
        (finitePlaceArtinMonoidHomOfExtension_factor
          (K := K) (L := L) v w).symm

theorem chosenFinitePlaceArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (W : HeightOneSpectrum (𝓞 K')) :
    let v := finitePlaceBelow (K := K) W
    letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
      (finitePlaceAdicCompletionMap
        K K' v ⟨W, rfl⟩).toAlgebra
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
  let : NumberField L := NumberField.of_module_finite K L
  dsimp only
  let v :=
    finitePlaceBelow (K := K) W
  let w' :=
    chosenFinitePlaceExtension
      (L := L') W
  let U' :=
    finitePlaceExtensionCentre
      (K := K') (L := L') W w'
  let U :=
    finitePlaceBelow (K := L) U'
  have hUK : finitePlaceBelow (K := K) U = v := by
    calc
      finitePlaceBelow (K := K) U =
          finitePlaceBelow (K := K) U' := by
        exact
          finitePlaceBelow_finitePlaceBelow
            (K := K) (M := L) (L := L') U'
      _ =
          finitePlaceBelow (K := K)
            (finitePlaceBelow (K := K') U') := by
        symm
        exact
          finitePlaceBelow_finitePlaceBelow
            (K := K) (M := K') (L := L') U'
      _ = finitePlaceBelow (K := K) W := by
        rw [
          finitePlaceBelow_finitePlaceExtensionCentre
            (K := K') (L := L') W w']
      _ = v := rfl
  let Uv :
      {Q : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) Q = v} :=
    ⟨U, hUK⟩
  let w :
      AbsoluteValueExtension
        (NumberField.HeightOneSpectrum.adicAbv K v) L :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) v).symm Uv
  have hwCentre :
      finitePlaceExtensionCentre
          (K := K) (L := L) v w = U := by
    have h :=
      congrArg Subtype.val
        ((finitePlaceExtensionEquivAbove
          (K := K) (L := L) v).apply_symm_apply Uv)
    simpa only [
      finitePlaceExtensionEquivAbove_coe
    ] using h
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    (finitePlaceAdicCompletionMap
      K K' v ⟨W, rfl⟩).toAlgebra
  calc
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
      exact
        finitePlaceArtinMonoidHomOfExtension_norm_restriction
          (K := K) (L := L) v W rfl w w'
          (by
            change
              finitePlaceBelow (K := L) U' =
                finitePlaceExtensionCentre
                  (K := K) (L := L) v w
            rw [hwCentre])
    _ =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
      change
        (finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v w).comp
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.adicCompletion K')) =
          (finitePlaceArtinMonoidHomOfExtension
            (K := K) (L := L) v
              (chosenFinitePlaceExtension
                (L := L) v)).comp
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.adicCompletion K'))
      exact congrArg
        (fun f : (v.adicCompletion K)ˣ →* (L ≃ₐ[K] L) =>
          f.comp
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.adicCompletion K')))
        (finitePlaceArtinMonoidHomOfExtension_eq
          (K := K) (L := L) v w
          (chosenFinitePlaceExtension
            (L := L) v))

theorem chosenFinitePlaceArtinMonoidHom_norm_restriction_of_below_eq
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
      (finitePlaceAdicCompletionMap
        K K' v ⟨W, hW⟩).toAlgebra
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
  subst v
  exact
    chosenFinitePlaceArtinMonoidHom_norm_restriction
      (K := K) (L := L) (K' := K') (L' := L') W

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.NormLocalOrder
section
open scoped NumberField ValuativeRel WithZero
open NumberField IsDedekindDomain

noncomputable section

namespace FiniteIdeleGroup

universe u v w

private lemma withZeroMultiplicativeInt_le_exp_neg_one_of_lt_one
    (γ : WithZero (Multiplicative ℤ)) (hγ : γ < 1) :
    γ ≤ WithZero.exp (-1 : ℤ) := by
  cases γ using WithZero.recZeroCoe with
  | zero =>
      exact bot_le
  | coe γ =>
      rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_le_coe]
      rw [← Multiplicative.toAdd_le]
      change Multiplicative.toAdd γ ≤ (-1 : ℤ)
      have hγ' : Multiplicative.toAdd γ < (0 : ℤ) := by
        have : γ < (1 : Multiplicative ℤ) := by
          simpa using hγ
        change
          Multiplicative.toAdd γ <
            Multiplicative.toAdd (1 : Multiplicative ℤ)
        exact Multiplicative.toAdd_lt.mpr this
      omega

private theorem normalizedValue_eq_withZeroLog_of_surjective
    (F : Type w)
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (ν : Valuation F (WithZero (Multiplicative ℤ)))
    [ν.Compatible]
    (hν : Function.Surjective ν)
    (x : Fˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.v F
        (Additive.ofMul x) =
      WithZero.log (ν (x : F)) := by
  let ν₀ := ValuativeRel.valuation F
  have hEquiv : ν₀.IsEquiv ν :=
    ValuativeRel.isEquiv ν₀ ν
  obtain ⟨π, hπ⟩ :=
    hν (WithZero.exp (-1 : ℤ))
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  let ϖ : Fˣ := Units.mk0 π hπ0
  have hπlt : ν π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hπIntrinsicLt : ν₀ π < 1 :=
    hEquiv.lt_one_iff_lt_one.mpr hπlt
  have hπIntrinsicMax :
      ∀ γ : ValuativeRel.ValueGroupWithZero F,
        γ < 1 → γ ≤ ν₀ π := by
    intro γ hγ
    obtain ⟨y, hy⟩ :=
      ValuativeRel.valuation_surjective γ
    have hylt : ν y < 1 := by
      apply hEquiv.lt_one_iff_lt_one.mp
      simpa [ν₀, hy]
    have hyle : ν y ≤ ν π := by
      rw [hπ]
      exact
        withZeroMultiplicativeInt_le_exp_neg_one_of_lt_one
          (ν y) hylt
    have hyle' : ν₀ y ≤ ν₀ π :=
      hEquiv.le_iff_le.mpr hyle
    simpa [ν₀, hy] using hyle'
  let φ :=
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hφπ :
      φ (ν₀ π) = WithZero.exp (-1 : ℤ) := by
    apply le_antisymm
    · exact
        withZeroMultiplicativeInt_le_exp_neg_one_of_lt_one
          (φ (ν₀ π)) (by
            have h := φ.strictMono hπIntrinsicLt
            simpa [φ] using h)
    · let γ : ValuativeRel.ValueGroupWithZero F :=
        φ.symm (WithZero.exp (-1 : ℤ))
      have hγlt : γ < 1 := by
        have hneg :
            WithZero.exp (-1 : ℤ) <
              (1 : WithZero (Multiplicative ℤ)) := by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
          omega
        have h := φ.symm.strictMono hneg
        simpa [γ, φ] using h
      have hγle := hπIntrinsicMax γ hγlt
      have hmap := φ.toOrderIso.monotone hγle
      rw [← φ.apply_symm_apply (WithZero.exp (-1 : ℤ))]
      exact hmap
  have hϖValue :
      LocalFieldTheory.IsNonarchimedeanLocalField.v F
          (Additive.ofMul ϖ) = -1 := by
    rw [LocalFieldTheory.IsNonarchimedeanLocalField.v_apply]
    apply (WithZero.toAdd_unzero_eq_iff _ (-1 : ℤ)).2
    change
      φ (ν₀ ((ϖ : Fˣ) : F)) =
        ((Multiplicative.ofAdd (-1 : ℤ) :
            Multiplicative ℤ) :
          WithZero (Multiplicative ℤ))
    change
      φ (ν₀ π) =
        ((Multiplicative.ofAdd (-1 : ℤ) :
            Multiplicative ℤ) :
          WithZero (Multiplicative ℤ))
    simpa only [WithZero.exp_eq_coe_ofAdd] using hφπ
  let n : ℤ := WithZero.log (ν (x : F))
  let y : Fˣ := x * ϖ ^ n
  have hxν0 : ν (x : F) ≠ 0 :=
    (Valuation.ne_zero_iff ν).2 x.ne_zero
  have hyν : ν (y : F) = 1 := by
    have hϖν : ν (ϖ : F) = WithZero.exp (-1 : ℤ) := by
      simpa [ϖ] using hπ
    calc
      ν (y : F) =
          ν (x : F) * ν (ϖ : F) ^ n := by
            simp [y]
      _ =
          WithZero.exp n * WithZero.exp (-1 : ℤ) ^ n := by
            rw [← WithZero.exp_log hxν0]
            rw [hϖν]
      _ =
          WithZero.exp n *
            WithZero.exp (n • (-1 : ℤ)) := by
              rw [WithZero.exp_zsmul]
      _ = WithZero.exp (n + n • (-1 : ℤ)) := by
            rw [WithZero.exp_add]
      _ = 1 := by
            simp
  have hyInvν : ν ((y⁻¹ : Fˣ) : F) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hyν, inv_one]
  have hyMem : (y : F) ∈ 𝒪[F] := by
    change ν₀ (y : F) ≤ 1
    exact hEquiv.le_one_iff_le_one.mpr (by rw [hyν])
  have hyInvMem : ((y⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
    change ν₀ ((y⁻¹ : Fˣ) : F) ≤ 1
    exact hEquiv.le_one_iff_le_one.mpr (by rw [hyInvν])
  let yInteger : 𝒪[F]ˣ :=
    { val := ⟨(y : F), hyMem⟩
      inv := ⟨((y⁻¹ : Fˣ) : F), hyInvMem⟩
      val_inv := by
        apply Subtype.ext
        simp
      inv_val := by
        apply Subtype.ext
        simp }
  have hyField :
      LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          F yInteger =
        y := by
    apply Units.ext
    rfl
  have hyValue :
      LocalFieldTheory.IsNonarchimedeanLocalField.v F
          (Additive.ofMul y) = 0 := by
    rw [← hyField]
    exact
      LocalFieldTheory.IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits
        F yInteger
  have hdecomp : y * ϖ ^ (-n) = x := by
    rw [show y = x * ϖ ^ n by rfl, mul_assoc, zpow_neg,
      mul_inv_cancel, mul_one]
  have hdecompValue :=
    congrArg
      (fun z : Fˣ =>
        LocalFieldTheory.IsNonarchimedeanLocalField.v F
          (Additive.ofMul z))
      hdecomp
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.v_mul,
    hyValue,
    LocalFieldTheory.IsNonarchimedeanLocalField.v_zpow,
    hϖValue] at hdecompValue
  dsimp [n] at hdecompValue ⊢
  linarith

private noncomputable def intrinsicIntegerEquivValuedInteger
    (F : Type w)
    [Field F] [ValuativeRel F]
    [Valued F (WithZero (Multiplicative ℤ))]
    [(Valued.v :
      Valuation F (WithZero (Multiplicative ℤ))).Compatible] :
    𝒪[F] ≃+* Valued.integer F := by
  apply RingEquiv.subringCongr
  exact congrArg ValuationSubring.toSubring <|
    (Valuation.isEquiv_iff_valuationSubring
      (ValuativeRel.valuation F)
      (Valued.v : Valuation F (WithZero (Multiplicative ℤ)))).mp <|
      ValuativeRel.isEquiv
        (ValuativeRel.valuation F)
        (Valued.v :
          Valuation F (WithZero (Multiplicative ℤ)))

private noncomputable def intrinsicResidueFieldEquivValuedResidueField
    (F : Type w)
    [Field F] [ValuativeRel F]
    [Valued F (WithZero (Multiplicative ℤ))]
    [(Valued.v :
      Valuation F (WithZero (Multiplicative ℤ))).Compatible] :
    𝓀[F] ≃+* Valued.ResidueField F :=
  IsLocalRing.ResidueField.mapEquiv
    (intrinsicIntegerEquivValuedInteger F)

private theorem absNorm_eq_card_intrinsicAdicResidueField
    (K : Type u) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    [ValuativeRel (v.adicCompletion K)]
    [(Valued.v :
      Valuation (v.adicCompletion K)
        (WithZero (Multiplicative ℤ))).Compatible] :
    Ideal.absNorm v.asIdeal =
      Nat.card 𝓀[v.adicCompletion K] := by
  calc
    Ideal.absNorm v.asIdeal =
        Nat.card
          (Valued.ResidueField (v.adicCompletion K)) := by
      rw [Ideal.absNorm_apply]
      exact
        Nat.card_congr
          (GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField
            (K := K) v).toEquiv
    _ = Nat.card 𝓀[v.adicCompletion K] := by
      exact
        (Nat.card_congr
          (intrinsicResidueFieldEquivValuedResidueField
            (v.adicCompletion K)).toEquiv).symm

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

theorem localOrder_normUnits
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀})
    (x : (W.1.adicCompletion L)ˣ) :
    letI : Algebra
        (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    (localOrder v₀
      (LocalFieldTheory.normUnits
        (v₀.adicCompletion K) (W.1.adicCompletion L) x)).toAdd =
      (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
        (localOrder W.1 x).toAdd := by
  classical
  let F := v₀.adicCompletion K
  let E := W.1.adicCompletion L
  let : Algebra F E :=
    (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
  let : IsScalarTower K F E :=
    finitePlaceAdicCompletionMap_isScalarTower K L v₀ W
  let : FiniteDimensional F E :=
    finitePlaceAdicCompletionMap_moduleFinite K L v₀ W
  let : CharZero F :=
    charZero_of_injective_algebraMap
      (algebraMap K F).injective
  let : Algebra.IsIntegral F E :=
    Algebra.IsIntegral.of_finite F E
  let : Algebra.IsSeparable F E :=
    Algebra.IsSeparable.of_integral F E
  let νF : Valuation F (WithZero (Multiplicative ℤ)) :=
    Valued.v
  let νE : Valuation E (WithZero (Multiplicative ℤ)) :=
    Valued.v
  have hνF : Function.Surjective νF := by
    simpa [F, νF] using
      v₀.valuedAdicCompletion_surjective K
  have hνE : Function.Surjective νE := by
    simpa [E, νE] using
      W.1.valuedAdicCompletion_surjective L
  let : ValuativeRel F :=
    ValuativeRel.ofValuation νF
  let : ValuativeRel E :=
    ValuativeRel.ofValuation νE
  let : νF.Compatible :=
    Valuation.Compatible.ofValuation νF
  let : νE.Compatible :=
    Valuation.Compatible.ofValuation νE
  let : νF.IsNontrivial := by
    obtain ⟨π, hπ⟩ :=
      hνF (WithZero.exp (-1 : ℤ))
    refine ⟨⟨π, ?_, ?_⟩⟩
    · rw [hπ]
      simp
    · rw [hπ]
      change
        WithZero.exp (-1 : ℤ) ≠
          WithZero.exp (0 : ℤ)
      simp
  let : νE.IsNontrivial := by
    obtain ⟨π, hπ⟩ :=
      hνE (WithZero.exp (-1 : ℤ))
    refine ⟨⟨π, ?_, ?_⟩⟩
    · rw [hπ]
      simp
    · rw [hπ]
      change
        WithZero.exp (-1 : ℤ) ≠
          WithZero.exp (0 : ℤ)
      simp
  let : ValuativeRel.IsNontrivial F :=
    (ValuativeRel.isNontrivial_iff_isNontrivial νF).2
      inferInstance
  let : ValuativeRel.IsNontrivial E :=
    (ValuativeRel.isNontrivial_iff_isNontrivial νE).2
      inferInstance
  let : IsValuativeTopology F :=
    LocalFieldTheory.isValuativeTopology_of_valued_ofValuation
      F (WithZero (Multiplicative ℤ))
  let : IsValuativeTopology E :=
    LocalFieldTheory.isValuativeTopology_of_valued_ofValuation
      E (WithZero (Multiplicative ℤ))
  let : IsNonarchimedeanLocalField F :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let : IsNonarchimedeanLocalField E :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let ν₀F := ValuativeRel.valuation F
  let ν₀E := ValuativeRel.valuation E
  let : W.1.asIdeal.LiesOver v₀.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  let : ν₀F.HasExtension ν₀E := by
    apply Valuation.HasExtension.ofComapInteger
    ext z
    change
      ν₀E (algebraMap F E z) ≤ 1 ↔
        ν₀F z ≤ 1
    rw [(ValuativeRel.isEquiv ν₀E νE).le_one_iff_le_one,
      (ValuativeRel.isEquiv ν₀F νF).le_one_iff_le_one]
    have hmap :
        νE (algebraMap F E z) =
          νF z ^
            W.1.asIdeal.ramificationIdx (𝓞 K) := by
      have h :=
        finitePlaceAdicCompletionMap_valued
          K L v₀ W z
      rw [Ideal.ramificationIdx'_eq_ramificationIdx
        v₀.asIdeal W.1.asIdeal v₀.ne_bot] at h
      exact h
    rw [hmap,
      pow_le_one_iff
        (W.1.asIdeal.ramificationIdx_pos
          (𝓞 K)).ne']
  let : Algebra 𝒪[F] E :=
    Algebra.ofSubsemiring 𝒪[F]
  let : IsIntegralClosure 𝒪[E] 𝒪[F] E :=
    LocalFieldTheory.localCompleteDVF_integerRing_isIntegralClosure F E
  have hNormValue :=
    LocalClassFieldTheory.v_normUnits_eq_residue_finrank_mul_of_isSeparable
      F E x
  rw [
    normalizedValue_eq_withZeroLog_of_surjective
      F νF hνF
        (LocalFieldTheory.normUnits F E x),
    normalizedValue_eq_withZeroLog_of_surjective
      E νE hνE x
  ] at hNormValue
  have hResidueDegree :
      Module.finrank 𝓀[F] 𝓀[E] =
        W.1.asIdeal.inertiaDeg (𝓞 K) := by
    apply
      Nat.pow_right_injective
        (Nat.succ_le_iff.mpr
          (HeightOneSpectrum.one_lt_absNorm v₀))
    calc
      Ideal.absNorm v₀.asIdeal ^
            Module.finrank 𝓀[F] 𝓀[E] =
          Nat.card 𝓀[F] ^
            Module.finrank 𝓀[F] 𝓀[E] := by
              rw [
                absNorm_eq_card_intrinsicAdicResidueField
                  K v₀
              ]
      _ = Nat.card 𝓀[E] :=
        Module.natCard_eq_pow_finrank.symm
      _ = Ideal.absNorm W.1.asIdeal := by
        rw [
          absNorm_eq_card_intrinsicAdicResidueField
            L W.1
        ]
      _ =
          Ideal.absNorm v₀.asIdeal ^
            W.1.asIdeal.inertiaDeg (𝓞 K) := by
        exact
          (Ideal.absNorm_pow_inertiaDeg
            v₀.asIdeal W.1.asIdeal).symm
  rw [hResidueDegree] at hNormValue
  rw [localOrder_apply, localOrder_apply]
  change
    -WithZero.log
        (νF
          (LocalFieldTheory.normUnits F E x : F)) =
      (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
        -WithZero.log (νE (x : E))
  calc
    -WithZero.log
          (νF
            (LocalFieldTheory.normUnits F E x : F)) =
        -((W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          WithZero.log (νE (x : E))) := by
            rw [hNormValue]
    _ =
        (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          -WithZero.log (νE (x : E)) := by
            ring

end FiniteIdeleGroup

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.FinitePlaceDecomposition
section
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

theorem
    restrictAutomorphismScalars_mem_finitePlaceDecompositionGroup_of_relative_eq_top
    {F M L : Type}
    [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra F M] [Algebra M L] [Algebra F L]
    [IsScalarTower F M L]
    [FiniteDimensional F L]
    [FiniteDimensional M L]
    [IsGalois F L] [IsGalois M L]
    [IsMulCommutative (L ≃ₐ[F] L)]
    (p : HeightOneSpectrum (𝓞 F))
    (q : HeightOneSpectrum (𝓞 M))
    (hq :
      finitePlaceBelow (K := F) q = p)
    (hfull :
      finitePlaceDecompositionGroup
          (K := M) (L := L) q =
        ⊤)
    (tau : L ≃ₐ[M] L) :
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := F) (M := M) tau ∈
      finitePlaceDecompositionGroup
        (K := F) (L := L) p := by
  let wM :=
    chosenFinitePlaceExtension
      (L := L) q
  let W :=
    finitePlaceExtensionCentre
      (K := M) (L := L) q wM
  have hWM :
      finitePlaceBelow (K := M) W =
        q :=
    finitePlaceBelow_finitePlaceExtensionCentre
      (K := M) (L := L) q wM
  have hWF :
      finitePlaceBelow (K := F) W =
        p := by
    rw [
      ← finitePlaceBelow_finitePlaceBelow
        (K := F) (M := M) (L := L) W,
      hWM, hq]
  let Wp :
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := F) W = p} :=
    ⟨W, hWF⟩
  let wF :=
    (finitePlaceExtensionEquivAbove
      (K := F) (L := L) p).symm Wp
  have hwFcentre :
      finitePlaceExtensionCentre
          (K := F) (L := L) p wF =
        W := by
    have hh :=
      (finitePlaceExtensionEquivAbove
        (K := F) (L := L) p).apply_symm_apply Wp
    simpa only [wF, Wp, finitePlaceExtensionEquivAbove_coe] using
      congrArg
        (fun T :
          {W : HeightOneSpectrum (𝓞 L) //
            finitePlaceBelow (K := F) W = p} =>
          (T : HeightOneSpectrum (𝓞 L))) hh
  have hequiv : wM.1.IsEquiv wF.1 := by
    apply
      finitePlaceExtensions_isEquiv_of_centres_eq
        (F := M) (M := F) q p wM wF
    simpa [W] using hwFcentre.symm
  have hDvalue :
      HilbertRamification.absoluteValueDecompositionGroup
          F wM.1 =
        HilbertRamification.absoluteValueDecompositionGroup
          F wF.1 :=
    absoluteValueDecompositionGroup_eq_of_absoluteValue_isEquiv
      wM.1 wF.1 hequiv
  have hDchosen :
      HilbertRamification.absoluteValueDecompositionGroup
          F wF.1 =
        HilbertRamification.absoluteValueDecompositionGroup
          F
          (chosenFinitePlaceExtension
            (L := L) p).1 :=
    absoluteValueDecompositionGroup_eq_of_exactExtensions_of_isMulCommutative
      (HeightOneSpectrum.adicAbv F p)
      (RayClass.adicAbv_isNontrivial p)
      wF
      (chosenFinitePlaceExtension
        (L := L) p)
  have htauM :
      tau ∈
        HilbertRamification.absoluteValueDecompositionGroup
          M wM.1 := by
    change
      tau ∈
        finitePlaceDecompositionGroup
          (K := M) (L := L) q
    rw [hfull]
    exact Subgroup.mem_top tau
  let rho :=
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
      (K := F) (M := M) tau
  have hrho :
      rho ∈
        HilbertRamification.absoluteValueDecompositionGroup
          F wM.1 := by
    exact
      (HilbertRamification.decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
          (K := F) (M := M) wM.1 tau).mpr htauM
  change
    rho ∈
      HilbertRamification.absoluteValueDecompositionGroup
        F
        (chosenFinitePlaceExtension
          (L := L) p).1
  rw [← hDchosen, ← hDvalue]
  exact hrho

theorem finitePlaceDecompositionGroup_isCyclic_of_chosenUnramified
    {F L : Type}
    [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (v : HeightOneSpectrum (𝓞 F))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := F) (L := L) v) :
    IsCyclic
      (finitePlaceDecompositionGroup
        (K := F) (L := L) v) := by
  let Fv :=
    ChosenFinitePlaceBaseCompletion
      (K := F) v
  let Lv :=
    ChosenFinitePlaceLocalizedCompletion
      (K := F) (L := L) v
  let :
      LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        Fv Lv := by
    simpa [Fv, Lv, ChosenFinitePlaceIsUnramified] using hunram
  let eLocal :
      finitePlaceDecompositionGroup
          (K := F) (L := L) v ≃*
        (Lv ≃ₐ[Fv] Lv) :=
    HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
        (HeightOneSpectrum.adicAbv F v)
        (RayClass.adicAbv_isNontrivial v)
        (chosenFinitePlaceExtension
          (L := L) v)
  exact
    eLocal.isCyclic.mpr
      (LocalFieldTheory.isCyclic_galoisGroup_of_unramifiedValuation
        Fv Lv)

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace
section
open scoped NumberField Classical TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

variable {K : Type*} [Field K] [NumberField K]

def infinitePlaceValue
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    (w : InfinitePlace K) → w.Completionˣ :=
  Pi.mulSingle
    (M := fun u : InfinitePlace K ↦ u.Completionˣ)
    v x

omit [NumberField K] in
@[simp]
theorem infinitePlaceValue_same
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    infinitePlaceValue v x v = x := by
  exact Pi.mulSingle_eq_same
    (M := fun u : InfinitePlace K ↦ u.Completionˣ) v x

omit [NumberField K] in
@[simp]
theorem infinitePlaceValue_of_ne
    (v w : InfinitePlace K)
    (x : v.Completionˣ)
    (h : w ≠ v) :
    infinitePlaceValue v x w = 1 := by
  exact Pi.mulSingle_eq_of_ne
    (M := fun u : InfinitePlace K ↦ u.Completionˣ) h x

def infinitePlaceIdele
    (v : InfinitePlace K) :
    v.Completionˣ →* IdeleGroup K where
  toFun x :=
    (ContinuousMulEquiv.piUnits.symm
      (infinitePlaceValue v x), 1)
  map_one' := by
    have hvalue : infinitePlaceValue v 1 = 1 := by
      funext w
      by_cases hw : w = v
      · subst w
        exact infinitePlaceValue_same v 1
      · exact infinitePlaceValue_of_ne v w 1 hw
    apply Prod.ext
    · change
        ContinuousMulEquiv.piUnits.symm
            (infinitePlaceValue v 1) = 1
      rw [hvalue, map_one]
    · simp
  map_mul' x y := by
    have hvalue :
        infinitePlaceValue v (x * y) =
          infinitePlaceValue v x * infinitePlaceValue v y := by
      funext w
      by_cases hw : w = v
      · subst w
        simp
      · simp [infinitePlaceValue_of_ne v w x hw,
          infinitePlaceValue_of_ne v w y hw,
          infinitePlaceValue_of_ne v w (x * y) hw]
    apply Prod.ext
    · change
        ContinuousMulEquiv.piUnits.symm
            (infinitePlaceValue v (x * y)) =
          ContinuousMulEquiv.piUnits.symm
              (infinitePlaceValue v x) *
            ContinuousMulEquiv.piUnits.symm
              (infinitePlaceValue v y)
      rw [hvalue, map_mul]
    · simp

theorem continuous_infinitePlaceIdele
    (v : InfinitePlace K) :
    Continuous (infinitePlaceIdele v) := by
  change Continuous
    (fun x : v.Completionˣ ↦
      (ContinuousMulEquiv.piUnits.symm
        (infinitePlaceValue v x), 1))
  have hvalue :
      Continuous
        (fun x : v.Completionˣ ↦
          infinitePlaceValue v x) := by
    simpa only [infinitePlaceValue] using
      (continuous_mulSingle
        (A := fun u : InfinitePlace K ↦ u.Completionˣ) v)
  exact
    (ContinuousMulEquiv.piUnits.symm.continuous.comp
      hvalue).prodMk continuous_const

def infinitePlaceIdeleContinuous
    (v : InfinitePlace K) :
    v.Completionˣ →ₜ* IdeleGroup K where
  __ := infinitePlaceIdele v
  continuous_toFun := continuous_infinitePlaceIdele v

@[simp]
theorem infinitePlaceIdeleContinuous_apply
    (v : InfinitePlace K) (x : v.Completionˣ) :
    infinitePlaceIdeleContinuous v x =
      infinitePlaceIdele v x :=
  rfl

@[simp]
theorem infinitePlaceIdele_infiniteComponent_same
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    IdeleGroup.infiniteComponent v
        (infinitePlaceIdele v x) = x := by
  change
    ContinuousMulEquiv.piUnits
        (ContinuousMulEquiv.piUnits.symm
          (infinitePlaceValue v x)) v = x
  rw [ContinuousMulEquiv.piUnits.apply_symm_apply]
  exact infinitePlaceValue_same v x

@[simp]
theorem infinitePlaceIdele_infiniteComponent_of_ne
    (v w : InfinitePlace K)
    (x : v.Completionˣ)
    (h : w ≠ v) :
    IdeleGroup.infiniteComponent w
        (infinitePlaceIdele v x) = 1 := by
  change
    ContinuousMulEquiv.piUnits
        (ContinuousMulEquiv.piUnits.symm
          (infinitePlaceValue v x)) w = 1
  rw [ContinuousMulEquiv.piUnits.apply_symm_apply]
  exact infinitePlaceValue_of_ne v w x h

@[simp]
theorem infinitePlaceIdele_finiteComponent
    (v : InfinitePlace K)
    (w : HeightOneSpectrum (𝓞 K))
    (x : v.Completionˣ) :
    IdeleGroup.finiteComponent w
        (infinitePlaceIdele v x) = 1 := by
  rfl

def infinitePlaceIdeleClass
    (v : InfinitePlace K) :
    v.Completionˣ →* IdeleClassGroup K :=
  (QuotientGroup.mk'
    (IdeleGroup.principalSubgroup K)).comp
      (infinitePlaceIdele v)

def finitePlaceValue
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletion K)ˣ :=
  if h : w = v then h.symm ▸ x else 1

@[simp]
theorem finitePlaceValue_same
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceValue v x v = x := by
  simp [finitePlaceValue]

@[simp]
theorem finitePlaceValue_of_ne
    (v w : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (h : w ≠ v) :
    finitePlaceValue v x w = 1 := by
  simp [finitePlaceValue, h]

def finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* IdeleGroup K where
  toFun x :=
    (1,
      ⟨finitePlaceValue v x, by
        have hAway :
            ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
              w ≠ v := by
          rw [Filter.eventually_cofinite]
          simp
        filter_upwards [hAway] with w hw
        rw [finitePlaceValue_of_ne v w x hw]
        exact Subgroup.one_mem _⟩)
  map_one' := by
    apply Prod.ext
    · rfl
    · apply RestrictedProduct.ext
      intro w
      change finitePlaceValue v 1 w = (1 : (w.adicCompletion K)ˣ)
      by_cases hw : w = v
      · subst w
        simp
      · simp [finitePlaceValue_of_ne v w 1 hw]
  map_mul' x y := by
    apply Prod.ext
    · simp
    · apply RestrictedProduct.ext
      intro w
      change finitePlaceValue v (x * y) w =
        finitePlaceValue v x w * finitePlaceValue v y w
      by_cases hw : w = v
      · subst w
        simp
      · simp [finitePlaceValue_of_ne v w x hw,
          finitePlaceValue_of_ne v w y hw,
          finitePlaceValue_of_ne v w (x * y) hw]

@[simp]
theorem finitePlaceIdele_finiteComponent_same
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    IdeleGroup.finiteComponent v
        (finitePlaceIdele v x) = x :=
  finitePlaceValue_same v x

@[simp]
theorem finitePlaceIdele_finiteComponent_of_ne
    (v w : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (h : w ≠ v) :
    IdeleGroup.finiteComponent w
        (finitePlaceIdele v x) = 1 :=
  finitePlaceValue_of_ne v w x h

@[simp]
theorem finitePlaceIdele_infiniteComponent
    (v : HeightOneSpectrum (𝓞 K))
    (w : InfinitePlace K)
    (x : (v.adicCompletion K)ˣ) :
    IdeleGroup.infiniteComponent w
        (finitePlaceIdele v x) = 1 := by
  rfl

def finitePlaceIdeleClass
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* IdeleClassGroup K :=
  (QuotientGroup.mk'
    (IdeleGroup.principalSubgroup K)).comp
      (finitePlaceIdele v)

end IdeleGroup

namespace RelativeIdeleGroup

section Relative

variable
    {K : Type*} [Field K] [NumberField K]
    {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

def relativeInfinitePlaceValue
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ)
    (w : InfinitePlace K) :
    (w.Completion ⊗[K] L)ˣ :=
  if h : w = v then h.symm ▸ z else 1

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeInfinitePlaceValue_same
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    relativeInfinitePlaceValue (L := L) v z v = z := by
  simp [relativeInfinitePlaceValue]

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeInfinitePlaceValue_of_ne
    (v w : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ)
    (h : w ≠ v) :
    relativeInfinitePlaceValue (L := L) v z w = 1 := by
  simp [relativeInfinitePlaceValue, h]

noncomputable def relativeInfinitePlaceData
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeLocalIdeleData (K := K) (L := L) where
  infinite w := relativeInfinitePlaceValue (L := L) v z w
  finite _ := 1
  eventually_integral i := by
    have hBase :=
      (relativeIdeleToLocalData
        (K := K) (L := L)
        (1 : RelativeIdeleGroup K L)).eventually_integral i
    filter_upwards [hBase] with w hw
    have hOne :
        (relativeIdeleToLocalData
          (K := K) (L := L)
          (1 : RelativeIdeleGroup K L)).finite w = 1 := by
      change
        RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w
            (1 : RelativeIdeleGroup K L) = 1
      exact map_one _
    rw [hOne] at hw
    exact hw
  eventually_inverse_integral i := by
    have hBase :=
      (relativeIdeleToLocalData
        (K := K) (L := L)
        (1 : RelativeIdeleGroup K L)).eventually_inverse_integral i
    filter_upwards [hBase] with w hw
    have hOne :
        (relativeIdeleToLocalData
          (K := K) (L := L)
          (1 : RelativeIdeleGroup K L)).finite w = 1 := by
      change
        RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w
            (1 : RelativeIdeleGroup K L) = 1
      exact map_one _
    rw [hOne] at hw
    exact hw

def relativeInfinitePlaceIdele
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeIdeleGroup K L :=
  relativeIdeleOfLocalData
    (K := K) (L := L)
    (relativeInfinitePlaceData (K := K) (L := L) v z)

omit [NumberField L] in

@[simp]
theorem relativeInfinitePlaceIdele_infiniteComponent_same
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v
        (relativeInfinitePlaceIdele (K := K) (L := L) v z) =
      z := by
  rw [relativeInfinitePlaceIdele,
    relativeIdeleOfLocalData_infiniteComponent]
  exact relativeInfinitePlaceValue_same (L := L) v z

omit [NumberField L] in

@[simp]
theorem relativeInfinitePlaceIdele_infiniteComponent_of_ne
    (v w : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ)
    (h : w ≠ v) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeInfinitePlaceIdele (K := K) (L := L) v z) =
      1 := by
  rw [relativeInfinitePlaceIdele,
    relativeIdeleOfLocalData_infiniteComponent]
  exact relativeInfinitePlaceValue_of_ne (L := L) v w z h

omit [NumberField L] in

@[simp]
theorem relativeInfinitePlaceIdele_finiteComponent
    (v : InfinitePlace K)
    (w : HeightOneSpectrum (𝓞 K))
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeInfinitePlaceIdele (K := K) (L := L) v z) =
      1 := by
  rw [relativeInfinitePlaceIdele,
    relativeIdeleOfLocalData_finiteComponent]
  rfl

def relativeFinitePlaceValue
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletion K ⊗[K] L)ˣ :=
  if h : w = v then h.symm ▸ z else 1

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeFinitePlaceValue_same
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    relativeFinitePlaceValue (L := L) v z v = z := by
  simp [relativeFinitePlaceValue]

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeFinitePlaceValue_of_ne
    (v w : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ)
    (h : w ≠ v) :
    relativeFinitePlaceValue (L := L) v z w = 1 := by
  simp [relativeFinitePlaceValue, h]

noncomputable def relativeFinitePlaceData
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeLocalIdeleData (K := K) (L := L) where
  infinite _ := 1
  finite w := relativeFinitePlaceValue (L := L) v z w
  eventually_integral i := by
    have hBase :=
      (relativeIdeleToLocalData
        (K := K) (L := L)
        (1 : RelativeIdeleGroup K L)).eventually_integral i
    have hAway :
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          w ≠ v := by
      rw [Filter.eventually_cofinite]
      simp
    filter_upwards [hBase, hAway] with w hw hne
    have hOne :
        (relativeIdeleToLocalData
          (K := K) (L := L)
          (1 : RelativeIdeleGroup K L)).finite w = 1 := by
      change
        RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w
            (1 : RelativeIdeleGroup K L) = 1
      exact map_one _
    rw [hOne] at hw
    simpa [relativeFinitePlaceValue_of_ne
      (L := L) v w z hne] using hw
  eventually_inverse_integral i := by
    have hBase :=
      (relativeIdeleToLocalData
        (K := K) (L := L)
        (1 : RelativeIdeleGroup K L)).eventually_inverse_integral i
    have hAway :
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          w ≠ v := by
      rw [Filter.eventually_cofinite]
      simp
    filter_upwards [hBase, hAway] with w hw hne
    have hOne :
        (relativeIdeleToLocalData
          (K := K) (L := L)
          (1 : RelativeIdeleGroup K L)).finite w = 1 := by
      change
        RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w
            (1 : RelativeIdeleGroup K L) = 1
      exact map_one _
    rw [hOne] at hw
    simpa [relativeFinitePlaceValue_of_ne
      (L := L) v w z hne] using hw

def relativeFinitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeIdeleGroup K L :=
  relativeIdeleOfLocalData
    (K := K) (L := L)
    (relativeFinitePlaceData (K := K) (L := L) v z)

omit [NumberField L] in

@[simp]
theorem relativeFinitePlaceIdele_finiteComponent_same
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v
        (relativeFinitePlaceIdele (K := K) (L := L) v z) =
      z := by
  rw [relativeFinitePlaceIdele,
    relativeIdeleOfLocalData_finiteComponent]
  exact relativeFinitePlaceValue_same (L := L) v z

omit [NumberField L] in

@[simp]
theorem relativeFinitePlaceIdele_finiteComponent_of_ne
    (v w : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ)
    (h : w ≠ v) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeFinitePlaceIdele (K := K) (L := L) v z) =
      1 := by
  rw [relativeFinitePlaceIdele,
    relativeIdeleOfLocalData_finiteComponent]
  exact relativeFinitePlaceValue_of_ne (L := L) v w z h

omit [NumberField L] in

@[simp]
theorem relativeFinitePlaceIdele_infiniteComponent
    (v : HeightOneSpectrum (𝓞 K))
    (w : InfinitePlace K)
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeFinitePlaceIdele (K := K) (L := L) v z) =
      1 := by
  rw [relativeFinitePlaceIdele,
    relativeIdeleOfLocalData_infiniteComponent]
  rfl

end Relative

end RelativeIdeleGroup
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Core
section
open scoped Classical IsMulCommutative NNReal NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

theorem chosenFinitePlaceArtinMonoidHom_range
    (v : HeightOneSpectrum (𝓞 K)) :
    (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v).range =
      finitePlaceDecompositionGroup
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  let : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let : IsUltrametricDist vK.Completion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
        vK
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
          K v))
  let : Valued vK.Completion ℝ≥0 :=
    NormedField.toValued
  let vC : Valuation vK.Completion ℝ≥0 :=
    Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    ValuativeRel.ofValuation vC
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
      inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let eD :
      absoluteValueDecompositionGroup K w.1 ≃*
        (E ≃ₐ[vK.Completion] E) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let eK :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  have hsurjective :
      Function.Surjective
        (eD.symm.toMonoidHom.comp
          ((LocalClassFieldTheory.abelianLocalArtinMonoidHom
            vK.Completion E).comp
              eK.symm.toMonoidHom)) :=
    eD.symm.surjective.comp
      ((LocalClassFieldTheory.abelianLocalArtinMonoidHom_surjective
          vK.Completion E).comp
        eK.symm.surjective)
  change
    MonoidHom.range
        ((absoluteValueDecompositionGroup K w.1).subtype.comp
          (eD.symm.toMonoidHom.comp
            ((LocalClassFieldTheory.abelianLocalArtinMonoidHom
              vK.Completion E).comp
                eK.symm.toMonoidHom))) =
      absoluteValueDecompositionGroup K w.1
  rw [
    MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr hsurjective,
    ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

theorem chosenFinitePlaceArtinMonoidHom_ker
    (v : HeightOneSpectrum (𝓞 K)) :
    MonoidHom.ker
        (chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  let : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let : IsUltrametricDist vK.Completion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
        vK
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
          K v))
  let : Valued vK.Completion ℝ≥0 :=
    NormedField.toValued
  let vC : Valuation vK.Completion ℝ≥0 :=
    Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    ValuativeRel.ofValuation vC
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
      inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let eD :
      absoluteValueDecompositionGroup K w.1 ≃*
        (E ≃ₐ[vK.Completion] E) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let eK :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let localArtin :=
    LocalClassFieldTheory.abelianLocalArtinMonoidHom
      vK.Completion E
  change
    MonoidHom.ker
        ((absoluteValueDecompositionGroup K w.1).subtype.comp
          (eD.symm.toMonoidHom.comp
            (localArtin.comp eK.symm.toMonoidHom))) =
      (localNormSubgroup vK.Completion E).map
        eK.toMonoidHom
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    change
      (absoluteValueDecompositionGroup K w.1).subtype
          (eD.symm (localArtin (eK.symm x))) = 1 at hx
    have hxSubgroup :
        eD.symm (localArtin (eK.symm x)) = 1 := by
      apply Subtype.coe_injective
      exact hx
    have hxLocal :
        localArtin (eK.symm x) = 1 := by
      apply eD.symm.injective
      simpa only [map_one] using hxSubgroup
    have hxKer :
        eK.symm x ∈ MonoidHom.ker localArtin :=
      hxLocal
    have hxNorm :
        eK.symm x ∈ localNormSubgroup vK.Completion E := by
      rw [
        LocalClassFieldTheory.abelianLocalArtinMonoidHom_ker
      ] at hxKer
      exact hxKer
    exact
      ⟨eK.symm x, hxNorm, eK.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    have hyKer :
        y ∈ MonoidHom.ker localArtin := by
      rw [
        LocalClassFieldTheory.abelianLocalArtinMonoidHom_ker
      ]
      exact hy
    have hyArtin : localArtin y = 1 := hyKer
    change
      (absoluteValueDecompositionGroup K w.1).subtype
          (eD.symm (localArtin (eK.symm (eK y)))) = 1
    simp only [eK.symm_apply_apply, hyArtin, map_one]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedNormComparison
section
noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K L : Type)
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K)
    (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L]
  [Module.Finite 𝒪[K] 𝒪[L]]
  [IsUnramifiedValuedExtension K L]

theorem localNormSubgroup_le_unramifiedNormSubgroup :
    localNormSubgroup K L ≤
      unramifiedNormSubgroup K (Module.finrank K L) := by
  intro x hx
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hx
  apply (mem_unramifiedNormSubgroup_iff K (Module.finrank K L) _).2
  rw [valuationMap_apply]
  change (Module.finrank K L : Int) ∣
    v K (Additive.ofMul
      (LocalFieldTheory.normUnits K L y))
  rw [v_normUnits_eq_residue_finrank_mul_of_isGalois K L,
    unramifiedValuation_residue_finrank_eq_finrank K L]
  exact dvd_mul_right _ _

noncomputable def normQuotientToUnramifiedNormQuotient :
    NormQuotient K L →*
      Kˣ ⧸ unramifiedNormSubgroup K (Module.finrank K L) :=
  normQuotientLift
    (unramifiedNormClass K (Module.finrank K L))
    (by
      intro x hx
      rw [MonoidHom.mem_ker]
      exact (unramifiedNormClass_eq_one_iff_mem K (Module.finrank K L) x).2
        (localNormSubgroup_le_unramifiedNormSubgroup K L hx))

@[simp]
theorem normQuotientToUnramifiedNormQuotient_mk (x : Kˣ) :
    normQuotientToUnramifiedNormQuotient K L
        (normClass K L x) =
      unramifiedNormClass K (Module.finrank K L) x :=
  rfl

theorem normQuotientToUnramifiedNormQuotient_surjective :
    Function.Surjective
      (normQuotientToUnramifiedNormQuotient K L) :=
  normQuotientLift_surjective
    (unramifiedNormClass K (Module.finrank K L))
    (by
      intro x hx
      rw [MonoidHom.mem_ker]
      exact (unramifiedNormClass_eq_one_iff_mem K (Module.finrank K L) x).2
        (localNormSubgroup_le_unramifiedNormSubgroup K L hx))
    (unramifiedNormClass_surjective K (Module.finrank K L))

noncomputable def galoisGroupEquivAbelianizationOfUnramifiedValuation :
    Gal(L / K) ≃* Group.Abelianization (Gal(L / K)) := by
  letI : IsCyclic (Gal(L / K)) :=
    isCyclic_galoisGroup_of_unramifiedValuation K L
  letI : CommGroup (Gal(L / K)) :=
    IsCyclic.commGroup (α := Gal(L / K))
  exact Group.Abelianization.equivOfComm (H := Gal(L / K))

@[simp]
theorem galoisGroupEquivAbelianizationOfUnramifiedValuation_apply
    (σ : Gal(L / K)) :
    galoisGroupEquivAbelianizationOfUnramifiedValuation K L σ =
      Group.Abelianization.of σ :=
  rfl

noncomputable local instance unramifiedNormComparisonNormQuotientFinite :
    Finite (NormQuotient K L) :=
  Finite.of_equiv (Gal(L / K))
    ((galoisGroupEquivAbelianizationOfUnramifiedValuation K L).toEquiv.trans
      (abelianizationEquivNormQuotient K L).toEquiv)

private theorem normQuotient_card_eq_finrank :
    Nat.card (NormQuotient K L) = Module.finrank K L := by
  let : Finite (Group.Abelianization (Gal(L / K))) :=
    Finite.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
  calc
    Nat.card (NormQuotient K L) =
        Nat.card (Group.Abelianization (Gal(L / K))) :=
      Nat.card_congr (abelianizationEquivNormQuotient K L).symm.toEquiv
    _ = Nat.card (Gal(L / K)) :=
      (Nat.card_congr
        (galoisGroupEquivAbelianizationOfUnramifiedValuation K L).toEquiv).symm
    _ = Module.finrank K L :=
      galoisGroup_card_eq_finrank_of_unramifiedValuation K L

theorem normQuotientToUnramifiedNormQuotient_injective :
    Function.Injective
      (normQuotientToUnramifiedNormQuotient K L) := by
  let : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  let : Finite (NormQuotient K L) :=
    Finite.of_equiv (Gal(L / K))
      ((galoisGroupEquivAbelianizationOfUnramifiedValuation K L).trans
        (abelianizationEquivNormQuotient K L)).toEquiv
  have hcard :
      Nat.card (NormQuotient K L) =
        Nat.card
          (Kˣ ⧸ unramifiedNormSubgroup K (Module.finrank K L)) := by
    rw [normQuotient_card_eq_finrank K L]
    exact
      (unramifiedNormQuotient_card_eq_degree
        K (Module.finrank K L)).symm
  have hbij : Function.Bijective
      (normQuotientToUnramifiedNormQuotient K L) :=
    (Nat.bijective_iff_surjective_and_card
      (normQuotientToUnramifiedNormQuotient K L)).2
        ⟨normQuotientToUnramifiedNormQuotient_surjective K L,
          hcard⟩
  exact hbij.1

theorem normSubgroup_eq_unramifiedNormSubgroup_of_isIntegralClosure :
    localNormSubgroup K L =
      unramifiedNormSubgroup K (Module.finrank K L) := by
  apply le_antisymm
  · exact localNormSubgroup_le_unramifiedNormSubgroup K L
  · intro x hx
    apply (normClass_eq_one_iff_mem K L x).1
    apply normQuotientToUnramifiedNormQuotient_injective K L
    rw [map_one]
    rw [normQuotientToUnramifiedNormQuotient_mk]
    exact (unramifiedNormClass_eq_one_iff_mem K (Module.finrank K L) x).2 hx

noncomputable def normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure :
    NormQuotient K L ≃*
      Multiplicative (ZMod (Module.finrank K L)) :=
  (normQuotientEquivOfSubgroupEq K L
    (unramifiedNormSubgroup K (Module.finrank K L))
    (normSubgroup_eq_unramifiedNormSubgroup_of_isIntegralClosure K L)).trans
    (unramifiedNormQuotientEquivZMod K (Module.finrank K L))

@[simp]
theorem normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk
    (x : Kˣ) :
    normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L
        (normClass K L x) =
      valuationModDegreeMulHom K (Module.finrank K L) x := by
  rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure,
    MulEquiv.trans_apply, normQuotientEquivOfSubgroupEq_normClass,
    unramifiedNormQuotientEquivZMod_mk]

end LocalClassFieldTheory
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.TowerInvariants
section
noncomputable section

namespace HilbertRamification
namespace Dedekind

variable {A B C : Type*}
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C]
variable [IsScalarTower A B C]

theorem ramificationIdx_tower
    [IsDedekindDomain B] [IsDedekindDomain C]
    {p : Ideal A} {P : Ideal B} {Q : Ideal C}
    [P.IsPrime] [Q.IsPrime]
    (hP : Ideal.map (algebraMap B C) P ≠ ⊥)
    (hp : Ideal.map (algebraMap A C) p ≠ ⊥)
    (hPQ : Ideal.map (algebraMap B C) P ≤ Q) :
    Ideal.ramificationIdx' p Q =
      Ideal.ramificationIdx' p P *
        Ideal.ramificationIdx' P Q := by
  exact Ideal.ramificationIdx'_algebra_tower hP hp hPQ

theorem dedekindTower_inertiaDeg_tower
    (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsMaximal] [P.LiesOver p]
    (Q : Ideal C) [Q.LiesOver P] :
    Q.inertiaDeg A =
      P.inertiaDeg A * Q.inertiaDeg B := by
  exact Ideal.inertiaDeg_tower (R := A) P Q

theorem dedekindTower_tower_invariants_of_top_product
    {e f eBase fBase eTop fTop : ℕ}
    (heTop : eTop ≠ 0) (hfTop : fTop ≠ 0)
    (he : e = eBase * eTop)
    (hf : f = fBase * fTop)
    (hprod : eTop * fTop = e * f) :
    eBase = 1 ∧ fBase = 1 ∧ eTop = e ∧ fTop = f := by
  have htop_pos : 0 < eTop * fTop :=
    Nat.mul_pos (Nat.pos_of_ne_zero heTop) (Nat.pos_of_ne_zero hfTop)
  have hmain : eBase * fBase = 1 := by
    apply Nat.mul_right_cancel htop_pos
    calc
      (eBase * fBase) * (eTop * fTop)
          = (eBase * eTop) * (fBase * fTop) := by ac_rfl
      _ = e * f := by rw [← he, ← hf]
      _ = eTop * fTop := hprod.symm
      _ = 1 * (eTop * fTop) := by simp
  have heBase : eBase = 1 :=
    Nat.eq_one_of_mul_eq_one_right hmain
  have hfBase : fBase = 1 :=
    Nat.eq_one_of_mul_eq_one_left hmain
  refine ⟨heBase, hfBase, ?_, ?_⟩
  · rw [he, heBase, one_mul]
  · rw [hf, hfBase, one_mul]

theorem dedekindTower_ideal_tower_invariants_of_top_product
    [IsDedekindDomain B] [IsDedekindDomain C] [Module.Finite B C]
    {p : Ideal A} [p.IsMaximal]
    {P : Ideal B} [P.IsPrime] [P.IsMaximal] [P.LiesOver p]
    {Q : Ideal C} [Q.IsPrime] [Q.LiesOver P]
    (hP : Ideal.map (algebraMap B C) P ≠ ⊥)
    (hp : Ideal.map (algebraMap A C) p ≠ ⊥)
    (hPQ : Ideal.map (algebraMap B C) P ≤ Q)
    (hprod :
      Ideal.ramificationIdx' P Q * Q.inertiaDeg B =
        Ideal.ramificationIdx' p Q * Q.inertiaDeg A) :
    Ideal.ramificationIdx' p P = 1 ∧
      P.inertiaDeg A = 1 ∧
      Ideal.ramificationIdx' P Q =
        Ideal.ramificationIdx' p Q ∧
      Q.inertiaDeg B = Q.inertiaDeg A := by
  have heTop :
      Ideal.ramificationIdx' P Q ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (p := P) (P := Q) hP inferInstance hPQ
  exact
    dedekindTower_tower_invariants_of_top_product
      heTop (Q.inertiaDeg_pos B).ne'
      (ramificationIdx_tower
        (A := A) (B := B) (C := C) hP hp hPQ)
      (dedekindTower_inertiaDeg_tower
        (A := A) (B := B) (C := C) p P Q)
      hprod

theorem dedekindRamification_tower_middle_invariants_of_top_invariants
    {e f eBase fBase eTop fTop : ℕ}
    (heTop : eTop ≠ 0)
    (he : e = eBase * eTop)
    (hf : f = fBase * fTop)
    (heTop_eq : eTop = e)
    (hfTop_eq : fTop = 1) :
    eBase = 1 ∧ fBase = f := by
  have heBase : eBase = 1 := by
    apply Eq.symm
    apply Nat.mul_right_cancel (Nat.pos_of_ne_zero heTop)
    calc
      1 * eTop = eTop := one_mul eTop
      _ = e := heTop_eq
      _ = eBase * eTop := he
  have hfBase : fBase = f := by
    rw [hf, hfTop_eq, mul_one]
  exact ⟨heBase, hfBase⟩

theorem dedekindRamification_ideal_tower_middle_invariants_of_top_invariants
    [IsDedekindDomain B] [IsDedekindDomain C]
    {p : Ideal A} [p.IsMaximal]
    {P : Ideal B} [P.IsPrime] [P.IsMaximal] [P.LiesOver p]
    {Q : Ideal C} [Q.IsPrime] [Q.LiesOver P]
    (hP : Ideal.map (algebraMap B C) P ≠ ⊥)
    (hp : Ideal.map (algebraMap A C) p ≠ ⊥)
    (hPQ : Ideal.map (algebraMap B C) P ≤ Q)
    (heTop :
      Ideal.ramificationIdx' P Q =
        Ideal.ramificationIdx' p Q)
    (hfTop : Q.inertiaDeg B = 1) :
    Ideal.ramificationIdx' p P = 1 ∧
      P.inertiaDeg A = Q.inertiaDeg A := by
  have heTop_ne :
      Ideal.ramificationIdx' P Q ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (p := P) (P := Q) hP inferInstance hPQ
  exact
    dedekindRamification_tower_middle_invariants_of_top_invariants
      heTop_ne
      (ramificationIdx_tower
        (A := A) (B := B) (C := C) hP hp hPQ)
      (dedekindTower_inertiaDeg_tower
        (A := A) (B := B) (C := C) p P Q)
      heTop hfTop

end Dedekind
end HilbertRamification
end
end

