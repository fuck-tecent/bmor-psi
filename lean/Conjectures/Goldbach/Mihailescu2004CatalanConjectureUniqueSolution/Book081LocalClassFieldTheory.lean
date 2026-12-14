import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book074Kummer
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book076AlgebraicNumberTheory

-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.AmbientPrimeNormTransport
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

theorem exists_valuationOne_unit_of_ringEquiv
    (L M : Type)
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    (phi : L ≃+* M)
    (hmem : ∀ x : L,
      x ∈ (ValuativeRel.valuation L).valuationSubring ↔
        phi x ∈ (ValuativeRel.valuation M).valuationSubring) :
    ∃ p : Lˣ,
      IsNonarchimedeanLocalField.valuationMap L
          (Additive.ofMul p) = 1 ∧
        IsNonarchimedeanLocalField.valuationMap M
          (Additive.ofMul
            (Units.mapEquiv phi.toMulEquiv p)) = 1 := by
  let r : 𝒪[L] ≃+* 𝒪[M] := {
    toFun := fun x =>
      ⟨phi (x : L), (hmem (x : L)).1 x.property⟩
    invFun := fun y =>
      ⟨phi.symm (y : M), (hmem (phi.symm (y : M))).2 (by
        rw [phi.apply_symm_apply]
        exact y.property)⟩
    left_inv := fun x => by
      ext
      simp
    right_inv := fun y => by
      ext
      simp
    map_mul' := fun x y => by
      ext
      simp
    map_add' := fun x y => by
      ext
      simp }
  let piOL : 𝒪[L] :=
    chosenIntegerRingUniformizer L
  have hpiOL : Irreducible piOL :=
    chosenIntegerRingUniformizer_irreducible L
  let piOM : 𝒪[M] := r piOL
  have hpiOM : Irreducible piOM :=
    (MulEquiv.irreducible_iff r.toMulEquiv).2 hpiOL
  let uL : Lˣ :=
    integerRingUniformizerFieldUnit L
  let uM : Mˣ :=
    Units.mapEquiv phi.toMulEquiv uL
  let pL : Lˣ := uL⁻¹
  let pM : Mˣ :=
    Units.mapEquiv phi.toMulEquiv pL
  have huL :
      (uL : L) = ((piOL : 𝒪[L]) : L) := rfl
  have huM :
      (uM : M) = ((piOM : 𝒪[M]) : M) := rfl
  have hpM : pM = uM⁻¹ := by
    simp [pM, pL, uM]
  have hpLvalue :
      IsNonarchimedeanLocalField.valuationMap L
        (Additive.ofMul pL) = 1 := by
    exact
      v_integerRingIrreducibleFieldUnit_inv
        L piOL hpiOL uL huL
  have hpMvalue :
      IsNonarchimedeanLocalField.valuationMap M
        (Additive.ofMul pM) = 1 := by
    rw [hpM]
    exact
      v_integerRingIrreducibleFieldUnit_inv
        M piOM hpiOM uM huM
  exact ⟨pL, hpLvalue, hpMvalue⟩

noncomputable def chosenValuationOneUnitOfRingEquiv
    (L M : Type)
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    (phi : L ≃+* M)
    (hmem : ∀ x : L,
      x ∈ (ValuativeRel.valuation L).valuationSubring ↔
        phi x ∈ (ValuativeRel.valuation M).valuationSubring) :
    Lˣ :=
  Classical.choose
    (exists_valuationOne_unit_of_ringEquiv L M phi hmem)

theorem chosenValuationOneUnitOfRingEquiv_source
    (L M : Type)
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    (phi : L ≃+* M)
    (hmem : ∀ x : L,
      x ∈ (ValuativeRel.valuation L).valuationSubring ↔
        phi x ∈ (ValuativeRel.valuation M).valuationSubring) :
    IsNonarchimedeanLocalField.valuationMap L
        (Additive.ofMul
          (chosenValuationOneUnitOfRingEquiv L M phi hmem)) = 1 :=
  (Classical.choose_spec
    (exists_valuationOne_unit_of_ringEquiv L M phi hmem)).1

theorem chosenValuationOneUnitOfRingEquiv_target
    (L M : Type)
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    (phi : L ≃+* M)
    (hmem : ∀ x : L,
      x ∈ (ValuativeRel.valuation L).valuationSubring ↔
        phi x ∈ (ValuativeRel.valuation M).valuationSubring) :
    IsNonarchimedeanLocalField.valuationMap M
        (Additive.ofMul
          (Units.mapEquiv phi.toMulEquiv
            (chosenValuationOneUnitOfRingEquiv L M phi hmem))) = 1 :=
  (Classical.choose_spec
    (exists_valuationOne_unit_of_ringEquiv L M phi hmem)).2

theorem valuationSubring_mem_iff_of_separableClosureRingEquiv
    (F K L M : Type)
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Valuation.HasExtension
      (ValuativeRel.valuation F) (ValuativeRel.valuation L)]
    [Field M] [ValuativeRel M] [Algebra K M]
    [FiniteDimensional K M] [Algebra.IsSeparable K M]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation M)]
    (jL : L →ₐ[F] SeparableClosure F)
    (jM : M →ₐ[K] SeparableClosure K)
    (psi : SeparableClosure F ≃+* SeparableClosure K)
    (hpsi :
      localSeparableValuationSubring F =
        (localSeparableValuationSubring K).comap psi.toRingHom)
    (phi : L ≃+* M)
    (hphi : ∀ x : L, jM (phi x) = psi (jL x))
    (x : L) :
    x ∈ (ValuativeRel.valuation L).valuationSubring ↔
      phi x ∈ (ValuativeRel.valuation M).valuationSubring := by
  have hsourceRing :
      (localSeparableValuationSubring F).comap jL.toRingHom =
        (ValuativeRel.valuation L).valuationSubring :=
    localSeparableValuationSubring_comap_embedding F L jL
  have htargetRing :
      (localSeparableValuationSubring K).comap jM.toRingHom =
        (ValuativeRel.valuation M).valuationSubring :=
    localSeparableValuationSubring_comap_embedding K M jM
  rw [← hsourceRing, ← htargetRing]
  change
    jL x ∈ localSeparableValuationSubring F ↔
      jM (phi x) ∈ localSeparableValuationSubring K
  rw [hphi x, hpsi]
  rfl

theorem normUnits_mapEquiv
    (F E F₀ E₀ : Type)
    [Field F] [Field E] [Field F₀] [Field E₀]
    [Algebra F E] [Algebra F₀ E₀]
    (phiF : F ≃+* F₀) (phiE : E ≃+* E₀)
    (hcomm :
      RingHom.comp (algebraMap F₀ E₀) phiF.toRingHom =
        RingHom.comp phiE.toRingHom (algebraMap F E))
    (y : Eˣ) :
    normUnits F₀ E₀ (Units.mapEquiv phiE.toMulEquiv y) =
      Units.mapEquiv phiF.toMulEquiv (normUnits F E y) := by
  apply Units.ext
  change
    Algebra.norm F₀ (phiE (y : E)) =
      phiF (Algebra.norm F (y : E))
  have hnorm :=
    Algebra.norm_eq_of_equiv_equiv
      phiF phiE hcomm (y : E)
  apply phiF.symm.injective
  rw [phiF.symm_apply_apply]
  exact hnorm.symm

theorem normClass_mapEquiv
    (F E F₀ E₀ : Type)
    [Field F] [Field E] [Field F₀] [Field E₀]
    [Algebra F E] [Algebra F₀ E₀]
    (phiF : F ≃+* F₀) (phiE : E ≃+* E₀)
    (hcomm :
      RingHom.comp (algebraMap F₀ E₀) phiF.toRingHom =
        RingHom.comp phiE.toRingHom (algebraMap F E))
    (a x : Fˣ)
    (h : normClass F E a = normClass F E x) :
    normClass F₀ E₀ (Units.mapEquiv phiF.toMulEquiv a) =
      normClass F₀ E₀
        (Units.mapEquiv phiF.toMulEquiv x) := by
  rw [normClass_eq_iff_exists_norm_div] at h ⊢
  rcases h with ⟨y, hy⟩
  refine ⟨Units.mapEquiv phiE.toMulEquiv y, ?_⟩
  have hnorm :=
    normUnits_mapEquiv F E F₀ E₀ phiF phiE hcomm y
  rw [← map_div, hy]
  exact hnorm.symm

theorem
    localHenselianValuation_isPrimeElement_abstractFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K)) :
    let L :=
      abstractFixedField K (SeparableClosure K) H.field
    letI : FiniteDimensional K L :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    letI : ValuativeRel L :=
      finiteExtensionSpectralValuativeRel K L
    letI : IsNonarchimedeanLocalField L :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K L
    ∀ p : Lˣ,
      IsNonarchimedeanLocalField.valuationMap L
          (Additive.ofMul p) = 1 →
        (localHenselianValuation K).IsPrimeElement H
          (abstractFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) H.field
              (Additive.ofMul p)) := by
  dsimp only
  intro p hp
  change (localHenselianValuation K).valuationAt H
      (abstractFixedFieldUnitsEquivGaloisFixed K (SeparableClosure K) H.field
        (Additive.ofMul p)) =
    (localHenselianValuation K).oneValue
  apply Subtype.ext
  change
    ((((localHenselianValuation K).valuationAt H
      (abstractFixedFieldUnitsEquivGaloisFixed
        K (SeparableClosure K) H.field (Additive.ofMul p)) :
      (localHenselianValuation K).valueGroup) : ZHat)) = 1
  rw [localHenselianValuation_valuationAt_abstractFixedField K H p]
  rw [hp]
  simp

theorem
    relativeNorm_intrinsicAbstractBase_abstractFixedFieldUnit
    (F : Type) [Field F]
    (S : ClosedSubgroup Gal(SeparableClosure F / F))
    (hSB : S.toSubgroup ≤ (intrinsicAbstractBase F).toSubgroup)
    [Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup (intrinsicAbstractBase F) S hSB)]
    [FiniteDimensional F
      (abstractFixedField F (SeparableClosure F) S)]
    (p : (abstractFixedField F (SeparableClosure F) S)ˣ) :
    relativeNorm (intrinsicAbsoluteUnits F)
        (intrinsicAbstractBase F) S hSB
        (abstractFixedFieldUnitsEquivGaloisFixed
          F (SeparableClosure F) S (Additive.ofMul p)) =
      baseUnitsEquivGaloisAmbientFixed F (SeparableClosure F)
        (Additive.ofMul
          (normUnits F
            (abstractFixedField F (SeparableClosure F) S) p)) := by
  let L :=
    abstractFixedField F (SeparableClosure F) S
  let S' :=
    closedFixingSubgroup F (SeparableClosure F) L
  let hS'B : S'.toSubgroup ≤
      (intrinsicAbstractBase F).toSubgroup :=
    fixingSubgroupLeBase F (SeparableClosure F) L
  have hS'S : S' = S := by
    exact closedFixingSubgroup_abstractFixedField_eq
      F (SeparableClosure F) S
  let pi' : ambientFixedAddSubgroup
      (intrinsicAbsoluteUnits F) S' :=
    intermediateFieldUnitsEquivGaloisFixed
      F (SeparableClosure F) L (Additive.ofMul p)
  let pi : ambientFixedAddSubgroup
      (intrinsicAbsoluteUnits F) S :=
    abstractFixedFieldUnitsEquivGaloisFixed
      F (SeparableClosure F) S (Additive.ofMul p)
  let _hS'Finite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) S' hS'B) :=
    inferInstance
  have hpiCoe : pi'.1 = pi.1 := by
    rfl
  have htransportCoe :=
    relativeNorm_coe_eq_of_closedSubgroup_eq
      (intrinsicAbsoluteUnits F)
      (intrinsicAbstractBase F) (intrinsicAbstractBase F)
      S' S hS'B hSB rfl hS'S pi' pi hpiCoe
  have htransport :
      relativeNorm (intrinsicAbsoluteUnits F)
          (intrinsicAbstractBase F) S' hS'B pi' =
        relativeNorm (intrinsicAbsoluteUnits F)
          (intrinsicAbstractBase F) S hSB pi := by
    apply Subtype.ext
    exact htransportCoe
  have hnorm :=
    relativeNorm_intermediateFieldUnit_of_isSeparable
      F (SeparableClosure F) L p
  change
    relativeNorm (intrinsicAbsoluteUnits F)
        (intrinsicAbstractBase F) S' hS'B pi' =
      baseUnitsEquivGaloisAmbientFixed F (SeparableClosure F)
        (Additive.ofMul (normUnits F L p)) at hnorm
  exact htransport.symm.trans hnorm

theorem
    relativeNorm_preimage_abstractRelativeFixedFieldUnit
    (K : Type) [Field K]
    (H L : ClosedSubgroup Gal(SeparableClosure K / K))
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    [Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    [Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H (le_baseField H))]
    (p : (abstractRelativeFixedField
      K (SeparableClosure K) hLH)ˣ)
    (x : (abstractFixedField K (SeparableClosure K) H)ˣ)
    (hnorm :
      normUnits
          (abstractFixedField K (SeparableClosure K) H)
          (abstractRelativeFixedField K (SeparableClosure K) hLH)
          p =
        x) :
    Additive.toMul
        ((abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) H).symm
          (relativeNorm
            (galoisAmbientUnitsRep K (SeparableClosure K))
            H L hLH
            (abstractRelativeFixedFieldUnitsEquivGaloisFixed
              K (SeparableClosure K) H L hLH
                (Additive.ofMul p)))) =
      x := by
  have hrelative :
      relativeNorm
          (galoisAmbientUnitsRep K (SeparableClosure K))
          H L hLH
          (abstractRelativeFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) H L hLH
              (Additive.ofMul p)) =
        abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) H
            (Additive.ofMul x) := by
    rw [relativeNorm_abstractFixedFieldUnit_eq_normUnits]
    rw [hnorm]
  apply Additive.ofMul.injective
  change
    (abstractFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H).symm
        (relativeNorm
          (galoisAmbientUnitsRep K (SeparableClosure K))
          H L hLH
          (abstractRelativeFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) H L hLH
              (Additive.ofMul p))) =
      Additive.ofMul x
  rw [hrelative,
    (abstractFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H).symm_apply_apply]

theorem
    abstractFixedFieldNormResidueSymbol_eq_of_primeNorm
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup
      Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal :
      (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸
        extensionSubgroup H.field J hJH)]
    (sigma :
      (localResidueDatum K).FrobeniusElements
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH) :
    let S :=
      (localResidueDatum K).frobeniusFixedField
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH sigma
    let hSH :=
      (localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH sigma
    let hSabsolute :=
      (localResidueDatum K).frobeniusFixedField_absoluteFinite
        H J hJH sigma
    ∀ (p : (abstractRelativeFixedField
        K (SeparableClosure K) hSH)ˣ)
      (x : (abstractFixedField
        K (SeparableClosure K) H.field)ˣ),
      (localHenselianValuation K).IsPrimeElement
          ⟨S, hSabsolute⟩
          (abstractRelativeFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) H.field S hSH
              (Additive.ofMul p)) →
      normUnits
          (abstractFixedField K (SeparableClosure K) H.field)
          (abstractRelativeFixedField K (SeparableClosure K) hSH)
          p =
        x →
      abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H.field J hJH (Additive.ofMul x) =
        Additive.ofMul
          ((abstractExtensionQuotientEquivGaloisGroup
            K (SeparableClosure K) H.field J hJH hJnormal
            ).abelianizationCongr
            (Group.Abelianization.of
              ((localResidueDatum K).frobeniusRestriction
                (H.toFiniteResidueAbstractField (localResidueDatum K))
                J hJH sigma))) := by
  dsimp only
  intro p x hprime hnorm
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H.field (le_baseField H.field)) :=
    H.finite
  let S :=
    (localResidueDatum K).frobeniusFixedField
      (H.toFiniteResidueAbstractField (localResidueDatum K))
      J hJH sigma
  let hSH :=
    (localResidueDatum K).frobeniusFixedField_le
      (H.toFiniteResidueAbstractField (localResidueDatum K))
      J hJH sigma
  let hSabsolute :=
    (localResidueDatum K).frobeniusFixedField_absoluteFinite
      H J hJH sigma
  let hSfinite : Finite
      (H.field.toSubgroup ⧸
        extensionSubgroup H.field S hSH) :=
    (localResidueDatum K).frobeniusFixedField_finite
      (H.toFiniteResidueAbstractField (localResidueDatum K))
      J hJH sigma
  let SigmaS : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨S, hSabsolute⟩
  let pi : ambientFixedAddSubgroup
      (galoisAmbientUnitsRep K (SeparableClosure K)) S :=
    abstractRelativeFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H.field S hSH
        (Additive.ofMul p)
  let qAmbient :=
    (localResidueDatum K).frobeniusRestriction
      (H.toFiniteResidueAbstractField (localResidueDatum K))
      J hJH sigma
  let qH :=
    abstractExtensionQuotientEquivGaloisGroup
      K (SeparableClosure K) H.field J hJH hJnormal
  have hx :
      Additive.toMul
          ((abstractFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) H.field).symm
            (relativeNorm
              (galoisAmbientUnitsRep K (SeparableClosure K))
              H.field S hSH pi)) =
        x := by
    exact
      relativeNorm_preimage_abstractRelativeFixedFieldUnit
        K H.field S hSH p x hnorm
  have hsymbol :=
    abstractFixedFieldNormResidueSymbol_apply_primeNorm
      K (SeparableClosure K)
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      H.field J hJH qAmbient sigma rfl pi hprime
  change
    abstractFixedFieldNormResidueSymbol
        K (SeparableClosure K)
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K)
        H.field J hJH
        (Additive.ofMul
          (Additive.toMul
            ((abstractFixedFieldUnitsEquivGaloisFixed
              K (SeparableClosure K) H.field).symm
              (relativeNorm
                (galoisAmbientUnitsRep K (SeparableClosure K))
                H.field S hSH pi)))) =
      Additive.ofMul
        (qH.abelianizationCongr
          (Group.Abelianization.of qAmbient)) at hsymbol
  rw [hx] at hsymbol
  exact hsymbol

theorem
    abstractFixedFieldNormResidueSymbol_eq_of_transportedValuationOneUnit
    (K F L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup
      Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal :
      (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸
        extensionSubgroup H.field J hJH)]
    (sigma :
      (localResidueDatum K).FrobeniusElements
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH) :
    let S :=
      (localResidueDatum K).frobeniusFixedField
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH sigma
    let hSH :=
      (localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH sigma
    let hSabsolute :=
      (localResidueDatum K).frobeniusFixedField_absoluteFinite
        H J hJH sigma
    let LH :=
      abstractRelativeFixedField K (SeparableClosure K) hSH
    let F₀ :=
      abstractFixedField K (SeparableClosure K) H.field
    ∀ [_hLHNorm : NontriviallyNormedField LH]
      [_hLHVal : ValuativeRel LH]
      [_hLHLocal : IsNonarchimedeanLocalField LH]
      [_hF₀LHFinite : FiniteDimensional F₀ LH]
      (phiF : F ≃+* F₀) (phi : L ≃+* LH)
      (_hcomm :
        RingHom.comp (algebraMap F₀ LH) phiF.toRingHom =
          RingHom.comp phi.toRingHom (algebraMap F L))
      (hmem : ∀ y : L,
        y ∈ (ValuativeRel.valuation L).valuationSubring ↔
          phi y ∈ (ValuativeRel.valuation LH).valuationSubring)
      (_hprime :
        (localHenselianValuation K).IsPrimeElement
          ⟨S, hSabsolute⟩
          (abstractRelativeFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) H.field S hSH
              (Additive.ofMul
                (Units.mapEquiv phi.toMulEquiv
                  (chosenValuationOneUnitOfRingEquiv
                    L LH phi hmem))))),
      abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H.field J hJH
          (Additive.ofMul
            (Units.mapEquiv phiF.toMulEquiv
              (normUnits F L
                (chosenValuationOneUnitOfRingEquiv
                  L LH phi hmem)))) =
        Additive.ofMul
          ((abstractExtensionQuotientEquivGaloisGroup
            K (SeparableClosure K) H.field J hJH hJnormal
            ).abelianizationCongr
            (Group.Abelianization.of
              ((localResidueDatum K).frobeniusRestriction
                (H.toFiniteResidueAbstractField (localResidueDatum K))
                J hJH sigma))) := by
  dsimp only
  intro _hLHNorm _hLHVal _hLHLocal _hF₀LHFinite
    phiF phi hcomm hmem hprime
  let S :=
    (localResidueDatum K).frobeniusFixedField
      (H.toFiniteResidueAbstractField (localResidueDatum K))
      J hJH sigma
  let hSH :=
    (localResidueDatum K).frobeniusFixedField_le
      (H.toFiniteResidueAbstractField (localResidueDatum K))
      J hJH sigma
  let hSabsolute :=
    (localResidueDatum K).frobeniusFixedField_absoluteFinite
      H J hJH sigma
  let LH :=
    abstractRelativeFixedField K (SeparableClosure K) hSH
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H.field
  let pF :=
    chosenValuationOneUnitOfRingEquiv L
      (abstractRelativeFixedField K (SeparableClosure K)
        ((localResidueDatum K).frobeniusFixedField_le
          (H.toFiniteResidueAbstractField (localResidueDatum K))
          J hJH sigma))
      phi hmem
  let pH :=
    Units.mapEquiv phi.toMulEquiv pF
  let SigmaH : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨(localResidueDatum K).frobeniusFixedField
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH sigma,
      (localResidueDatum K).frobeniusFixedField_absoluteFinite
        H J hJH sigma⟩
  let piH :=
    abstractRelativeFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H.field SigmaH.field
        ((localResidueDatum K).frobeniusFixedField_le
          (H.toFiniteResidueAbstractField (localResidueDatum K))
          J hJH sigma)
        (Additive.ofMul pH)
  let xPrime0 :=
    Units.mapEquiv phiF.toMulEquiv (normUnits F L pF)
  have hphiNorm :
      normUnits
          (abstractFixedField K (SeparableClosure K) H.field)
          (abstractRelativeFixedField K (SeparableClosure K)
            ((localResidueDatum K).frobeniusFixedField_le
              (H.toFiniteResidueAbstractField (localResidueDatum K))
              J hJH sigma))
          pH =
        xPrime0 := by
    exact
      normUnits_mapEquiv F L
        (abstractFixedField K (SeparableClosure K) H.field)
        (abstractRelativeFixedField K (SeparableClosure K)
          ((localResidueDatum K).frobeniusFixedField_le
            (H.toFiniteResidueAbstractField (localResidueDatum K))
            J hJH sigma))
        phiF phi hcomm pF
  exact
    abstractFixedFieldNormResidueSymbol_eq_of_primeNorm
      K H J hJH sigma pH xPrime0 hprime hphiNorm

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.AmbientNormResidue
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel
open scoped IsMulCommutative

abbrev ambientEmbeddedSeparableClosureEquiv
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
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :=
  @AlgEquiv F (SeparableClosure F) (SeparableClosure K)
    _ _ _
    (separableClosure F (AlgebraicClosure F)).algebra
    (j.comp (IsScalarTower.toAlgHom K F E)).toRingHom.toAlgebra

structure AmbientEmbeddedFixedFieldPresentation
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
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) where

  baseEmbedding : F →ₐ[K] SeparableClosure K

  base : FiniteAbstractField Gal(SeparableClosure K / K)

  extension : FiniteGaloisSubextension base.field

  baseEmbedding_eq :
    baseEmbedding = j.comp (IsScalarTower.toAlgHom K F E)

  base_field_eq :
    base.field =
      closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange baseEmbedding)

  extension_field_eq :
    extension.field =
      closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange j)

  baseEquiv :
    F ≃ₐ[K] abstractFixedField K (SeparableClosure K) base.field

  baseEquiv_apply (x : F) :
    ((baseEquiv x :
      abstractFixedField K (SeparableClosure K) base.field) :
        SeparableClosure K) =
      baseEmbedding x

  quotientEquiv : extension.extensionQuotient ≃* Gal(E / F)

  quotientEquiv_mk_apply
      (sigma : base.field.toSubgroup) (x : E) :
    j (quotientEquiv (extension.extensionQuotientMk sigma) x) =
      sigma.1 (j x)

namespace AmbientEmbeddedFixedFieldPresentation

noncomputable def fixedFieldQuotientEquiv
    {K F E : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsGalois F E]
    {j : E →ₐ[K] SeparableClosure K}
    (P : AmbientEmbeddedFixedFieldPresentation K F E j) :
    P.extension.extensionQuotient ≃*
      Gal(abstractRelativeFixedField K (SeparableClosure K)
        P.extension.below /
        abstractFixedField K (SeparableClosure K) P.base.field) :=
  P.extension.extensionQuotientMulEquiv.trans
    (abstractExtensionQuotientEquivGaloisGroup
      K (SeparableClosure K) P.base.field P.extension.field
      P.extension.below P.extension.normal)

noncomputable def abelianizedTransport
    {K F E : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsGalois F E]
    {j : E →ₐ[K] SeparableClosure K}
    (P : AmbientEmbeddedFixedFieldPresentation K F E j) :
    Additive
      (Group.Abelianization
        Gal(abstractRelativeFixedField K (SeparableClosure K)
          P.extension.below /
          abstractFixedField K (SeparableClosure K) P.base.field)) ≃+
      Additive (Group.Abelianization Gal(E / F)) :=
  (P.fixedFieldQuotientEquiv.abelianizationCongr.toAdditive.symm).trans
    P.quotientEquiv.abelianizationCongr.toAdditive

noncomputable def normResidueAbelianElement
    {K F E : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsGalois F E]
    {j : E →ₐ[K] SeparableClosure K}
    (P : AmbientEmbeddedFixedFieldPresentation K F E j)
    (a : Fˣ) : Group.Abelianization Gal(E / F) := by
  letI : (extensionSubgroup
      P.base.field P.extension.field P.extension.below).Normal :=
    P.extension.normal
  letI : Finite
      (P.base.field.toSubgroup ⧸
        extensionSubgroup P.base.field P.extension.field
          P.extension.below) :=
    P.extension.finite
  letI : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          P.base.field (le_baseField P.base.field)) :=
    P.base.finite
  exact
    Additive.toMul
      (P.abelianizedTransport
        (abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          P.base.field P.extension.field P.extension.below
          (Additive.ofMul
            (Units.mapEquiv P.baseEquiv.toMulEquiv a))))

theorem normResidueAbelianElement_apply
    {K F E : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsGalois F E]
    {j : E →ₐ[K] SeparableClosure K}
    (P : AmbientEmbeddedFixedFieldPresentation K F E j)
    (a : Fˣ) :
    letI : (extensionSubgroup
        P.base.field P.extension.field P.extension.below).Normal :=
      P.extension.normal
    letI : Finite
        (P.base.field.toSubgroup ⧸
          extensionSubgroup P.base.field P.extension.field
            P.extension.below) :=
      P.extension.finite
    letI : Finite
        ((baseField
          Gal(SeparableClosure K / K)).toSubgroup ⧸
          extensionSubgroup
            (baseField Gal(SeparableClosure K / K))
            P.base.field (le_baseField P.base.field)) :=
      P.base.finite
    P.normResidueAbelianElement a =
      P.quotientEquiv.abelianizationCongr
        (P.fixedFieldQuotientEquiv.abelianizationCongr.symm
          (Additive.toMul
            (abstractFixedFieldNormResidueSymbol
              K (SeparableClosure K)
              (localResidueDatum K)
              (localHenselianValuation K)
              (separableClosureUnits_isClassFormation K)
              P.base.field P.extension.field P.extension.below
              (Additive.ofMul
                (Units.mapEquiv P.baseEquiv.toMulEquiv a))))) :=
  rfl

end AmbientEmbeddedFixedFieldPresentation

noncomputable def ambientEmbeddedFixedFieldPresentation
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
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j) :
    AmbientEmbeddedFixedFieldPresentation K F E j := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) :=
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
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  letI _hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  letI _hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  letI _hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
        H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, _hHabsolute⟩
  let T : FiniteGaloisSubextension H.field :=
    ⟨J₀, hJH, _hTargetNormal, _hTargetFinite⟩
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  let hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phiF : F ≃ₐ[K] F₀ :=
    (i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)
  let qE :=
    ambientEmbeddedExtensionQuotientEquivGaloisGroup
      K F E j e
  refine
    { baseEmbedding := i
      base := H
      extension := T
      baseEmbedding_eq := rfl
      base_field_eq := rfl
      extension_field_eq := rfl
      baseEquiv := phiF
      baseEquiv_apply := ?_
      quotientEquiv := T.extensionQuotientMulEquiv.trans qE
      quotientEquiv_mk_apply := ?_ }
  · intro x
    rfl
  · intro sigma x
    change
      j (qE
        (T.extensionQuotientMulEquiv
          (T.extensionQuotientMk sigma)) x) =
        sigma.1 (j x)
    rw [T.extensionQuotientMk_apply]
    exact
      ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
        K F E j e sigma x

noncomputable def ambientEmbeddedNormResidueAbelianElement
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
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K)
    (e : ambientEmbeddedSeparableClosureEquiv K F E j)
    (a : Fˣ) : Group.Abelianization Gal(E / F) :=
  (ambientEmbeddedFixedFieldPresentation K F E j e).normResidueAbelianElement a

noncomputable def ambientEmbeddedNormResidueElement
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
    (a : Fˣ) : Gal(E / F) :=
  (Group.Abelianization.equivOfComm (H := Gal(E / F))).symm
    (ambientEmbeddedNormResidueAbelianElement K F E j e a)

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Galois.CyclicPrimeSubextension
section
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification

section ValuationRestriction

variable {F E : Type}
    [Field F] [Field E] [Algebra F E]

def restrictAbsoluteValueExtensionToIntermediate
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF E)
    (M : IntermediateField F E) :
    AbsoluteValueExtension vF M where
  val :=
    w.1.comp (f := M.val.toRingHom)
      M.val.injective
  property x := by
    change w.1 (algebraMap F E x) = vF x
    exact w.2 x

@[simp]
theorem restrictAbsoluteValueExtensionToIntermediate_apply
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF E)
    (M : IntermediateField F E)
    (x : M) :
    (restrictAbsoluteValueExtensionToIntermediate
      vF w M).1 x = w.1 x :=
  rfl

def absoluteValueExtensionOverIntermediate
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF E)
    (M : IntermediateField F E) :
    AbsoluteValueExtension
      (restrictAbsoluteValueExtensionToIntermediate
        vF w M).1 E where
  val := w.1
  property _ := rfl

theorem restrictAbsoluteValueExtensionToIntermediate_isNontrivial
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (w : AbsoluteValueExtension vF E)
    (M : IntermediateField F E) :
    (restrictAbsoluteValueExtensionToIntermediate
      vF w M).1.IsNontrivial := by
  rcases hvF with ⟨a, ha, hva⟩
  refine
    ⟨algebraMap F M a,
      (map_ne_zero (algebraMap F M)).2 ha, ?_⟩
  simpa only
    [(restrictAbsoluteValueExtensionToIntermediate
      vF w M).2 a] using hva

theorem absoluteValueDecompositionGroup_map_restrictNormalHom
    {M : Type*}
    [Field M] [Algebra F M] [Algebra M E]
    [IsScalarTower F M E]
    [IsGalois F E]
    [Normal F M]
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (w : AbsoluteValueExtension vF E) :
    (absoluteValueDecompositionGroup F w.1).map
        (AlgEquiv.restrictNormalHom
          (F := F) (K₁ := E) M) =
      absoluteValueDecompositionGroup F
        (w.1.comp (f := algebraMap M E)
          (algebraMap M E).injective) := by
  let : IsGalois M E :=
    IsGalois.tower_top_of_isGalois F M E
  let vM : AbsoluteValueExtension vF M :=
    { val :=
        w.1.comp (f := algebraMap M E)
          (algebraMap M E).injective
      property := by
        intro x
        change
          w.1 (algebraMap M E (algebraMap F M x)) =
            vF x
        rw [← IsScalarTower.algebraMap_apply F M E]
        exact w.2 x }
  let q :=
    AlgEquiv.restrictNormalHom
      (F := F) (K₁ := E) M
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    change
      ∀ x : E,
        w.1 (σ x) < 1 ↔ w.1 x < 1
      at hσ
    change
      ∀ x : M,
        vM.1 ((q σ) x) < 1 ↔
          vM.1 x < 1
    intro x
    have hleft :
        vM.1 ((q σ) x) =
          w.1 (σ (algebraMap M E x)) := by
      change
        w.1 (algebraMap M E ((q σ) x)) =
          w.1 (σ (algebraMap M E x))
      exact congrArg w.1
        (AlgEquiv.restrictNormal_commutes
          σ M x)
    have hright :
        vM.1 x = w.1 (algebraMap M E x) :=
      rfl
    rw [hleft, hright]
    exact hσ (algebraMap M E x)
  · intro hτ
    obtain ⟨σ : E ≃ₐ[F] E, hσ⟩ :=
      (AlgEquiv.restrictNormalHom_surjective
        (F := F) (K₁ := M) (E := E)) τ
    have hτext :
        absoluteValueExtensionConjugate
            vF vM τ = vM :=
      (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
        vF hvF vM τ).mp hτ
    let wSigma :
        AbsoluteValueExtension vM.1 E :=
      { val :=
          absoluteValueConjugate w.1 σ
        property := by
          intro x
          calc
            w.1 (σ (algebraMap M E x)) =
                vM.1 ((q σ) x) := by
              change
                w.1 (σ (algebraMap M E x)) =
                  w.1 (algebraMap M E ((q σ) x))
              exact congrArg w.1
                (AlgEquiv.restrictNormal_commutes
                  σ M x).symm
            _ = vM.1 (τ x) := by
              rw [hσ]
            _ = vM.1 x := by
              have hx :=
                congrArg
                  (fun e :
                    AbsoluteValueExtension vF M =>
                      e.1 x)
                  hτext
              exact hx }
    let wOverM : AbsoluteValueExtension vM.1 E :=
      { val := w.1
        property := by
          intro x
          rfl }
    let hvM : vM.1.IsNontrivial := by
      rcases hvF with ⟨a, ha, hva⟩
      refine
        ⟨algebraMap F M a,
          (map_ne_zero (algebraMap F M)).2 ha, ?_⟩
      simpa only [vM.2 a] using hva
    obtain ⟨ηM, hηM⟩ :=
      absoluteValueConjugacy vM.1 hvM
        wOverM wSigma
    let η : E ≃ₐ[F] E :=
      ηM.restrictScalars F
    have hqη : q η = 1 := by
      apply AlgEquiv.ext
      intro x
      apply (algebraMap M E).injective
      calc
        algebraMap M E ((q η) x) =
            η (algebraMap M E x) :=
          AlgEquiv.restrictNormal_commutes
            η M x
        _ = algebraMap M E x :=
          ηM.commutes x
    let δ : E ≃ₐ[F] E :=
      σ * η⁻¹
    have hδ :
        δ ∈ absoluteValueDecompositionGroup F w.1 := by
      change
        ∀ x : E,
          w.1 (δ x) < 1 ↔
            w.1 x < 1
      intro x
      have hx :=
        congrArg
          (fun e : AbsoluteValueExtension vM.1 E =>
            e.1 (ηM⁻¹ x))
          hηM
      change
        w.1 (σ (ηM⁻¹ x)) =
          w.1 (ηM (ηM⁻¹ x))
        at hx
      have hvalue :
          w.1 (δ x) = w.1 x := by
        simpa [δ, η] using hx
      rw [hvalue]
    refine ⟨δ, hδ, ?_⟩
    change q δ = τ
    rw [show δ = σ * η⁻¹ from rfl,
      map_mul, map_inv, hqη, inv_one,
      mul_one, hσ]

end ValuationRestriction

section DecompositionGroupChoice

variable {F L : Type*}
    [Field F] [Field L] [Algebra F L]

theorem absoluteValueDecompositionGroup_eq_of_absoluteValue_isEquiv
    (w w' : AbsoluteValue L ℝ)
    (hww' : w.IsEquiv w') :
    absoluteValueDecompositionGroup F w =
      absoluteValueDecompositionGroup F w' := by
  have hlt : ∀ x : L, w x < 1 ↔ w' x < 1 :=
    AbsoluteValue.isEquiv_iff_lt_one_iff.mp hww'
  ext σ
  simp only [mem_absoluteValueDecompositionGroup_iff]
  constructor
  · intro hσ x
    exact
      (hlt (σ x)).symm.trans
        ((hσ x).trans (hlt x))
  · intro hσ x
    exact
      (hlt (σ x)).trans
        ((hσ x).trans (hlt x).symm)

theorem absoluteValueDecompositionGroup_conjugate_eq_of_isMulCommutative
    [IsMulCommutative (L ≃ₐ[F] L)]
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF L)
    (ρ : L ≃ₐ[F] L) :
    absoluteValueDecompositionGroup F
        (absoluteValueExtensionConjugate
          vF w ρ).1 =
      absoluteValueDecompositionGroup F w.1 := by
  ext τ
  change
    (∀ x : L,
      w.1 (ρ (τ x)) < 1 ↔ w.1 (ρ x) < 1) ↔
      ∀ x : L, w.1 (τ x) < 1 ↔ w.1 x < 1
  constructor
  · intro hτ x
    have hx := hτ (ρ⁻¹ x)
    have hleft :
        ρ (τ (ρ⁻¹ x)) = τ x := by
      calc
        ρ (τ (ρ⁻¹ x)) =
            τ (ρ (ρ⁻¹ x)) := by
          change
            (ρ * τ) (ρ⁻¹ x) =
              (τ * ρ) (ρ⁻¹ x)
          rw [mul_comm]
        _ = τ x := by simp
    have hright : ρ (ρ⁻¹ x) = x := by simp
    rwa [hleft, hright] at hx
  · intro hτ x
    have hx := hτ (ρ x)
    have hcomm :
        ρ (τ x) = τ (ρ x) := by
      change (ρ * τ) x = (τ * ρ) x
      rw [mul_comm]
    rwa [hcomm]

theorem absoluteValueDecompositionGroup_eq_of_exactExtensions_of_isMulCommutative
    [IsGalois F L]
    [IsMulCommutative (L ≃ₐ[F] L)]
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (w w' : AbsoluteValueExtension vF L) :
    absoluteValueDecompositionGroup F w.1 =
      absoluteValueDecompositionGroup F w'.1 := by
  obtain ⟨ρ, hρ⟩ :=
    absoluteValueConjugacy vF hvF w w'
  rw [hρ,
    absoluteValueDecompositionGroup_conjugate_eq_of_isMulCommutative
      (F := F) vF w ρ]

end DecompositionGroupChoice

section ValuationRestriction

variable {F E : Type}
    [Field F] [Field E] [Algebra F E]

theorem absoluteValueDecompositionGroup_conjugate_eq_bot
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF E)
    (ρ : E ≃ₐ[F] E)
    (hbot :
      absoluteValueDecompositionGroup F w.1 = ⊥) :
    absoluteValueDecompositionGroup F
        (absoluteValueExtensionConjugate
          vF w ρ).1 = ⊥ := by
  apply le_bot_iff.mp
  intro τ hτ
  rw [Subgroup.mem_bot]
  change
    ∀ x : E,
      w.1 (ρ (τ x)) < 1 ↔
        w.1 (ρ x) < 1
    at hτ
  let δ : E ≃ₐ[F] E :=
    ρ * τ * ρ⁻¹
  have hδ :
      δ ∈ absoluteValueDecompositionGroup F w.1 := by
    change
      ∀ x : E,
        w.1 (δ x) < 1 ↔
          w.1 x < 1
    intro x
    simpa [δ] using hτ (ρ⁻¹ x)
  have hδOne : δ = 1 :=
    Subgroup.mem_bot.mp (hbot ▸ hδ)
  have hconj :=
    congrArg (fun z : E ≃ₐ[F] E =>
      ρ⁻¹ * z * ρ) hδOne
  simpa [δ, mul_assoc] using hconj

theorem absoluteValueDecompositionGroup_eq_bot_independent_extension
    [IsGalois F E]
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (w w' : AbsoluteValueExtension vF E)
    (hbot :
      absoluteValueDecompositionGroup F w.1 = ⊥) :
    absoluteValueDecompositionGroup F w'.1 = ⊥ := by
  obtain ⟨ρ, hρ⟩ :=
    absoluteValueConjugacy vF hvF w w'
  rw [hρ]
  exact
    absoluteValueDecompositionGroup_conjugate_eq_bot
      vF w ρ hbot

end ValuationRestriction

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]

omit [NumberField K] [NumberField L] [IsGalois K L] in

theorem exists_index_prime_normal_subgroup
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    ∃ P : Subgroup (L ≃ₐ[K] L),
      P.index = p ∧
      P.Normal ∧
      Nat.card ((L ≃ₐ[K] L) ⧸ P) = p := by
  have hgroupCard :
      1 < Nat.card (L ≃ₐ[K] L) := by
    rw [hcard]
    exact
      one_lt_pow₀ hp.one_lt hexponent.ne'
  let : Nontrivial (L ≃ₐ[K] L) :=
    Finite.one_lt_card_iff_nontrivial.mp
      hgroupCard
  obtain
      ⟨P, _hbot, hPindex, hPnormal,
        hPquotient⟩ :=
    cyclic_exists_normal_index_prime_supergroup
      hp hexponent hcard
      (⊥ : Subgroup (L ≃ₐ[K] L))
      bot_ne_top
  exact
    ⟨P, hPindex, hPnormal, hPquotient⟩

noncomputable def cyclicPrimeIndexSubgroup
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    Subgroup (L ≃ₐ[K] L) :=
  (exists_index_prime_normal_subgroup
    (K := K) (L := L)
    hp hexponent hcard).choose

omit [NumberField K] [NumberField L] [IsGalois K L] in
theorem cyclicPrimeIndexSubgroup_index
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    (cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard).index = p :=
  (exists_index_prime_normal_subgroup
    (K := K) (L := L)
    hp hexponent hcard).choose_spec.1

omit [NumberField K] [NumberField L] [IsGalois K L] in
theorem cyclicPrimeIndexSubgroup_normal
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    (cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard).Normal :=
  (exists_index_prime_normal_subgroup
    (K := K) (L := L)
    hp hexponent hcard).choose_spec.2.1

omit [NumberField K] [NumberField L] [IsGalois K L] in
theorem cyclicPrimeIndexSubgroup_quotient_card
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    Nat.card
        ((L ≃ₐ[K] L) ⧸
          cyclicPrimeIndexSubgroup
            (K := K) (L := L)
            hp hexponent hcard) =
      p :=
  (exists_index_prime_normal_subgroup
    (K := K) (L := L)
    hp hexponent hcard).choose_spec.2.2

noncomputable def cyclicPrimeSubextension
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    IntermediateField K L :=
  IntermediateField.fixedField
    (cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard)

omit [NumberField K] [NumberField L] in

noncomputable instance cyclicPrimeSubextension_isGalois
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    IsGalois K
      (cyclicPrimeSubextension
        (K := K) (L := L)
        hp hexponent hcard) := by
  unfold cyclicPrimeSubextension
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  infer_instance

omit [NumberField K] [NumberField L] in

theorem cyclicPrimeSubextension_finrank
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    Module.finrank K
        (cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard) =
      p := by
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  let : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  calc
    Module.finrank K M =
        Nat.card (M ≃ₐ[K] M) :=
      (IsGalois.card_aut_eq_finrank K M).symm
    _ = Nat.card ((L ≃ₐ[K] L) ⧸ P) :=
      Nat.card_congr
        (IsGalois.normalAutEquivQuotient P).symm.toEquiv
    _ = p :=
      cyclicPrimeIndexSubgroup_quotient_card
        (K := K) (L := L)
        hp hexponent hcard

omit [NumberField K] [NumberField L] in

theorem cyclicPrimeSubextension_isCyclic
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    IsCyclic
      (cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard ≃ₐ[K]
        cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard) := by
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  have hquotient :
      IsCyclic ((L ≃ₐ[K] L) ⧸ P) :=
    isCyclic_of_surjective
      (QuotientGroup.mk' P)
      (QuotientGroup.mk'_surjective P)
  exact
    (IsGalois.normalAutEquivQuotient P).isCyclic.mp
      hquotient

noncomputable def cyclicPrimeSubextensionDecompositionGroup
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup
      (cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard ≃ₐ[K]
        cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard) := by
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  letI : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  exact
    (finitePlaceDecompositionGroup
      (K := K) (L := L) v).map
        (AlgEquiv.restrictNormalHom M)

omit [NumberField L] in

theorem cyclicPrimeSubextensionDecompositionGroup_eq_quotient_image
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K)) :
    cyclicPrimeSubextensionDecompositionGroup
        (K := K) (L := L)
        hp hexponent hcard v =
      (finitePlaceDecompositionGroupInQuotient
        (K := K) (L := L) v
        (cyclicPrimeIndexSubgroup
          (K := K) (L := L)
          hp hexponent hcard)).map
        (IsGalois.normalAutEquivQuotient
          (cyclicPrimeIndexSubgroup
            (K := K) (L := L)
            hp hexponent hcard)).toMonoidHom := by
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  let : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  change
    (finitePlaceDecompositionGroup
      (K := K) (L := L) v).map
        (AlgEquiv.restrictNormalHom M) =
      ((finitePlaceDecompositionGroup
        (K := K) (L := L) v).map
          (QuotientGroup.mk' P)).map
        (IsGalois.normalAutEquivQuotient P).toMonoidHom
  rw [Subgroup.map_map]
  congr 1

omit [NumberField L] in

theorem finitePlaceSplitsCompletely_in_cyclicPrimeSubextension
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    cyclicPrimeSubextensionDecompositionGroup
        (K := K) (L := L)
        hp hexponent hcard v = ⊥ := by
  unfold
    cyclicPrimeSubextensionDecompositionGroup
  rw [show
      finitePlaceDecompositionGroup
          (K := K) (L := L) v = ⊥
      from hsplit]
  exact Subgroup.map_bot _

omit [NumberField L] in

theorem finitePlaceSplitsCompletely_in_cyclicPrimeSubextension_actual
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    FinitePlaceSplitsCompletely
      (K := K)
      (L := cyclicPrimeSubextension
        (K := K) (L := L)
        hp hexponent hcard) v := by
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  let : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let wM :=
    restrictAbsoluteValueExtensionToIntermediate
      vK w M
  have hwBot :
      absoluteValueDecompositionGroup K w.1 = ⊥ :=
    hsplit
  have hwMbot :
      absoluteValueDecompositionGroup K wM.1 = ⊥ := by
    change
      absoluteValueDecompositionGroup K
        (w.1.comp (f := algebraMap M L)
          (algebraMap M L).injective) = ⊥
    rw [← absoluteValueDecompositionGroup_map_restrictNormalHom
      (M := M) vK hvK w]
    rw [hwBot]
    exact Subgroup.map_bot _
  change
    absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension
        (L := M) v).1 = ⊥
  exact
    absoluteValueDecompositionGroup_eq_bot_independent_extension
      vK hvK wM
      (chosenFinitePlaceExtension (L := M) v)
      hwMbot

omit [NumberField L] in

theorem finitePlace_not_splitsCompletely_of_not_in_cyclicPrimeSubextension_actual
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hnonsplit :
      ¬ FinitePlaceSplitsCompletely
        (K := K)
        (L := cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard) v) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  intro hsplit
  exact
    hnonsplit
      (finitePlaceSplitsCompletely_in_cyclicPrimeSubextension_actual
        (K := K) (L := L)
        hp hexponent hcard v hsplit)

omit [NumberField L] in

theorem finitePlace_not_splitsCompletely_of_not_in_cyclicPrimeSubextension
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hnonsplit :
      cyclicPrimeSubextensionDecompositionGroup
          (K := K) (L := L)
          hp hexponent hcard v ≠ ⊥) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  intro hsplit
  exact
    hnonsplit
      (finitePlaceSplitsCompletely_in_cyclicPrimeSubextension
        (K := K) (L := L)
        hp hexponent hcard v hsplit)
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.AmbientPrimeWitness
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

theorem abelianizationCongr_symm_eq_primeTarget
    {Q₀ G₀ G : Type}
    [Group Q₀] [Group G₀] [Group G]
    (q₀ : Q₀ ≃* G₀)
    (qE : Q₀ ≃* G)
    (qAmbient : Q₀)
    (r : Additive (Group.Abelianization G₀))
    (hprime :
      r =
        Additive.ofMul
          (q₀.abelianizationCongr
            (Group.Abelianization.of qAmbient))) :
    qE.abelianizationCongr
        (q₀.abelianizationCongr.symm
          (Additive.toMul r)) =
      qE.abelianizationCongr
        (Group.Abelianization.of qAmbient) := by
  have hprimeMul :=
    congrArg Additive.toMul hprime
  change
    Additive.toMul r =
      q₀.abelianizationCongr
        (Group.Abelianization.of qAmbient) at hprimeMul
  calc
    qE.abelianizationCongr
        (q₀.abelianizationCongr.symm
          (Additive.toMul r)) =
        qE.abelianizationCongr
          (q₀.abelianizationCongr.symm
            (q₀.abelianizationCongr
              (Group.Abelianization.of qAmbient))) :=
      congrArg qE.abelianizationCongr
        (congrArg q₀.abelianizationCongr.symm hprimeMul)
    _ = qE.abelianizationCongr
          (Group.Abelianization.of qAmbient) := by
      rw [q₀.abelianizationCongr.symm_apply_apply]

noncomputable def ambientEmbeddedPrimeWitness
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
    (z : Group.Abelianization Gal(E / F)) : Fˣ := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  letI : Algebra F (SeparableClosure K) :=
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
  letI hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  letI hSourceFinite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below) :=
    EI.finite
  letI hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  letI hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  letI hHabsolute : Finite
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
  letI _hRFFinite : Finite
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
  letI : FiniteDimensional F LF :=
    abstractFixedField_finiteDimensional
      F (SeparableClosure F) SF hSFabsolute
  letI : NontriviallyNormedField LF :=
    finiteExtensionSpectralNormedField F LF
  letI : ValuativeRel LF :=
    finiteExtensionSpectralValuativeRel F LF
  letI : IsNonarchimedeanLocalField LF :=
    finiteExtensionSpectralIsNonarchimedeanLocalField F LF
  letI : Valuation.HasExtension
      (ValuativeRel.valuation F) (ValuativeRel.valuation LF) :=
    finiteExtensionSpectralValuation_hasExtension F LF
  letI : FiniteDimensional K LH :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) SH hSHabsolute
  let iH : LH →ₐ[K] SeparableClosure K :=
    LH.val.restrictScalars K
  letI : Algebra.IsSeparable K LH := by
    let : IsScalarTower K LH (SeparableClosure K) :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        intro x
        exact (iH.commutes x).symm)
    exact
      Algebra.isSeparable_tower_bot_of_isSeparable
        K LH (SeparableClosure K)
  letI : NontriviallyNormedField LH :=
    finiteExtensionSpectralNormedField K LH
  letI : ValuativeRel LH :=
    finiteExtensionSpectralValuativeRel K LH
  letI : IsNonarchimedeanLocalField LH :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K LH
  letI : Valuation.HasExtension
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
  exact normUnits F LF pF

noncomputable def ambientEmbeddedPrimeTarget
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
    Group.Abelianization Gal(E / F) := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  letI : Algebra F (SeparableClosure K) :=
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
  letI hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  letI hSourceFinite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below) :=
    EI.finite
  letI hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  letI hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  letI hHabsolute : Finite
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
  letI _hRFFinite : Finite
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
  exact
    qE.abelianizationCongr
      (Group.Abelianization.of qAmbient)

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.GeneralTowerNaturality
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory
open scoped IsMulCommutative

abbrev towerAbsoluteGalois (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

abbrev towerAbsoluteUnits (K : Type) [Field K] :
    Rep ℤ (towerAbsoluteGalois K) :=
  intrinsicAbsoluteUnits K

abbrev towerAbstractBase (K : Type) [Field K] :
    ClosedSubgroup (towerAbsoluteGalois K) :=
  intrinsicAbstractBase K

local instance towerNaturalityNormal
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (i : L →ₐ[K] SeparableClosure K) :
    (extensionSubgroup (towerAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below).Normal :=
  (finiteGaloisAbstractExtensionOfEmbedding K L i).normal

def towerLowerEmbedding
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    (iL : L →ₐ[K] SeparableClosure K) :
    E →ₐ[K] SeparableClosure K :=
  iL.comp (IsScalarTower.toAlgHom K E L)

def towerEmbeddedBaseNormClass
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (i : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    FiniteNormQuotient (towerAbsoluteUnits K) (towerAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below :=
  finiteNormClass (towerAbsoluteUnits K) (towerAbstractBase K)
    (finiteGaloisAbstractExtensionOfEmbedding K L i).field
    (finiteGaloisAbstractExtensionOfEmbedding K L i).below
    (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
      (Additive.ofMul a))

theorem towerEmbeddedFieldRange_le
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    (iL : L →ₐ[K] SeparableClosure K) :
    AlgHom.fieldRange (towerLowerEmbedding K E L iL) ≤
      AlgHom.fieldRange iL := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  exact ⟨algebraMap E L y, rfl⟩

theorem towerEmbeddedAbstractExtension_field_le
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K) :
    (finiteGaloisAbstractExtensionOfEmbedding K L iL).field.toSubgroup ≤
      (finiteGaloisAbstractExtensionOfEmbedding K E
        (towerLowerEmbedding K E L iL)).field.toSubgroup := by
  change
    (closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange iL)).toSubgroup ≤
    (closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange (towerLowerEmbedding K E L iL))).toSubgroup
  change
    (AlgHom.fieldRange iL).fixingSubgroup ≤
      (AlgHom.fieldRange (towerLowerEmbedding K E L iL)).fixingSubgroup
  exact
    (AlgHom.fieldRange (towerLowerEmbedding K E L iL)).fixingSubgroup_le
      (towerEmbeddedFieldRange_le K E L iL)

theorem towerRestrict_abstractQuotient_mk
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (sigma : (towerAbstractBase K).toSubgroup) :
    AlgEquiv.restrictNormalHom E
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma)) =
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K E (towerLowerEmbedding K E L iL)
        (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) := by
  let iE := towerLowerEmbedding K E L iL
  apply AlgEquiv.ext
  intro x
  apply iE.injective
  calc
    iE ((AlgEquiv.restrictNormalHom E
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma))) x) =
        iL ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma)) (algebraMap E L x)) := by
      change
        iL (algebraMap E L
          ((AlgEquiv.restrictNormalHom E
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
              K L iL (QuotientGroup.mk sigma))) x)) =
          iL ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L iL (QuotientGroup.mk sigma)) (algebraMap E L x))
      exact congrArg iL
        (AlgEquiv.restrictNormal_commutes
          (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L iL (QuotientGroup.mk sigma)) E x)
    _ = sigma.1 (iL (algebraMap E L x)) := by
      exact
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          K L iL sigma (algebraMap E L x)
    _ = sigma.1 (iE x) := rfl
    _ = iE
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K E iE
          (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))) x) := by
      exact
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          K E iE (Subgroup.inclusion le_rfl sigma) x).symm

theorem towerRestrict_abstractAbelianization
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L iL).extensionQuotient) :
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L iL).abelianizationCongr z)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K E (towerLowerEmbedding K E L iL)).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (towerAbstractBase K) (towerAbstractBase K)
            (finiteGaloisAbstractExtensionOfEmbedding
              K E (towerLowerEmbedding K E L iL)).field
            (finiteGaloisAbstractExtensionOfEmbedding K L iL).field
            (finiteGaloisAbstractExtensionOfEmbedding
              K E (towerLowerEmbedding K E L iL)).below
            (finiteGaloisAbstractExtensionOfEmbedding K L iL).below
            le_rfl (towerEmbeddedAbstractExtension_field_le K E L iL) z)) := by
  let B := towerAbstractBase K
  let EE :=
    finiteGaloisAbstractExtensionOfEmbedding K E
      (towerLowerEmbedding K E L iL)
  let EL := finiteGaloisAbstractExtensionOfEmbedding K L iL
  let qE :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      K E (towerLowerEmbedding K E L iL)
  let qL :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L iL
  let : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  let : (extensionSubgroup B EL.field EL.below).Normal := EL.normal
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  change
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (qL.abelianizationCongr
            (Group.Abelianization.of (QuotientGroup.mk sigma)))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl
            (towerEmbeddedAbstractExtension_field_le K E L iL)
            (Group.Abelianization.of (QuotientGroup.mk sigma))))
  rw [abelianizationCongr_of]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk sigma)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl
            (towerEmbeddedAbstractExtension_field_le K E L iL)
            (Group.Abelianization.of (QuotientGroup.mk sigma))))
  rw [normResidueNaturalityAbelianizedRestriction_of_mk]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk sigma)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (Group.Abelianization.of
            (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))))
  rw [abelianizationCongr_of]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk sigma)) =
      qE (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))
  exact towerRestrict_abstractQuotient_mk K E L iL sigma

theorem concreteNormResidueAutomorphism_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (towerAbsoluteGalois K))
    (v : ValuationData D (towerAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (towerAbsoluteUnits K))
    (a : Kˣ) :
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (concreteNormResidueSymbolOfEmbedding
            K L iL D v hcf a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (concreteNormResidueSymbolOfEmbedding
          K E (towerLowerEmbedding K E L iL) D v hcf a) := by
  let B := towerAbstractBase K
  let BF := intrinsicFiniteAbstractBase K
  let EE :=
    finiteGaloisAbstractExtensionOfEmbedding K E
      (towerLowerEmbedding K E L iL)
  let EL := finiteGaloisAbstractExtensionOfEmbedding K L iL
  let qE :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      K E (towerLowerEmbedding K E L iL)
  let qL :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L iL
  let xE :=
    towerEmbeddedBaseNormClass K E
      (towerLowerEmbedding K E L iL) a
  let xL := towerEmbeddedBaseNormClass K L iL a
  have hLE : EL.field.toSubgroup ≤ EE.field.toSubgroup :=
    towerEmbeddedAbstractExtension_field_le K E L iL
  let hEENormal : (extensionSubgroup B EE.field EE.below).Normal :=
    EE.normal
  let hELNormal : (extensionSubgroup B EL.field EL.below).Normal :=
    EL.normal
  let hEEFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) :=
    EE.finite
  let hELFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EL.field EL.below) :=
    EL.finite
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext sigma
      constructor
      · intro _
        trivial
      · intro _
        exact sigma.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (towerAbsoluteGalois K) := {
    field := BF
    base := BF
    below := le_rfl
    finiteQuotient := hBBFinite }
  let : (extensionSubgroup T.base.field EE.field EE.below).Normal := by
    change (extensionSubgroup B EE.field EE.below).Normal
    exact hEENormal
  let : (extensionSubgroup T.field.field EL.field EL.below).Normal := by
    change (extensionSubgroup B EL.field EL.below).Normal
    exact hELNormal
  let : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below)
    exact hEEFinite
  let : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EL.field EL.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EL.field EL.below)
    exact hELFinite
  have hnorm : finiteReciprocityNaturalityNormMap (towerAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL = xE := by
    dsimp only [xL, xE, towerEmbeddedBaseNormClass]
    rw [finiteReciprocityNaturalityNormMap_finiteNormClass,
      relativeNorm_self]
  have hraw := D.normResidueNaturality_norm_restriction
    (towerAbsoluteUnits K) v hcf
    T EE.field EL.field EE.below EL.below hLE
  have hrawa := DFunLike.congr_fun hraw xL
  change _ =
    D.normResidueSymbol (towerAbsoluteUnits K) v hcf BF EE
      (finiteReciprocityNaturalityNormMap (towerAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL) at hrawa
  rw [hnorm] at hrawa
  let zL :=
    D.normResidueSymbol (towerAbsoluteUnits K) v hcf BF EL xL
  let zE :=
    D.normResidueSymbol (towerAbsoluteUnits K) v hcf BF EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
        B B EE.field EL.field EE.below EL.below le_rfl hLE
        (Additive.toMul zL) = Additive.toMul zE := by
    exact congrArg Additive.toMul hrawa
  rw [concreteNormResidueSymbolOfEmbedding_eq_abstract
      K L iL D v hcf a,
    concreteNormResidueSymbolOfEmbedding_eq_abstract
      K E (towerLowerEmbedding K E L iL) D v hcf a]
  change
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (qL.abelianizationCongr (Additive.toMul zL))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr (Additive.toMul zE))
  calc
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (qL.abelianizationCongr (Additive.toMul zL))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl hLE
            (Additive.toMul zL))) :=
      towerRestrict_abstractAbelianization
        K E L iL (Additive.toMul zL)
    _ = (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr (Additive.toMul zE)) :=
      congrArg
        (fun w => (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
          (qE.abelianizationCongr w)) hz

theorem localArtinAutomorphism_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (a : Kˣ) :
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (localArtinMonoidHom K L a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (localArtinMonoidHom K E a) := by
  let iL := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L
  rw [localArtinMonoidHom_eq_of_embedding K L iL,
    localArtinMonoidHom_eq_of_embedding K E
      (towerLowerEmbedding K E L iL)]
  exact
    concreteNormResidueAutomorphism_restrict_tower
      K E L iL
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) a

theorem abelianLocalArtinMonoidHom_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L] :
    (AlgEquiv.restrictNormalHom E).comp
        (abelianLocalArtinMonoidHom K L) =
      abelianLocalArtinMonoidHom K E := by
  apply MonoidHom.ext
  intro a
  exact localArtinAutomorphism_restrict_tower K E L a

theorem restrictNormalHom_eq_autCongr
    (K L M : Type)
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [Normal K M]
    (e : L ≃ₐ[K] M) :
    letI : Algebra M L := e.symm.toRingHom.toAlgebra
    letI : IsScalarTower K M L :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        intro x
        exact (e.symm.commutes x).symm)
    (AlgEquiv.restrictNormalHom M :
        Gal(L / K) →* Gal(M / K)) =
      (AlgEquiv.autCongr e).toMonoidHom := by
  let : Algebra M L := e.symm.toRingHom.toAlgebra
  let : IsScalarTower K M L :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (e.symm.commutes x).symm)
  apply MonoidHom.ext
  intro sigma
  apply AlgEquiv.ext
  intro x
  apply e.symm.injective
  calc
    e.symm ((AlgEquiv.restrictNormalHom M sigma) x) =
        sigma (e.symm x) := by
      exact AlgEquiv.restrictNormal_commutes sigma M x
    _ = e.symm ((AlgEquiv.autCongr e sigma) x) := by
      simp [AlgEquiv.autCongr_apply]

theorem abelianLocalArtinMonoidHom_autCongr
    (K L M : Type)
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsAbelianGalois K L] [IsAbelianGalois K M]
    (e : L ≃ₐ[K] M) :
    (AlgEquiv.autCongr e).toMonoidHom.comp
        (abelianLocalArtinMonoidHom K L) =
      abelianLocalArtinMonoidHom K M := by
  let : Algebra M L := e.symm.toRingHom.toAlgebra
  let : IsScalarTower K M L :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (e.symm.commutes x).symm)
  rw [← restrictNormalHom_eq_autCongr K L M e]
  exact abelianLocalArtinMonoidHom_restrict_tower K M L

end LocalClassFieldTheory

namespace ClassFieldTheory

theorem finiteAbelianLocalArtinMap_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (AlgEquiv.restrictNormalHom E).comp
        (LocalClassFieldTheory.abelianLocalArtinMap K L).toMonoidHom =
      (LocalClassFieldTheory.abelianLocalArtinMap K E).toMonoidHom := by
  rw [LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K L,
    LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K E]
  exact LocalClassFieldTheory.abelianLocalArtinMonoidHom_restrict_tower K E L

end ClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.AmbientPrimeSymbolSetup
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

noncomputable def ambientEmbeddedPrimeTransportValue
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
    Group.Abelianization Gal(E / F) := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  letI : Algebra F (SeparableClosure K) :=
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
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  letI hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  letI hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  letI hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  let hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phiF : F ≃ₐ[K] F₀ :=
    (i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)
  let q₀ :=
    abstractExtensionQuotientEquivGaloisGroup
      K (SeparableClosure K) H₀ J₀ hJH hTargetNormal
  let qE :=
    ambientEmbeddedExtensionQuotientEquivGaloisGroup
      K F E j e
  exact
    qE.abelianizationCongr
      (q₀.abelianizationCongr.symm
        (Additive.toMul
          (abstractFixedFieldNormResidueSymbol
            K (SeparableClosure K)
            (localResidueDatum K)
            (localHenselianValuation K)
            (separableClosureUnits_isClassFormation K)
            H₀ J₀ hJH
            (Additive.ofMul
              (Units.mapEquiv phiF.toMulEquiv
                (ambientEmbeddedPrimeWitness K F E j e z))))))

noncomputable def ambientEmbeddedPrimeSymbolProperty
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
    (z : Group.Abelianization Gal(E / F)) : Prop := by
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  letI : Algebra F (SeparableClosure K) :=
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
  letI _hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  letI hSourceFinite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below) :=
    EI.finite
  letI hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  letI hTargetFinite : Finite
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
    ambientEmbeddedExtensionQuotient_finite K F E j e
  letI hHabsolute : Finite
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
  let hfixed :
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
  letI _hRFFinite : Finite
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
  exact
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
          (Group.Abelianization.of qAmbient))

theorem
    ambientEmbeddedPrimeTransportValue_eq_target_of_symbol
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
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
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
    letI _hSourceNormal :
        (extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below).Normal :=
      EI.normal
    letI hSourceFinite : Finite
        ((intrinsicAbstractBase F).toSubgroup ⧸
          extensionSubgroup
            (intrinsicAbstractBase F) EI.field EI.below) :=
      EI.finite
    letI hTargetNormal :
        (extensionSubgroup H₀ J₀ hJH).Normal :=
      ambientEmbeddedExtensionSubgroup_normal K F E j e
    letI hTargetFinite : Finite
        (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) :=
      ambientEmbeddedExtensionQuotient_finite K F E j e
    letI hHabsolute : Finite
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
    let hfixed :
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
    letI _hRFFinite : Finite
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
    ∀ (_hsymbol :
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
              (Group.Abelianization.of qAmbient))),
      ambientEmbeddedPrimeTransportValue K F E j e z =
        ambientEmbeddedPrimeTarget K F E j e z := by
  dsimp only
  intro hsymbol
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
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
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  exact
    abelianizationCongr_symm_eq_primeTarget
      _ _ _ _ hsymbol

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlaceIdeal
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in

theorem absoluteValueDecompositionGroup_eq_finitePlaceStabilizer
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    letI := finitePlaceMulAction K L
    absoluteValueDecompositionGroup K w.1 =
      MulAction.stabilizer (L ≃ₐ[K] L)
        (finitePlaceExtensionCentre (K := K) (L := L) v w) := by
  let := finitePlaceMulAction K L
  ext σ
  rw [mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      (HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v) w σ]
  simp only [MulAction.mem_stabilizer_iff]
  change
    absoluteValueExtensionConjugate
        (HeightOneSpectrum.adicAbv K v) w σ = w ↔
      finitePlaceEquiv K L σ
          (finitePlaceExtensionCentre (K := K) (L := L) v w) =
        finitePlaceExtensionCentre (K := K) (L := L) v w
  constructor
  · intro h
    have hc := congrArg
      (finitePlaceExtensionCentre (K := K) (L := L) v) h
    rw [finitePlaceExtensionCentre_conjugate] at hc
    calc
      finitePlaceEquiv K L σ
          (finitePlaceExtensionCentre (K := K) (L := L) v w) =
          finitePlaceEquiv K L σ
            (finitePlaceEquiv K L σ⁻¹
              (finitePlaceExtensionCentre (K := K) (L := L) v w)) :=
        congrArg (finitePlaceEquiv K L σ) hc.symm
      _ = finitePlaceExtensionCentre (K := K) (L := L) v w := by
        rw [← finitePlaceEquiv_mul]
        simp
  · intro h
    apply finitePlaceExtensionCentre_injective
      (K := K) (L := L) v
    rw [finitePlaceExtensionCentre_conjugate]
    calc
      finitePlaceEquiv K L σ⁻¹
          (finitePlaceExtensionCentre (K := K) (L := L) v w) =
          finitePlaceEquiv K L σ⁻¹
            (finitePlaceEquiv K L σ
              (finitePlaceExtensionCentre (K := K) (L := L) v w)) :=
        congrArg (finitePlaceEquiv K L σ⁻¹) h.symm
      _ = finitePlaceExtensionCentre (K := K) (L := L) v w := by
        rw [← finitePlaceEquiv_mul]
        simp

omit [FiniteDimensional K L] in

theorem finitePlaceSplitsCompletely_iff_centre_stabilizer_eq_bot
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    FinitePlaceSplitsCompletely (K := K) (L := L) v ↔
      letI := finitePlaceMulAction K L
      MulAction.stabilizer (L ≃ₐ[K] L)
        (finitePlaceExtensionCentre (K := K) (L := L) v w) = ⊥ := by
  let := finitePlaceMulAction K L
  unfold FinitePlaceSplitsCompletely finitePlaceDecompositionGroup
  constructor
  · intro h
    have hw :
        absoluteValueDecompositionGroup K w.1 = ⊥ :=
      absoluteValueDecompositionGroup_eq_bot_independent_extension
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v)
        (chosenFinitePlaceExtension (L := L) v) w h
    rwa [absoluteValueDecompositionGroup_eq_finitePlaceStabilizer
      (K := K) (L := L) v w] at hw
  · intro h
    have hw :
        absoluteValueDecompositionGroup K w.1 = ⊥ := by
      rwa [absoluteValueDecompositionGroup_eq_finitePlaceStabilizer
        (K := K) (L := L) v w]
    exact
      absoluteValueDecompositionGroup_eq_bot_independent_extension
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v)
        w (chosenFinitePlaceExtension (L := L) v) hw

theorem finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : finitePlaceBelow (K := K) W = v) :
    FinitePlaceSplitsCompletely (K := K) (L := L) v ↔
      letI := finitePlaceMulAction K L
      MulAction.stabilizer (L ≃ₐ[K] L) W = ⊥ := by
  let := finitePlaceMulAction K L
  let Wv :
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v} :=
    ⟨W, hW⟩
  let w :=
    (finitePlaceExtensionEquivAbove (K := K) (L := L) v).symm Wv
  have hw :
      finitePlaceExtensionCentre (K := K) (L := L) v w = W := by
    have happ :=
      (finitePlaceExtensionEquivAbove (K := K) (L := L) v).apply_symm_apply Wv
    exact congrArg Subtype.val happ
  rw [finitePlaceSplitsCompletely_iff_centre_stabilizer_eq_bot
    (K := K) (L := L) v w, hw]

omit [FiniteDimensional K L] [IsGalois K L] in

theorem finite_finitePlaceBelow_fibre
    (v : HeightOneSpectrum (𝓞 K)) :
    Set.Finite
      {W : HeightOneSpectrum (𝓞 L) |
        finitePlaceBelow (K := K) W = v} := by
  apply Set.Finite.of_finite_image
  · apply
      (Algebra.QuasiFinite.finite_primesOver
        (R := 𝓞 K) (S := 𝓞 L) v.asIdeal).subset
    rintro I ⟨W, hW, rfl⟩
    exact
      ⟨W.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hW).symm⟩⟩
  · intro W₁ _ W₂ _ h
    apply HeightOneSpectrum.ext
    exact h

omit [FiniteDimensional K L] [IsGalois K L] in

theorem Set.Finite.preimage_finitePlaceBelow
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) :
    {W : HeightOneSpectrum (𝓞 L) |
      finitePlaceBelow (K := K) W ∈ S}.Finite := by
  show
    ((finitePlaceBelow (K := K)) ⁻¹' S).Finite
  exact hS.preimage'
    (fun v _ => finite_finitePlaceBelow_fibre
      (K := K) (L := L) v)

section IntermediateField

variable {M : Type}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    [IsGalois M L]

omit [NumberField K] [NumberField M] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L] [IsGalois M L] in

theorem finitePlaceEquiv_restrictAutomorphismScalars
    (σ : L ≃ₐ[M] L)
    (W : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv K L
        (RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := K) (M := M) σ) W =
      finitePlaceEquiv M L σ W := by
  apply HeightOneSpectrum.ext
  ext x
  rfl

theorem finitePlaceSplitsCompletely_over_intermediate_of_below
    (v' : HeightOneSpectrum (𝓞 M))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L)
        (finitePlaceBelow (K := K) v')) :
    FinitePlaceSplitsCompletely
      (K := M) (L := L) v' := by
  let w :=
    chosenFinitePlaceExtension (L := L) v'
  let W :=
    finitePlaceExtensionCentre
      (K := M) (L := L) v' w
  have hWM :
      finitePlaceBelow (K := M) W = v' :=
    finitePlaceBelow_finitePlaceExtensionCentre
      (K := M) (L := L) v' w
  have hWK :
      finitePlaceBelow (K := K) W =
        finitePlaceBelow (K := K) v' := by
    rw [← finitePlaceBelow_finitePlaceBelow
      (K := K) (M := M) (L := L) W, hWM]
  let := finitePlaceMulAction K L
  have hKbot :
      MulAction.stabilizer (L ≃ₐ[K] L) W = ⊥ :=
    (finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := K) (L := L)
      (finitePlaceBelow (K := K) v') W hWK).mp hsplit
  let := finitePlaceMulAction M L
  apply
    (finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := M) (L := L) v' W hWM).mpr
  apply le_bot_iff.mp
  intro σ hσ
  rw [Subgroup.mem_bot]
  let ρ : L ≃ₐ[K] L :=
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
      (K := K) (M := M) σ
  have hρ :
      ρ ∈ MulAction.stabilizer (L ≃ₐ[K] L) W := by
    simp only [MulAction.mem_stabilizer_iff] at hσ ⊢
    change finitePlaceEquiv M L σ W = W at hσ
    change finitePlaceEquiv K L ρ W = W
    unfold ρ
    rw [finitePlaceEquiv_restrictAutomorphismScalars
      (K := K) (M := M) (L := L)]
    exact hσ
  have hρOne : ρ = 1 :=
    Subgroup.mem_bot.mp (hKbot ▸ hρ)
  ext x
  have hx := DFunLike.congr_fun hρOne x
  change σ x = x
  change σ x = x at hx
  exact hx

theorem finite_nonsplittingPlaces_over_intermediate
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletely
          (K := K) (L := L) v}.Finite) :
    {v' : HeightOneSpectrum (𝓞 M) |
      ¬ FinitePlaceSplitsCompletely
        (K := M) (L := L) v'}.Finite := by
  apply
    (Set.Finite.preimage_finitePlaceBelow
      (K := K) (L := M) hfinite).subset
  intro v' hv'
  change
    ¬ FinitePlaceSplitsCompletely
      (K := K) (L := L)
      (finitePlaceBelow (K := K) v')
  intro hsplit
  exact hv'
    (finitePlaceSplitsCompletely_over_intermediate_of_below
      (K := K) (M := M) (L := L) v' hsplit)

end IntermediateField
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.HerbrandExactSequence
section
open scoped NumberField
open NumberField

noncomputable section

open RelativeIdeleGroup.Cohomology

open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

def RelativeIdeleHerbrandQuotientDefined
    (σ : L ≃ₐ[K] L) : Prop :=
  letI := relativeIdeleMulDistribMulAction K L
  HerbrandQuotientDefined
    (L ≃ₐ[K] L) (RelativeIdeleGroup K L) σ

def PrincipalIdeleHerbrandQuotientDefined
    (σ : L ≃ₐ[K] L) : Prop :=
  letI := relativeIdeleMulDistribMulAction K L
  letI := principalIdeleMulDistribMulAction K L
  HerbrandQuotientDefined
    (L ≃ₐ[K] L)
    (RelativeIdeleGroup.principalSubgroup K L) σ

omit [NumberField L] [IsGalois K L] in

theorem ideleClass_herbrandQuotient_eq_card_of_relative_principal_values
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hRelativeDefined :
      RelativeIdeleHerbrandQuotientDefined K L σ)
    (hPrincipalDefined :
      PrincipalIdeleHerbrandQuotientDefined K L σ)
    (q : ℚ) (hq : q ≠ 0)
    (hRelative :
      letI := relativeIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L)) :=
        hRelativeDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L) σ) :=
        hRelativeDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L) σ = q)
    (hPrincipal :
      letI := relativeIdeleMulDistribMulAction K L
      letI := principalIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L)) :=
        hPrincipalDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L) σ) :=
        hPrincipalDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L) σ =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) :
    letI := ideleClassMulDistribMulAction K L
    ∃ hC :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)
          _ _ _ _ σ hC.1 hC.2 =
        (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
  let := relativeIdeleMulDistribMulAction K L
  let := principalIdeleMulDistribMulAction K L
  let := ideleClassMulDistribMulAction K L
  let : Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L)) :=
    hRelativeDefined.1
  let : Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) σ) :=
    hRelativeDefined.2
  let : Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L)) :=
    hPrincipalDefined.1
  let : Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ) :=
    hPrincipalDefined.2
  obtain ⟨hC, hmul⟩ :=
    ideleClassHerbrandQuotientDefined_of_principal_relative
      K L σ hgen
  have hcard :
      (Fintype.card (L ≃ₐ[K] L) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfactor :
      q / (Fintype.card (L ≃ₐ[K] L) : ℚ) ≠ 0 :=
    div_ne_zero hq hcard
  refine ⟨hC, ?_⟩
  apply mul_left_cancel₀ hfactor
  calc
    (q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) *
          @herbrandQuotient
            (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)
            _ _ _ _ σ hC.1 hC.2 =
        q := by
      rw [← hPrincipal, ← hmul, hRelative]
    _ =
        (q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) *
          (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
      rw [div_mul_cancel₀ q hcard]

omit [NumberField L] in

theorem card_le_ideleClassNorm_index_of_relative_principal_values
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hRelativeDefined :
      RelativeIdeleHerbrandQuotientDefined K L σ)
    (hPrincipalDefined :
      PrincipalIdeleHerbrandQuotientDefined K L σ)
    (q : ℚ) (hq : q ≠ 0)
    (hRelative :
      letI := relativeIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L)) :=
        hRelativeDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L) σ) :=
        hRelativeDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L) σ = q)
    (hPrincipal :
      letI := relativeIdeleMulDistribMulAction K L
      letI := principalIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L)) :=
        hPrincipalDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L) σ) :=
        hPrincipalDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L) σ =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) :
    Fintype.card (L ≃ₐ[K] L) ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index := by
  let := relativeIdeleMulDistribMulAction K L
  let := principalIdeleMulDistribMulAction K L
  let := ideleClassMulDistribMulAction K L
  obtain ⟨hC, hCvalue⟩ :=
    ideleClass_herbrandQuotient_eq_card_of_relative_principal_values
      K L σ hgen hRelativeDefined hPrincipalDefined
        q hq hRelative hPrincipal
  let : Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L)) :=
    hC.1
  let : Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) σ) :=
    hC.2
  rw [ideleClassNorm_index_eq_herbrandH0_card K L]
  apply
    le_herbrandH0_card_of_herbrandQuotient_eq_nat
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.ClassGroup K L)
      σ (Fintype.card (L ≃ₐ[K] L))
  simpa using hCvalue

omit [NumberField L] in

theorem finrank_le_ideleClassNorm_index_of_relative_principal_values
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hRelativeDefined :
      RelativeIdeleHerbrandQuotientDefined K L σ)
    (hPrincipalDefined :
      PrincipalIdeleHerbrandQuotientDefined K L σ)
    (q : ℚ) (hq : q ≠ 0)
    (hRelative :
      letI := relativeIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L)) :=
        hRelativeDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L) σ) :=
        hRelativeDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L) σ = q)
    (hPrincipal :
      letI := relativeIdeleMulDistribMulAction K L
      letI := principalIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L)) :=
        hPrincipalDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L) σ) :=
        hPrincipalDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L) σ =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) :
    Module.finrank K L ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index := by
  simpa only [Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank K L] using
    card_le_ideleClassNorm_index_of_relative_principal_values
      K L σ hgen hRelativeDefined hPrincipalDefined
        q hq hRelative hPrincipal
end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedUnramifiedFrobeniusFixed
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

theorem padicCompletedUnramifiedWittRing_frobenius_fixed_iff
    (p : ℕ) [Fact p.Prime]
    (x : padicCompletedUnramifiedWittRing p) :
    WittVector.frobenius x = x ↔
      ∃ z : ℤ_[p],
        padicIntToCompletedUnramifiedWittRing p z = x := by
  constructor
  · intro hx
    have hcoeffPow (n : ℕ) :
        (x.coeff n) ^ p = x.coeff n := by
      rw [← WittVector.coeff_frobenius_charP]
      exact congrArg (fun y : padicCompletedUnramifiedWittRing p ↦ y.coeff n) hx
    have hcoeffInt (n : ℕ) :
        ∃ a : ℤ, (a : AlgebraicClosure (ZMod p)) = x.coeff n := by
      apply
        (mem_bot_iff_intCast p (AlgebraicClosure (ZMod p))).1
      exact
        (Subfield.mem_bot_iff_pow_eq_self
          (AlgebraicClosure (ZMod p)) p).2
          (hcoeffPow n)
    let c : ℕ → ℤ := fun n ↦ Classical.choose (hcoeffInt n)
    let y : WittVector p (ZMod p) :=
      WittVector.mk p (fun n ↦ (c n : ZMod p))
    refine ⟨WittVector.equiv p y, ?_⟩
    apply WittVector.ext
    intro n
    change
      (WittVector.map
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
          ((WittVector.equiv p).symm (WittVector.equiv p y))).coeff n =
        x.coeff n
    rw [WittVector.map_coeff, RingEquiv.symm_apply_apply]
    change
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
          (c n : ZMod p) = x.coeff n
    calc
      _ = (c n : AlgebraicClosure (ZMod p)) := by
        simp only [map_intCast]
      _ = x.coeff n := by
        simpa only [c] using
          (Classical.choose_spec (hcoeffInt n))
  · rintro ⟨z, rfl⟩
    exact padicIntToCompletedUnramifiedWittRing_frobenius p z

theorem padicCompletedUnramifiedFrobenius_fixed_iff
    (p : ℕ) [Fact p.Prime]
    (x : padicCompletedUnramifiedField p) :
    padicCompletedUnramifiedFrobenius p x = x ↔
      ∃ q : ℚ_[p],
        algebraMap ℚ_[p] (padicCompletedUnramifiedField p) q = x := by
  let W := padicCompletedUnramifiedWittRing p
  let E := padicCompletedUnramifiedField p
  let φ := padicCompletedUnramifiedFrobenius p
  constructor
  · intro hx
    obtain ⟨a, b, hb, hab⟩ :=
      IsFractionRing.div_surjective (A := W) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨m, u, hbu⟩ :=
      WittVector.exists_eq_pow_p_mul' b hb0
    let c : W := a * (u⁻¹ : Wˣ)
    have hpW : (p : W) ≠ 0 := by
      exact
        WittVector.p_nonzero p
          (AlgebraicClosure (ZMod p))
    have hpE :
        algebraMap W E ((p : W) ^ m) ≠ 0 := by
      simpa only [map_zero] using
        (IsFractionRing.injective W E).ne
          (pow_ne_zero m hpW)
    have huE :
        algebraMap W E (u : W) ≠ 0 := by
      simpa only [map_zero] using
        (IsFractionRing.injective W E).ne u.ne_zero
    have hbE :
        algebraMap W E b ≠ 0 := by
      simpa only [map_zero] using
        (IsFractionRing.injective W E).ne hb0
    have hclear :
        algebraMap W E c =
          algebraMap W E ((p : W) ^ m) * x := by
      rw [show
        algebraMap W E c =
            algebraMap W E a *
              (algebraMap W E (u : W))⁻¹ by
          simp only [c, map_mul, map_units_inv]]
      rw [← div_eq_mul_inv]
      apply (div_eq_iff huE).2
      have habMul :
          algebraMap W E a =
            x * algebraMap W E b :=
        (div_eq_iff hbE).1 hab
      rw [hbu, map_mul] at habMul
      calc
        algebraMap W E a =
            x *
              (algebraMap W E ((p : W) ^ m) *
                algebraMap W E (u : W)) :=
          habMul
        _ =
            (algebraMap W E ((p : W) ^ m) * x) *
              algebraMap W E (u : W) := by
          ac_rfl
    have hpBase :
        algebraMap W E (p : W) =
          algebraMap ℚ_[p] E (p : ℚ_[p]) := by
      calc
        algebraMap W E (p : W) =
            algebraMap W E
              (padicIntToCompletedUnramifiedWittRing p
                (p : ℤ_[p])) := by
          exact congrArg (algebraMap W E)
            (map_natCast
              (padicIntToCompletedUnramifiedWittRing p) p).symm
        _ =
            algebraMap ℚ_[p] E
              (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) :=
          (padicCompletedUnramifiedField_algebraMap_padicInt
            p (p : ℤ_[p])).symm
        _ = algebraMap ℚ_[p] E (p : ℚ_[p]) := by
          exact congrArg (algebraMap ℚ_[p] E)
            (map_natCast (algebraMap ℤ_[p] ℚ_[p]) p)
    have hpowBridge :
        algebraMap W E ((p : W) ^ m) =
          (p : E) ^ m := by
      calc
        algebraMap W E ((p : W) ^ m) =
            (algebraMap W E (p : W)) ^ m :=
          map_pow (algebraMap W E) (p : W) m
        _ = (algebraMap ℚ_[p] E (p : ℚ_[p])) ^ m := by
          rw [hpBase]
        _ = (p : E) ^ m := by
          rw [map_natCast]
    have hpowFixed :
        φ (algebraMap W E ((p : W) ^ m)) =
          algebraMap W E ((p : W) ^ m) := by
      have hbase :
          algebraMap W E ((p : W) ^ m) =
            algebraMap ℚ_[p] E ((p : ℚ_[p]) ^ m) := by
        calc
          algebraMap W E ((p : W) ^ m) =
              (p : E) ^ m :=
            hpowBridge
          _ =
              algebraMap ℚ_[p] E ((p : ℚ_[p]) ^ m) := by
            rw [map_pow, map_natCast]
      rw [hbase]
      exact φ.commutes ((p : ℚ_[p]) ^ m)
    have hcFieldFixed :
        φ (algebraMap W E c) = algebraMap W E c := by
      rw [hclear, map_mul, hpowFixed, hx]
    have hcFixed : WittVector.frobenius c = c := by
      apply IsFractionRing.injective W E
      rw [← padicCompletedUnramifiedFrobenius_algebraMap_witt]
      exact hcFieldFixed
    obtain ⟨z, hz⟩ :=
      (padicCompletedUnramifiedWittRing_frobenius_fixed_iff
        p c).1 hcFixed
    refine
      ⟨algebraMap ℤ_[p] ℚ_[p] z / (p : ℚ_[p]) ^ m, ?_⟩
    rw [map_div₀ (algebraMap ℚ_[p] E),
      padicCompletedUnramifiedField_algebraMap_padicInt]
    simp only [map_pow, map_natCast]
    have hpE' : (p : E) ^ m ≠ 0 := by
      rw [← hpowBridge]
      exact hpE
    have hclear' :
        algebraMap W E c =
          (p : E) ^ m * x := by
      rw [← hpowBridge]
      exact hclear
    rw [hz]
    exact (div_eq_iff hpE').2 (by
      simpa only [mul_comm] using hclear')
  · rintro ⟨q, rfl⟩
    exact (padicCompletedUnramifiedFrobenius p).commutes q

end LubinTate

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
section
noncomputable section

open scoped ValuativeRel

namespace LocalFieldTheory
namespace DiscreteValuationField
namespace Examples
namespace Qp

universe u v

theorem padicDVRValuation_isEquiv_valuativeRelValuation
    (p : ℕ) [Fact p.Prime] :
    (padicDVRValuation p).IsEquiv
      (ValuativeRel.valuation ℚ_[p]) := by
  apply Valuation.isEquiv_of_val_le_one
  intro a
  have hcanonical :
      ValuativeRel.valuation ℚ_[p] a ≤ 1 ↔ ‖a‖ ≤ 1 := by
    simpa only [Valuation.mem_integer_iff] using
      LocalFieldTheory.Padic.integer_mem_iff_norm_le_one p a
  exact
    (LocalFieldTheory.DiscreteValuationField.LocalField.padicDVRValuation_le_one_iff_norm_le_one
      p a).trans
      hcanonical.symm

theorem padicLocalField_valuation_isEquiv_valuativeRelValuation
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).toCompleteDVF.valuation.IsEquiv
      (ValuativeRel.valuation ℚ_[p]) := by
  change
    (padicDVRValuation p).IsEquiv
      (ValuativeRel.valuation ℚ_[p])
  exact padicDVRValuation_isEquiv_valuativeRelValuation p

theorem padicLocalField_valuation_isEquiv_localCompleteDVF
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).toCompleteDVF.valuation.IsEquiv
      (LocalFieldTheory.localCompleteDVF ℚ_[p]).valuation := by
  rw [LocalFieldTheory.localCompleteDVF_valuation_eq]
  exact padicLocalField_valuation_isEquiv_valuativeRelValuation p

theorem localCompleteDVF_valuation_isEquiv_padicLocalField
    (p : ℕ) [Fact p.Prime] :
    (LocalFieldTheory.localCompleteDVF ℚ_[p]).valuation.IsEquiv
      (padicLocalField p).toCompleteDVF.valuation :=
  (padicLocalField_valuation_isEquiv_localCompleteDVF p).symm

theorem padicLocalFieldValuation_hasExtension_of_localCompleteDVF
    (p : ℕ) [Fact p.Prime]
    {E : Type u} [Field E] [Algebra ℚ_[p] E]
    {Gamma : Type v} [LinearOrderedCommGroupWithZero Gamma]
    (wE : Valuation E Gamma)
    [(LocalFieldTheory.localCompleteDVF ℚ_[p]).valuation.HasExtension wE] :
    (padicLocalField p).toCompleteDVF.valuation.HasExtension wE :=
  ValuationTheory.DiscreteValuationField.ValuedExtension.hasExtension_of_isEquiv_base
    (padicLocalField_valuation_isEquiv_localCompleteDVF p)

theorem localCompleteDVFValuation_hasExtension_of_padicLocalField
    (p : ℕ) [Fact p.Prime]
    {E : Type u} [Field E] [Algebra ℚ_[p] E]
    {Gamma : Type v} [LinearOrderedCommGroupWithZero Gamma]
    (wE : Valuation E Gamma)
    [(padicLocalField p).toCompleteDVF.valuation.HasExtension wE] :
    (LocalFieldTheory.localCompleteDVF ℚ_[p]).valuation.HasExtension wE :=
  ValuationTheory.DiscreteValuationField.ValuedExtension.hasExtension_of_isEquiv_base
    (localCompleteDVF_valuation_isEquiv_padicLocalField p)

end Qp
end Examples
end DiscreteValuationField
end LocalFieldTheory
end
end

