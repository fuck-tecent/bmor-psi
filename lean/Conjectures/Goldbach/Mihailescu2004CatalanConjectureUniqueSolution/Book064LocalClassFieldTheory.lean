import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book058LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book060LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book061LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedComparison
section

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open RamificationTheory.HilbertRamification.ValuationSubring

abbrev absoluteGalois (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

abbrev abstractBase (K : Type) [Field K] :
    ClosedSubgroup (absoluteGalois K) :=
  intrinsicAbstractBase K

noncomputable def finiteResidueAbstractBase
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    DegreeData.FiniteResidueAbstractField (localResidueDatum K) :=
  (intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField (localResidueDatum K)

section BaseResidueDegree

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem intrinsicFiniteAbstractBase_residueDegree_eq_one :
    ((intrinsicFiniteAbstractBase K).residueDegree (localResidueDatum K) : ℕ) = 1 := by
  rw [intrinsicFiniteAbstractBase_eq_base,
    FiniteAbstractField.base_residueDegree]
  rfl

theorem finiteResidueAbstractBase_residueDegree_eq_one :
    ((finiteResidueAbstractBase K).residueDegree : ℕ) = 1 := by
  change ((intrinsicFiniteAbstractBase K).residueDegree (localResidueDatum K) : ℕ) = 1
  exact intrinsicFiniteAbstractBase_residueDegree_eq_one K

end BaseResidueDegree

section BaseFrobeniusLift

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

noncomputable def abstractBaseFrobeniusLift :
    (abstractBase K).toSubgroup :=
  Classical.choose
    ((localResidueDatum K).normalizedDegree_surjective
      (finiteResidueAbstractBase K)
      (Multiplicative.ofAdd (1 : ZHat)))

theorem abstractBaseFrobeniusLift_normalizedDegree :
    (localResidueDatum K).normalizedDegree
        (finiteResidueAbstractBase K)
        (abstractBaseFrobeniusLift K) =
      Multiplicative.ofAdd (1 : ZHat) :=
  Classical.choose_spec
    ((localResidueDatum K).normalizedDegree_surjective
      (finiteResidueAbstractBase K)
      (Multiplicative.ofAdd (1 : ZHat)))

theorem abstractBaseFrobeniusLift_degree :
    localResidueDegree K (abstractBaseFrobeniusLift K).1 =
      Multiplicative.ofAdd (1 : ZHat) := by
  apply Multiplicative.ext
  have h :=
    (localResidueDatum K).residueDegree_nsmul_normalizedDegree
      (finiteResidueAbstractBase K)
      (abstractBaseFrobeniusLift K)
  rw [finiteResidueAbstractBase_residueDegree_eq_one K, one_nsmul,
    abstractBaseFrobeniusLift_normalizedDegree K] at h
  exact h.symm

theorem localSeparableResidueAlgAction_eq_frobenius_of_degree_one
    (sigma : Gal((SeparableClosure K) / K))
    (hsigma : localResidueDegree K sigma =
      Multiplicative.ofAdd (1 : ZHat)) :
    localSeparableResidueAlgAction K sigma =
      FiniteField.frobeniusAlgEquivOfAlgebraic
        (decompositionResidueField K (localSeparableValuationSubring K))
        (selectedResidueField (localSeparableValuationSubring K)) := by
  let k := decompositionResidueField K (localSeparableValuationSubring K)
  let Omega := selectedResidueField (localSeparableValuationSubring K)
  let rho := localSeparableResidueAlgAction K sigma
  change residueAbsoluteDegreeIn k Omega rho =
      Multiplicative.ofAdd (1 : ZHat) at hsigma
  calc
    rho = residueAbsoluteFrobenius k Omega
        (residueAbsoluteDegreeIn k Omega rho) :=
      ((residueAbsoluteFrobeniusEquivIn k Omega).apply_symm_apply rho).symm
    _ = residueAbsoluteFrobenius k Omega
        (Multiplicative.ofAdd (1 : ZHat)) := by rw [hsigma]
    _ = FiniteField.frobeniusAlgEquivOfAlgebraic k Omega :=
      residueAbsoluteFrobenius_one k Omega

end BaseFrobeniusLift

section

variable (K L : Type)
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K)
    (ValuativeRel.valuation L)]

noncomputable instance comparisonIntegerRingIsIntegralClosure :
    IsIntegralClosure 𝒪[L] 𝒪[K] L :=
  localCompleteDVF_integerRing_isIntegralClosure K L

noncomputable instance finiteGaloisLocalField_integerRing_moduleFinite :
    Module.Finite 𝒪[K] 𝒪[L] :=
  localCompleteDVF_integerRing_moduleFinite K L

variable
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]

variable (i : L →ₐ[K] SeparableClosure K)

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [IsGalois K L]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in

theorem localSeparableValuationSubring_comap_embedding
    [Algebra.IsSeparable K L] :
    (localSeparableValuationSubring K).comap i.toRingHom =
      (ValuativeRel.valuation L).valuationSubring := by
  let A := localSeparableValuationSubring K
  let B := A.comap i.toRingHom
  let C := (ValuativeRel.valuation L).valuationSubring
  have hBext : (localCompleteDVF K).valuation.HasExtension B.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change i (algebraMap K L x) ∈ A ↔
      x ∈ (localCompleteDVF K).valuation.valuationSubring
    rw [i.commutes]
    exact localSeparableValuationSubring_pullback K x
  have hCext : (localCompleteDVF K).valuation.HasExtension C.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
      (localCompleteDVF K).valuation x ≤ 1
    rw [Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    rfl
  obtain ⟨target, htarget, _hintegral, _hFundamental⟩ :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := K) (L := L) (localCompleteDVF K)
  let : IsScalarTower (localCompleteDVF K).valuationSubring
      target.valuationSubring L :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
      (localCompleteDVF K).valuation target.valuation
  have hB : target.valuation.valuationSubring = B :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      (localCompleteDVF K) target B
  have hC : target.valuation.valuationSubring = C :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      (localCompleteDVF K) target C
  exact hB.symm.trans hC

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in

noncomputable def finiteGaloisResidueEmbeddingOfEmbedding :
    𝓀[L] →+*
      selectedResidueField (localSeparableValuationSubring K) := by
  letI : Algebra L (SeparableClosure K) := i.toRingHom.toAlgebra
  have h := congrArg ValuationSubring.toSubring
    (localSeparableValuationSubring_comap_embedding K L i)
  change ((localSeparableValuationSubring K).comap i.toRingHom).toSubring =
    (ValuativeRel.valuation L).integer at h
  letI : IsLocalRing ((localSeparableValuationSubring K).comap i.toRingHom).toSubring := by
    change IsLocalRing ((localSeparableValuationSubring K).comap i.toRingHom)
    infer_instance
  let e : (ValuativeRel.valuation L).integer ≃+*
      ((localSeparableValuationSubring K).comap i.toRingHom).toSubring :=
    RingEquiv.subringCongr h.symm
  exact (valuationSubringComapResidueMap
      (F := L) (localSeparableValuationSubring K)).comp
    (IsLocalRing.ResidueField.mapEquiv e).toRingHom

omit [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in

@[simp] theorem finiteGaloisResidueEmbeddingOfEmbedding_residue
    (x : 𝒪[L]) :
    finiteGaloisResidueEmbeddingOfEmbedding K L i
        (IsLocalRing.residue 𝒪[L] x) =
      IsLocalRing.residue (localSeparableValuationSubring K)
        (⟨i (x : L), by
          have hx : (x : L) ∈
              (localSeparableValuationSubring K).comap i.toRingHom := by
            rw [localSeparableValuationSubring_comap_embedding K L i]
            exact x.property
          exact hx⟩ : localSeparableValuationSubring K) := by
  simp only [finiteGaloisResidueEmbeddingOfEmbedding]
  rfl

omit [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in

theorem finiteGaloisResidueEmbeddingOfEmbedding_equivariant
    (τ : (abstractBase K).toSubgroup) (x : 𝓀[L]) :
    finiteGaloisResidueEmbeddingOfEmbedding K L i
        (galoisGroupResidueAlgEquivOfIsIntegralClosure K L
          (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
            (QuotientGroup.mk τ)) x) =
      localSeparableResidueAlgAction K τ.1
        (finiteGaloisResidueEmbeddingOfEmbedding K L i x) := by
  let A := localSeparableValuationSubring K
  let σ : Gal(L / K) :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
      (QuotientGroup.mk τ)
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  let jO : 𝒪[L] → A := fun y =>
    ⟨i (y : L), by
      have hy : (y : L) ∈ A.comap i.toRingHom := by
        rw [localSeparableValuationSubring_comap_embedding K L i]
        exact y.property
      exact hy⟩
  let σa : 𝒪[L] :=
    galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ a
  let aA : A := jO a
  let σaA : A := jO σa
  let τD : decompositionGroup K A :=
    toDecompositionGroupOfEqTop K A
      (localSeparableDecompositionGroup_eq_top K) τ.1
  have hσaA : σaA = τD • aA := by
    apply Subtype.ext
    exact finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
      K L i τ (a : L)
  calc
    finiteGaloisResidueEmbeddingOfEmbedding K L i
        (galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ
          (IsLocalRing.residue 𝒪[L] a)) =
      finiteGaloisResidueEmbeddingOfEmbedding K L i
        (IsLocalRing.residue 𝒪[L] σa) := by
          congr 1
    _ = IsLocalRing.residue A σaA := by
      simpa only [jO, σaA] using
        finiteGaloisResidueEmbeddingOfEmbedding_residue K L i σa
    _ = IsLocalRing.residue A (τD • aA) := by rw [hσaA]
    _ = localSeparableResidueAlgAction K τ.1
        (IsLocalRing.residue A aA) := by
      change IsLocalRing.residue A (τD • aA) =
        residueAlgActionOfEqTop K A
          (localSeparableDecompositionGroup_eq_top K) τ.1
            (IsLocalRing.residue A aA)
      exact (decompositionGroupResidueAction_residue
        (K := K) A τD aA).symm
    _ = localSeparableResidueAlgAction K τ.1
        (finiteGaloisResidueEmbeddingOfEmbedding K L i
          (IsLocalRing.residue 𝒪[L] a)) := by
      rw [finiteGaloisResidueEmbeddingOfEmbedding_residue]

theorem finiteGaloisAbstractExtensionOfEmbedding_isUnramified :
    (finiteGaloisAbstractExtensionOfEmbedding K L i).IsUnramified
      (localResidueDatum K) := by
  apply ((finiteGaloisAbstractExtensionOfEmbedding K L i).isUnramified_iff_inertia_le
    (localResidueDatum K)).2
  intro g hg
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Omega := selectedResidueField A
  let τ : (abstractBase K).toSubgroup := ⟨g, hg.1⟩
  let q : Gal(L / K) :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
      (QuotientGroup.mk τ)
  have hdegree : localResidueDegree K g = 1 := hg.2
  have hdegree' :
      residueAbsoluteDegreeIn k Omega
        (localSeparableResidueAlgAction K g) = 1 := hdegree
  have hlocal :
      localSeparableResidueAlgAction K g = 1 := by
    calc
      localSeparableResidueAlgAction K g =
          residueAbsoluteFrobenius k Omega
            (residueAbsoluteDegreeIn k Omega
              (localSeparableResidueAlgAction K g)) :=
        ((residueAbsoluteFrobeniusEquivIn k Omega).apply_symm_apply
          (localSeparableResidueAlgAction K g)).symm
      _ = residueAbsoluteFrobenius k Omega 1 := by rw [hdegree']
      _ = 1 := map_one _
  have hresidue :
      galoisGroupResidueAlgEquivOfIsIntegralClosure K L q = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (finiteGaloisResidueEmbeddingOfEmbedding K L i).injective
    rw [finiteGaloisResidueEmbeddingOfEmbedding_equivariant K L i τ x]
    change localSeparableResidueAlgAction K g
        (finiteGaloisResidueEmbeddingOfEmbedding K L i x) =
      finiteGaloisResidueEmbeddingOfEmbedding K L i x
    rw [hlocal]
    rfl
  have hq : q = 1 := by
    apply
      galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation
        K L
    rw [map_one]
    exact hresidue
  change g ∈
    (finiteGaloisFieldRangeOfEmbedding K L i).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  rcases hz with ⟨x, rfl⟩
  have hrestrict :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
      K L i τ x
  change i (q x) = g (i x) at hrestrict
  rw [hq] at hrestrict
  exact hrestrict.symm

section AbstractUnramifiedFrobenius

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in
theorem finiteGaloisResidueBaseExtension_normal :
    (extensionSubgroup (finiteResidueAbstractBase K).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below).Normal :=
  (finiteGaloisAbstractExtensionOfEmbedding K L i).normal

noncomputable local instance instanceUnramifiedComparison1FiniteGaloisResidueBaseExtension_normal :
    CatalanProofSupport.instanceType (@finiteGaloisResidueBaseExtension_normal) := @finiteGaloisResidueBaseExtension_normal


theorem finiteGaloisAbstractUnramifiedFrobenius_eq_arithmeticFrobenius :
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
        ((localResidueDatum K).unramifiedFrobenius
          (finiteResidueAbstractBase K)
          (finiteGaloisAbstractExtensionOfEmbedding K L i).field
          (finiteGaloisAbstractExtensionOfEmbedding K L i).below) =
      arithmeticFrobeniusOfUnramifiedValuation K L := by
  let phi := abstractBaseFrobeniusLift K
  let q : Gal(L / K) :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
      (QuotientGroup.mk phi)
  have hselected :
      localSeparableResidueAlgAction K phi.1 =
        FiniteField.frobeniusAlgEquivOfAlgebraic
          (decompositionResidueField K
            (localSeparableValuationSubring K))
          (selectedResidueField
            (localSeparableValuationSubring K)) :=
    localSeparableResidueAlgAction_eq_frobenius_of_degree_one K phi.1
      (abstractBaseFrobeniusLift_degree K)
  have hcard :
      Nat.card
          (decompositionResidueField K
            (localSeparableValuationSubring K)) =
        Nat.card 𝓀[K] :=
    (Nat.card_congr
      (localBaseResidueEquivDecompositionResidue K).toEquiv).symm
  have hresidue :
      galoisGroupResidueAlgEquivOfIsIntegralClosure K L q =
        galoisGroupResidueAlgEquivOfIsIntegralClosure K L
          (arithmeticFrobeniusOfUnramifiedValuation K L) := by
    apply AlgEquiv.ext
    intro x
    apply (finiteGaloisResidueEmbeddingOfEmbedding K L i).injective
    rw [finiteGaloisResidueEmbeddingOfEmbedding_equivariant K L i phi x,
      hselected]
    simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    rw [galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply,
      map_pow, ← Nat.card_eq_fintype_card, hcard]
  have hq : q = arithmeticFrobeniusOfUnramifiedValuation K L := by
    apply
      galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation
        K L
    exact hresidue
  change q = arithmeticFrobeniusOfUnramifiedValuation K L
  exact hq

end AbstractUnramifiedFrobenius

end

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldLocalData
section

noncomputable section

namespace LocalClassFieldTheory

open scoped NNReal Pointwise ValuativeRel
open ClassFormation LocalFieldTheory RamificationTheory CyclicCohomology
open RamificationTheory.HilbertRamification.ValuationSubring

abbrev finiteFixedField
    (K : Type) [Field K]
    (H : FiniteAbstractField (Gal(SeparableClosure K / K))) :
    Type :=
  abstractFixedField K (SeparableClosure K) H.field

local instance finiteFixedFieldSeparableClosureAlgebra
    (K : Type) [Field K]
    (H : FiniteAbstractField (Gal(SeparableClosure K / K))) :
    Algebra (finiteFixedField K H)
      (SeparableClosure (finiteFixedField K H)) :=
  (separableClosure (finiteFixedField K H)
    (AlgebraicClosure (finiteFixedField K H))).algebra

abbrev valuationSubringEquivOfComapEq
    {L M : Type} [Field L] [Field M]
    (A : ValuationSubring M) (B : ValuationSubring L)
    (e : L ≃+* M) (h : B = A.comap e.toRingHom) :
    B ≃+* A where
  toFun x := ⟨e x, by
    change (x : L) ∈ A.comap e.toRingHom
    rw [← h]
    exact x.property⟩
  invFun y := ⟨e.symm y, by
    rw [h]
    change e (e.symm y) ∈ A
    simp⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp
  map_mul' x y := by
    ext
    simp
  map_add' x y := by
    ext
    simp

theorem semilinearConjugate_commutes
    {k k' Omega Omega' : Type}
    [Field k] [Field k'] [Field Omega] [Field Omega']
    [Algebra k Omega] [Algebra k' Omega']
    (tau : k ≃+* k') (e : Omega ≃+* Omega')
    (he :
      ∀ x : k,
        e (algebraMap k Omega x) =
          algebraMap k' Omega' (tau x))
    (sigma : Omega ≃ₐ[k] Omega) (x : k') :
    e (sigma (e.symm (algebraMap k' Omega' x))) =
      algebraMap k' Omega' x := by
  have hpre :
      e.symm (algebraMap k' Omega' x) =
        algebraMap k Omega (tau.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, tau.apply_symm_apply]
  rw [hpre, sigma.commutes, he, tau.apply_symm_apply]

set_option maxHeartbeats 4500000 in

theorem localHenselianValuation_valuationAt_abstractFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (Gal(SeparableClosure K / K)))
    (x : (abstractFixedField K (SeparableClosure K) H.field)ˣ) :
    letI : FiniteDimensional K
        (abstractFixedField K (SeparableClosure K) H.field) :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField
        (abstractFixedField K (SeparableClosure K) H.field) :=
      finiteExtensionSpectralNormedField K
        (abstractFixedField K (SeparableClosure K) H.field)
    letI : ValuativeRel
        (abstractFixedField K (SeparableClosure K) H.field) :=
      finiteExtensionSpectralValuativeRel K
        (abstractFixedField K (SeparableClosure K) H.field)
    letI : IsNonarchimedeanLocalField
        (abstractFixedField K (SeparableClosure K) H.field) :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K
        (abstractFixedField K (SeparableClosure K) H.field)
    ((((localHenselianValuation K).valuationAt H
          (abstractFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) H.field (Additive.ofMul x))) :
        (localHenselianValuation K).valueGroup) : ZHat) =
      Int.castRingHom ZHat
        (IsNonarchimedeanLocalField.valuationMap
          (abstractFixedField K (SeparableClosure K) H.field)
          (Additive.ofMul x)) := by
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  let : ValuativeRel F := finiteExtensionSpectralValuativeRel K F
  let : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  let : Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation F) :=
    finiteExtensionSpectralValuation_hasExtension K F
  let hIntegralClosure : IsIntegralClosure 𝒪[F] 𝒪[K] F :=
    localCompleteDVF_integerRing_isIntegralClosure K F
  let a :=
    abstractFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H.field (Additive.ofMul x)
  let f := Module.finrank 𝓀[K] 𝓀[F]
  let z :=
    Int.castRingHom ZHat
      (IsNonarchimedeanLocalField.valuationMap F (Additive.ofMul x))
  have hdegree :
      (H.residueDegree (localResidueDatum K) : ℕ) = f := by
    have hdegreeRaw :=
      localResidueDatum_residueDegree_eq_residueFinrank K H
    exact hdegreeRaw.trans (localHenselianFiniteRank _ _)
  have hnorm :
      (localHenselianValuation K).normCompositeAt H a =
        f • z := by
    change localBaseValuation K
        (normToBase
          (galoisAmbientUnitsRep K (SeparableClosure K)) H.field a) =
      f • z
    rw [show a =
      abstractFixedFieldUnitsEquivGaloisFixed
        K (SeparableClosure K) H.field (Additive.ofMul x) from rfl]
    rw [localBaseValuation_normToBase_abstractFixedFieldUnit]
    change Int.castRingHom ZHat
        (IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul (normUnits K F x))) =
      f • Int.castRingHom ZHat
        (IsNonarchimedeanLocalField.valuationMap F
          (Additive.ofMul x))
    have hnormInt :=
      @v_normUnits_eq_residue_finrank_mul_of_isSeparable
        K F _ _ _ _ _ _ _ _ _ _ _ _ hIntegralClosure x
    have hnormInt' : IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul (normUnits K F x)) =
      (f : Int) *
        IsNonarchimedeanLocalField.valuationMap F (Additive.ofMul x) := by
      simp only [IsNonarchimedeanLocalField.valuationMap_apply, f]
      convert hnormInt using 1 <;> congr 2 <;> exact localHenselianFiniteRank _ _
    rw [hnormInt', ← map_nsmul]
    rfl
  have hnorm' :
      (localHenselianValuation K).normCompositeAt H a =
        (H.residueDegree (localResidueDatum K) : ℕ) • z := by
    rw [hdegree]
    exact hnorm
  rw [(localHenselianValuation K).valuationAt_coe]
  change zHatDivide (H.residueDegree (localResidueDatum K) : ℕ)
      (H.residueDegree (localResidueDatum K)).pos
      ((localHenselianValuation K).normCompositeAtInResidueImage H a) = z
  have hsub :
      (localHenselianValuation K).normCompositeAtInResidueImage H a =
        ⟨zHatMulNat (H.residueDegree (localResidueDatum K) : ℕ) z,
          ⟨z, rfl⟩⟩ := by
    apply Subtype.ext
    change (localHenselianValuation K).normCompositeAt H a =
      zHatMulNat (H.residueDegree (localResidueDatum K) : ℕ) z
    simpa only [zHatMulNat_apply] using hnorm'
  exact (congrArg (zHatDivide (H.residueDegree (localResidueDatum K) : ℕ)
      (H.residueDegree (localResidueDatum K)).pos) hsub).trans
    (zHatDivide_zHatMulNat (H.residueDegree (localResidueDatum K) : ℕ)
      (H.residueDegree (localResidueDatum K)).pos z)

theorem localSeparableValuationSubring_eq_comap_finiteExtensionEquiv
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable
        K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      localSeparableValuationSubring F =
        (localSeparableValuationSubring K).comap e.toRingHom := by
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  let : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      K F (SeparableClosure K)
  let : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e
  let A := localSeparableValuationSubring K
  let B := A.comap e.toRingHom
  have hcomap :
      A.comap i.toRingHom =
        (ValuativeRel.valuation F).valuationSubring :=
    localSeparableValuationSubring_comap_embedding K F i
  have hBext :
      (localCompleteDVF F).valuation.HasExtension B.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change e (algebraMap F (SeparableClosure F) x) ∈ A ↔
      x ∈ (localCompleteDVF F).valuation.valuationSubring
    rw [e.commutes]
    change x ∈ A.comap i.toRingHom ↔
      x ∈ (ValuativeRel.valuation F).valuationSubring
    rw [hcomap]
  let : (localCompleteDVF F).valuation.HasExtension B.valuation :=
    hBext
  exact localSeparableValuationSubring_eq_of_hasExtension F B

theorem localSeparableDecompositionGroup_eq_top_finiteExtensionEquiv
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable
        K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ _e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      decompositionGroup F (localSeparableValuationSubring K) = ⊤ := by
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  let : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      K F (SeparableClosure K)
  let : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e
  let A := localSeparableValuationSubring K
  let AF := localSeparableValuationSubring F
  have hAF :
      AF = A.comap e.toRingHom :=
    localSeparableValuationSubring_eq_comap_finiteExtensionEquiv
      K F i e
  have hAFtop :
      decompositionGroup F AF = ⊤ :=
    localSeparableDecompositionGroup_eq_top F
  apply top_unique
  intro sigma _hsigma
  let sigmaF : Gal(SeparableClosure F / F) :=
    AlgEquiv.autCongr e.symm sigma
  have hsigmaF :
      sigmaF • AF = AF := by
    have :
        sigmaF ∈ decompositionGroup F AF := by
      rw [hAFtop]
      trivial
    change sigmaF • AF = AF at this
    exact this
  change sigma • A = A
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have hmem (z : SeparableClosure K) :
      e.symm z ∈ AF ↔ z ∈ A := by
    rw [hAF]
    change e (e.symm z) ∈ A ↔ z ∈ A
    rw [e.apply_symm_apply]
  rw [← hmem (sigma⁻¹ • x), ← hmem x]
  have hx :=
    congrArg
      (fun B : ValuationSubring (SeparableClosure F) =>
        e.symm x ∈ B)
      hsigmaF
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem] at hx
  simpa [sigmaF, AlgEquiv.autCongr_apply] using hx.to_iff

noncomputable abbrev finiteExtensionDecompositionResidueFintype
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable
        K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ _e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      Fintype (decompositionResidueField F
        (localSeparableValuationSubring K)) := by
  letI : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  letI : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      K F (SeparableClosure K)
  letI : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro _e
  let A := localSeparableValuationSubring K
  let C := (ValuativeRel.valuation F).valuationSubring
  have hcomap :
      A.comap (algebraMap F (SeparableClosure K)) = C := by
    change A.comap i.toRingHom =
      (ValuativeRel.valuation F).valuationSubring
    exact localSeparableValuationSubring_comap_embedding K F i
  have htop : decompositionGroup F A = ⊤ :=
    localSeparableDecompositionGroup_eq_top_finiteExtensionEquiv
      K F i _e
  let residueEquiv :
      IsLocalRing.ResidueField C ≃+*
        decompositionResidueField F A :=
    residueFieldEquivDecompositionResidueOfEqTop A C hcomap htop
  letI : Finite (IsLocalRing.ResidueField C) := by
    change Finite 𝓀[F]
    infer_instance
  letI : Fintype (IsLocalRing.ResidueField C) :=
    Fintype.ofFinite _
  exact Fintype.ofEquiv _ residueEquiv.toEquiv

theorem
    localResidueDegree_eq_residueAbsoluteDegreeIn_finiteExtensionEquiv
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable
        K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (sigma : Gal(SeparableClosure F / F)),
      letI : Fintype (decompositionResidueField F
          (localSeparableValuationSubring K)) :=
        finiteExtensionDecompositionResidueFintype K F i e
      localResidueDegree F sigma =
        residueAbsoluteDegreeIn
          (decompositionResidueField F
            (localSeparableValuationSubring K))
          (selectedResidueField
            (localSeparableValuationSubring K))
          (residueAlgActionOfEqTop F
            (localSeparableValuationSubring K)
            (localSeparableDecompositionGroup_eq_top_finiteExtensionEquiv
              K F i e)
            (AlgEquiv.autCongr e sigma)) := by
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  let : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      K F (SeparableClosure K)
  let : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e sigma
  let : Fintype (decompositionResidueField F
      (localSeparableValuationSubring K)) :=
    finiteExtensionDecompositionResidueFintype K F i e
  let A := localSeparableValuationSubring K
  let AF := localSeparableValuationSubring F
  let C := (ValuativeRel.valuation F).valuationSubring
  let kF := IsLocalRing.ResidueField C
  let kA := decompositionResidueField F A
  let kAF := decompositionResidueField F AF
  let OmegaA := selectedResidueField A
  let OmegaF := selectedResidueField AF
  have hAcomap :
      A.comap (algebraMap F (SeparableClosure K)) = C := by
    change A.comap i.toRingHom =
      (ValuativeRel.valuation F).valuationSubring
    exact localSeparableValuationSubring_comap_embedding K F i
  have hAFcomap :
      AF.comap (algebraMap F (SeparableClosure F)) = C := by
    ext x
    exact localSeparableValuationSubring_pullback F x
  have hAtop :
      decompositionGroup F A = ⊤ :=
    localSeparableDecompositionGroup_eq_top_finiteExtensionEquiv
      K F i e
  have hAFtop :
      decompositionGroup F AF = ⊤ :=
    localSeparableDecompositionGroup_eq_top F
  let eA : kF ≃+* kA :=
    residueFieldEquivDecompositionResidueOfEqTop
      A C hAcomap hAtop
  let eAF : kF ≃+* kAF :=
    residueFieldEquivDecompositionResidueOfEqTop
      AF C hAFcomap hAFtop
  let tau : kAF ≃+* kA :=
    eAF.symm.trans eA
  have hAF :
      AF = A.comap e.toRingHom :=
    localSeparableValuationSubring_eq_comap_finiteExtensionEquiv
      K F i e
  let r : AF ≃+* A :=
    valuationSubringEquivOfComapEq A AF e.toRingEquiv hAF
  let eResidue : OmegaF ≃+* OmegaA :=
    IsLocalRing.ResidueField.mapEquiv r
  have hr (x : AF) :
      ((r x : A) : SeparableClosure K) =
        e (x : SeparableClosure F) := by
    rfl
  have heResidue (x : kAF) :
      eResidue (algebraMap kAF OmegaF x) =
        algebraMap kA OmegaA (tau x) := by
    obtain ⟨y, rfl⟩ := eAF.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    rw [residueFieldEquivDecompositionResidueOfEqTop_algebraMap]
    have htau :
        tau (eAF (IsLocalRing.residue C a)) =
          eA (IsLocalRing.residue C a) := by
      simp [tau]
    rw [htau]
    change IsLocalRing.ResidueField.map r
        (IsLocalRing.residue AF _) =
      algebraMap kA OmegaA
        (eA (IsLocalRing.residue C a))
    rw [IsLocalRing.ResidueField.map_residue,
      residueFieldEquivDecompositionResidueOfEqTop_algebraMap]
    congr 1
    apply Subtype.ext
    exact (hr _).trans (e.commutes (a : F))
  let rhoF : OmegaF ≃ₐ[kAF] OmegaF :=
    localSeparableResidueAlgAction F sigma
  let rhoA : OmegaA ≃ₐ[kA] OmegaA :=
    residueAlgActionOfEqTop F A hAtop
      (AlgEquiv.autCongr e sigma)
  let conjugate : OmegaA ≃ₐ[kA] OmegaA :=
    { eResidue.symm.trans (rhoF.toRingEquiv.trans eResidue) with
      commutes' := fun x => by
        change eResidue
            (rhoF (eResidue.symm (algebraMap kA OmegaA x))) =
          algebraMap kA OmegaA x
        have hpre :
            eResidue.symm (algebraMap kA OmegaA x) =
              algebraMap kAF OmegaF (tau.symm x) := by
          apply eResidue.injective
          rw [eResidue.apply_symm_apply, heResidue,
            tau.apply_symm_apply]
        rw [hpre, rhoF.commutes, heResidue,
          tau.apply_symm_apply] }
  have hconjugate : conjugate = rhoA := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := eResidue.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    change eResidue
        (rhoF (eResidue.symm
          (eResidue (IsLocalRing.residue AF a)))) =
      rhoA (eResidue (IsLocalRing.residue AF a))
    rw [eResidue.symm_apply_apply]
    change IsLocalRing.ResidueField.map r
        (residueAlgActionOfEqTop F AF hAFtop sigma
          (IsLocalRing.residue AF a)) =
      residueAlgActionOfEqTop F A hAtop
        (AlgEquiv.autCongr e sigma)
        (IsLocalRing.ResidueField.map r
          (IsLocalRing.residue AF a))
    dsimp only [residueAlgActionOfEqTop]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      decompositionGroupResidueAction_residue,
      IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue,
      decompositionGroupResidueAction_residue]
    congr 1
    apply Subtype.ext
    change e (sigma (a : SeparableClosure F)) =
      AlgEquiv.autCongr e sigma (e (a : SeparableClosure F))
    simp [AlgEquiv.autCongr_apply]
  change residueAbsoluteDegreeIn kAF OmegaF rhoF =
    residueAbsoluteDegreeIn kA OmegaA rhoA
  rw [← hconjugate]
  exact
    (residueAbsoluteDegreeIn_semilinear_conjugation
      kAF OmegaF tau eResidue heResidue rhoF).symm

theorem localResidueDegree_semilinear_conjugation
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (phi : K ≃+* F)
    (e : SeparableClosure K ≃+* SeparableClosure F)
    (he : ∀ x : K,
      e (algebraMap K (SeparableClosure K) x) =
        algebraMap F (SeparableClosure F) (phi x))
    (hvaluation :
      localSeparableValuationSubring K =
        (localSeparableValuationSubring F).comap e.toRingHom)
    (sigma : Gal(SeparableClosure K / K)) :
    let sigmaF : Gal(SeparableClosure F / F) :=
      { e.symm.trans (sigma.toRingEquiv.trans e) with
        commutes' := fun x => by
          change e (sigma (e.symm
            (algebraMap F (SeparableClosure F) x))) =
              algebraMap F (SeparableClosure F) x
          have hpre :
              e.symm (algebraMap F (SeparableClosure F) x) =
                algebraMap K (SeparableClosure K) (phi.symm x) := by
            apply e.injective
            rw [e.apply_symm_apply, he, phi.apply_symm_apply]
          rw [hpre, sigma.commutes, he, phi.apply_symm_apply] }
    localResidueDegree F sigmaF =
      localResidueDegree K sigma := by
  dsimp only
  let AK := localSeparableValuationSubring K
  let AF := localSeparableValuationSubring F
  let CK := (localCompleteDVF K).valuation.valuationSubring
  let CF := (localCompleteDVF F).valuation.valuationSubring
  let kK := IsLocalRing.ResidueField CK
  let kF := IsLocalRing.ResidueField CF
  let kAK := decompositionResidueField K AK
  let kAF := decompositionResidueField F AF
  let OmegaK := selectedResidueField AK
  let OmegaF := selectedResidueField AF
  have hbase (x : K) :
      x ∈ CK ↔ phi x ∈ CF := by
    change
      x ∈ (localCompleteDVF K).valuation.valuationSubring ↔
        phi x ∈ (localCompleteDVF F).valuation.valuationSubring
    rw [← localSeparableValuationSubring_pullback K x,
      ← localSeparableValuationSubring_pullback F (phi x)]
    rw [hvaluation]
    change
      e (algebraMap K (SeparableClosure K) x) ∈ AF ↔
        algebraMap F (SeparableClosure F) (phi x) ∈ AF
    rw [he]
  let rBase : CK ≃+* CF := {
    toFun := fun x =>
      ⟨phi (x : K), (hbase (x : K)).1 x.property⟩
    invFun := fun y =>
      ⟨phi.symm (y : F), (hbase (phi.symm (y : F))).2 (by
        simpa only [phi.apply_symm_apply] using y.property)⟩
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
  let eBaseResidue : kK ≃+* kF :=
    IsLocalRing.ResidueField.mapEquiv rBase
  let r : AK ≃+* AF :=
    valuationSubringEquivOfComapEq AF AK e hvaluation
  let eResidue : OmegaK ≃+* OmegaF :=
    IsLocalRing.ResidueField.mapEquiv r
  have hr (x : AK) :
      ((r x : AF) : SeparableClosure F) =
        e (x : SeparableClosure K) := by
    rfl
  let bK : kK ≃+* kAK :=
    localBaseResidueEquivDecompositionResidue K
  let bF : kF ≃+* kAF :=
    localBaseResidueEquivDecompositionResidue F
  let tau : kAK ≃+* kAF :=
    bK.symm.trans (eBaseResidue.trans bF)
  have heResidue (x : kAK) :
      eResidue (algebraMap kAK OmegaK x) =
        algebraMap kAF OmegaF (tau x) := by
    obtain ⟨y, rfl⟩ := bK.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    rw [localBaseResidueEquivDecompositionResidue_algebraMap]
    have htau :
        tau (bK (IsLocalRing.residue CK a)) =
          bF (eBaseResidue (IsLocalRing.residue CK a)) := by
      simp [tau]
    rw [htau]
    change IsLocalRing.ResidueField.map r
        (IsLocalRing.residue AK _) =
      algebraMap kAF OmegaF
        (bF (IsLocalRing.ResidueField.map rBase
          (IsLocalRing.residue CK a)))
    rw [IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue,
      localBaseResidueEquivDecompositionResidue_algebraMap]
    congr 1
    apply Subtype.ext
    exact (hr _).trans (he (a : K))
  let sigmaF : Gal(SeparableClosure F / F) :=
    { e.symm.trans (sigma.toRingEquiv.trans e) with
      commutes' := fun x => by
        change e (sigma (e.symm
          (algebraMap F (SeparableClosure F) x))) =
            algebraMap F (SeparableClosure F) x
        have hpre :
            e.symm (algebraMap F (SeparableClosure F) x) =
              algebraMap K (SeparableClosure K) (phi.symm x) := by
          apply e.injective
          rw [e.apply_symm_apply, he, phi.apply_symm_apply]
        rw [hpre, sigma.commutes, he, phi.apply_symm_apply] }
  let rhoK : OmegaK ≃ₐ[kAK] OmegaK :=
    localSeparableResidueAlgAction K sigma
  let rhoF : OmegaF ≃ₐ[kAF] OmegaF :=
    localSeparableResidueAlgAction F sigmaF
  let conjugate : OmegaF ≃ₐ[kAF] OmegaF :=
    { eResidue.symm.trans (rhoK.toRingEquiv.trans eResidue) with
      commutes' := fun x => by
        change eResidue
            (rhoK (eResidue.symm (algebraMap kAF OmegaF x))) =
          algebraMap kAF OmegaF x
        have hpre :
            eResidue.symm (algebraMap kAF OmegaF x) =
              algebraMap kAK OmegaK (tau.symm x) := by
          apply eResidue.injective
          rw [eResidue.apply_symm_apply, heResidue,
            tau.apply_symm_apply]
        rw [hpre, rhoK.commutes, heResidue,
          tau.apply_symm_apply] }
  have hconjugate : conjugate = rhoF := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := eResidue.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    change eResidue
        (rhoK (eResidue.symm
          (eResidue (IsLocalRing.residue AK a)))) =
      rhoF (eResidue (IsLocalRing.residue AK a))
    rw [eResidue.symm_apply_apply]
    change IsLocalRing.ResidueField.map r
        (residueAlgActionOfEqTop K AK
          (localSeparableDecompositionGroup_eq_top K) sigma
          (IsLocalRing.residue AK a)) =
      residueAlgActionOfEqTop F AF
        (localSeparableDecompositionGroup_eq_top F) sigmaF
        (IsLocalRing.ResidueField.map r
          (IsLocalRing.residue AK a))
    dsimp only [residueAlgActionOfEqTop]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      decompositionGroupResidueAction_residue,
      IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue,
      decompositionGroupResidueAction_residue]
    congr 1
    apply Subtype.ext
    change e (sigma (a : SeparableClosure K)) =
      sigmaF (e (a : SeparableClosure K))
    simp [sigmaF]
  change residueAbsoluteDegreeIn kAF OmegaF rhoF =
    residueAbsoluteDegreeIn kAK OmegaK rhoK
  rw [← hconjugate]
  exact
    residueAbsoluteDegreeIn_semilinear_conjugation
      kAK OmegaK tau eResidue heResidue rhoK

theorem localSeparableValuationSubring_eq_comap_abstractFixedFieldEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (Gal(SeparableClosure K / K)))
    (e : SeparableClosure (finiteFixedField K H) ≃ₐ[
          finiteFixedField K H] SeparableClosure K) :
    letI : FiniteDimensional K
        (finiteFixedField K H) :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField
        (finiteFixedField K H) :=
      finiteExtensionSpectralNormedField K
        (finiteFixedField K H)
    letI : ValuativeRel
        (finiteFixedField K H) :=
      finiteExtensionSpectralValuativeRel K
        (finiteFixedField K H)
    letI : IsNonarchimedeanLocalField
        (finiteFixedField K H) :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K
        (finiteFixedField K H)
    localSeparableValuationSubring (finiteFixedField K H) =
        (localSeparableValuationSubring K).comap e.toRingHom := by
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  let : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  let : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  let : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  let : Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation F) :=
    finiteExtensionSpectralValuation_hasExtension K F
  let A := localSeparableValuationSubring K
  let B := A.comap e.toRingHom
  have hcomap :
      A.comap
          (abstractFixedField K (SeparableClosure K) H.field).val.toRingHom =
        (ValuativeRel.valuation F).valuationSubring := by
    exact localSeparableValuationSubring_comap_embedding K F
      (abstractFixedField K (SeparableClosure K) H.field).val
  have hBext :
      (localCompleteDVF F).valuation.HasExtension B.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change e (algebraMap F (SeparableClosure F) x) ∈ A ↔
      x ∈ (localCompleteDVF F).valuation.valuationSubring
    rw [e.commutes]
    change x ∈
        A.comap
          (abstractFixedField K (SeparableClosure K) H.field).val.toRingHom ↔
      x ∈ (ValuativeRel.valuation F).valuationSubring
    rw [hcomap]
  let : (localCompleteDVF F).valuation.HasExtension B.valuation := hBext
  exact localSeparableValuationSubring_eq_of_hasExtension F B

theorem exists_abstractFixedFieldResidueEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (Gal(SeparableClosure K / K)))
    [FiniteDimensional K (finiteFixedField K H)]
    [NontriviallyNormedField (finiteFixedField K H)]
    [ValuativeRel (finiteFixedField K H)]
    [IsNonarchimedeanLocalField (finiteFixedField K H)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (finiteFixedField K H))]
    (e : SeparableClosure (finiteFixedField K H) ≃ₐ[
      finiteFixedField K H] SeparableClosure K) :
    ∃ tau :
        decompositionResidueField (finiteFixedField K H)
            (localSeparableValuationSubring K) ≃+*
          localAbstractFixedResidueIntermediateField K H.field,
      ∀ x : decompositionResidueField (finiteFixedField K H)
          (localSeparableValuationSubring K),
        algebraMap
            (decompositionResidueField (finiteFixedField K H)
              (localSeparableValuationSubring K))
            (selectedResidueField (localSeparableValuationSubring K)) x =
          algebraMap
            (localAbstractFixedResidueIntermediateField K H.field)
            (selectedResidueField (localSeparableValuationSubring K))
            (tau x) := by
  let F := abstractFixedField K (SeparableClosure K) H.field
  let A := localSeparableValuationSubring K
  let C := (ValuativeRel.valuation F).valuationSubring
  let V := (localCompleteDVF K).valuation.valuationSubring
  let kK := IsLocalRing.ResidueField V
  let kF := IsLocalRing.ResidueField C
  let k₀ := decompositionResidueField K A
  let kA := decompositionResidueField F A
  let Omega := selectedResidueField A
  let R := localAbstractFixedResidueIntermediateField K H.field
  let j : F →ₐ[K] SeparableClosure K :=
    (abstractFixedField K (SeparableClosure K) H.field).val
  let : (localCompleteDVF K).valuation.HasExtension C.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change ValuativeRel.valuation F (algebraMap K F x) ≤ 1 ↔
      (localCompleteDVF K).valuation x ≤ 1
    rw [Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    rfl
  have hVC : V.valuation.HasExtension C.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    simpa only [V, ValuationSubring.valuationSubring_valuation] using
      (ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_pullback_of_hasExtension_valuation
        (localCompleteDVF K).valuation C x)
  have hC : A.comap (algebraMap F (SeparableClosure K)) = C := by
    simpa only [
      RamificationTheory.ValuationSubring.restrictIntermediateField_eq_comap] using
      (ValuationSubring.restrictIntermediateField_eq_of_finite_separable
        (localCompleteDVF K) A
        (abstractFixedField K (SeparableClosure K) H.field) C)
  have htop : decompositionGroup F A = ⊤ :=
    localSeparableDecompositionGroup_eq_top_finiteExtensionEquiv
      K F j e
  let eK : kK ≃+* k₀ :=
    localBaseResidueEquivDecompositionResidue K
  let eA : kF ≃+* kA :=
    residueFieldEquivDecompositionResidueOfEqTop A C hC htop
  let i : V →+* C :=
    ValuationTheory.Valuations.valuationSubringMapOfHasExtension V C hVC
  let bar : kF →+* Omega :=
    (algebraMap kA Omega).comp eA.toRingHom
  let : Algebra kK kF := by
    change Algebra 𝓀[K] 𝓀[F]
    exact IsLocalRing.ResidueField.instAlgebra
  have hbar_base (x : kK) :
      bar (algebraMap kK kF x) =
        algebraMap k₀ Omega (eK x) := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    have hres :
        algebraMap kK kF (IsLocalRing.residue V a) =
          IsLocalRing.residue C (i a) := by
      change algebraMap 𝓀[K] 𝓀[F]
          (IsLocalRing.residue 𝒪[K] a) =
        IsLocalRing.residue 𝒪[F] (algebraMap 𝒪[K] 𝒪[F] a)
      exact residueField_algebraMap_residue K F a
    rw [hres]
    change algebraMap kA Omega
        (eA (IsLocalRing.residue C (i a))) =
      algebraMap k₀ Omega
        (eK (IsLocalRing.residue V a))
    rw [residueFieldEquivDecompositionResidueOfEqTop_algebraMap]
    have hbase :=
      localBaseResidueEquivDecompositionResidue_algebraMap K a
    change algebraMap k₀ Omega
      (eK (IsLocalRing.residue V a)) = _ at hbase
    rw [hbase]
    congr 1
  let : Algebra k₀ kF :=
    ((algebraMap kK kF).comp eK.symm.toRingHom).toAlgebra
  let barAlg : kF →ₐ[k₀] Omega :=
    { bar with
      commutes' := fun z => by
        change bar (algebraMap kK kF (eK.symm z)) =
          algebraMap k₀ Omega z
        simpa using hbar_base (eK.symm z) }
  have hR : R = barAlg.fieldRange := by
    change IntermediateField.adjoin k₀
        (Set.range (algebraMap kA Omega)) = barAlg.fieldRange
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro y ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := eA.surjective z
      exact ⟨x, rfl⟩
    · rintro y ⟨x, rfl⟩
      apply IntermediateField.subset_adjoin
      exact ⟨eA x, rfl⟩
  let eRange : kF ≃+* barAlg.fieldRange :=
    (AlgEquiv.ofInjectiveField barAlg).toRingEquiv
  let eTop : kF ≃+* R :=
    eRange.trans
      (IntermediateField.equivOfEq hR.symm).toRingEquiv
  have heTop (x : kF) :
      algebraMap R Omega (eTop x) = bar x := by
    rfl
  let tau : kA ≃+* R := eA.symm.trans eTop
  refine ⟨tau, ?_⟩
  intro x
  change algebraMap kA Omega x =
    algebraMap R Omega (eTop (eA.symm x))
  rw [heTop]
  simp [bar]

theorem residueAbsoluteDegreeIn_eq_normalizedDegree_abstractFixedFieldEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (Gal(SeparableClosure K / K)))
    [FiniteDimensional K (finiteFixedField K H)]
    [NontriviallyNormedField (finiteFixedField K H)]
    [ValuativeRel (finiteFixedField K H)]
    [IsNonarchimedeanLocalField (finiteFixedField K H)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (finiteFixedField K H))]
    [Fintype (decompositionResidueField (finiteFixedField K H)
      (localSeparableValuationSubring K))]
    (e : SeparableClosure (finiteFixedField K H) ≃ₐ[
      finiteFixedField K H] SeparableClosure K)
    (sigma : Gal(SeparableClosure (finiteFixedField K H) /
      finiteFixedField K H))
    (htop : decompositionGroup (finiteFixedField K H)
      (localSeparableValuationSubring K) = ⊤)
    (tau : decompositionResidueField (finiteFixedField K H)
        (localSeparableValuationSubring K) ≃+*
      localAbstractFixedResidueIntermediateField K H.field)
    (hTau : ∀ x : decompositionResidueField (finiteFixedField K H)
        (localSeparableValuationSubring K),
      algebraMap
          (decompositionResidueField (finiteFixedField K H)
            (localSeparableValuationSubring K))
          (selectedResidueField (localSeparableValuationSubring K)) x =
        algebraMap
          (localAbstractFixedResidueIntermediateField K H.field)
          (selectedResidueField (localSeparableValuationSubring K))
          (tau x)) :
    residueAbsoluteDegreeIn
        (decompositionResidueField (finiteFixedField K H)
          (localSeparableValuationSubring K))
        (selectedResidueField (localSeparableValuationSubring K))
        (residueAlgActionOfEqTop (finiteFixedField K H)
          (localSeparableValuationSubring K) htop
          (AlgEquiv.autCongr e sigma)) =
      (localResidueDatum K).normalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        ((abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field).symm
            (AlgEquiv.autCongr e sigma)) := by
  let F := finiteFixedField K H
  let A := localSeparableValuationSubring K
  let k₀ := decompositionResidueField K A
  let kA := decompositionResidueField F A
  let Omega := selectedResidueField A
  let : Algebra.IsAlgebraic kA Omega :=
    (decompositionResidueExtension_normal (K := F) A).toIsAlgebraic
  let R := localAbstractFixedResidueIntermediateField K H.field
  let eOmega : Omega ≃+* Omega := RingEquiv.refl Omega
  have heOmega (x : kA) :
      eOmega (algebraMap kA Omega x) =
        algebraMap R Omega (tau x) := by
    simpa [F, A, kA, Omega, R, eOmega] using hTau x
  let sigmaH : H.field.toSubgroup :=
    (abstractSubgroupEquivGaloisGroup
      K (SeparableClosure K) H.field).symm
        (AlgEquiv.autCongr e sigma)
  let rhoA : Omega ≃ₐ[kA] Omega :=
    residueAlgActionOfEqTop F A htop
      (AlgEquiv.autCongr e sigma)
  let rhoH : Omega ≃ₐ[R] Omega :=
    localAbstractFixedResidueActionOverIntermediateField
      K H.field sigmaH
  let conjugate : Omega ≃ₐ[R] Omega :=
    { eOmega.symm.trans (rhoA.toRingEquiv.trans eOmega) with
      commutes' :=
        semilinearConjugate_commutes
          tau eOmega heOmega rhoA }
  have hconjugate : conjugate = rhoH := by
    apply AlgEquiv.ext
    intro x
    change residueAlgActionOfEqTop F A htop
        (AlgEquiv.autCongr e sigma) x =
      localSeparableResidueAlgAction K sigmaH.1 x
    have hsigmaH :
        abstractSubgroupEquivGaloisGroup
            K (SeparableClosure K) H.field sigmaH =
          AlgEquiv.autCongr e sigma :=
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H.field).apply_symm_apply
          (AlgEquiv.autCongr e sigma)
    rw [localAbstractFixedResidueAction_apply K H.field sigmaH]
    rw [hsigmaH]
  let : Algebra k₀ R := R.algebra
  let : Module k₀ R := Algebra.toModule
  let : FiniteDimensional k₀ R :=
    localAbstractFixedResidueIntermediateField_finiteDimensional K H.field
  let : Finite R := Module.finite_of_finite k₀
  let : Fintype R := Fintype.ofFinite R
  change residueAbsoluteDegreeIn kA Omega rhoA =
    (localResidueDatum K).normalizedDegree
      (H.toFiniteResidueAbstractField (localResidueDatum K)) sigmaH
  calc
    residueAbsoluteDegreeIn kA Omega rhoA =
        residueAbsoluteDegreeIn R Omega rhoH := by
      exact Eq.trans
        (residueAbsoluteDegreeIn_semilinear_conjugation
          kA Omega tau eOmega heOmega rhoA).symm
        (congrArg (residueAbsoluteDegreeIn R Omega) hconjugate)
    _ = _ :=
      (localResidueDatum_normalizedDegree_eq_residueAbsoluteDegreeIn
        K H sigmaH).symm

theorem localResidueDegree_eq_normalizedDegree_abstractFixedFieldEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (Gal(SeparableClosure K / K)))
    (e : SeparableClosure (finiteFixedField K H) ≃ₐ[
          finiteFixedField K H] SeparableClosure K)
    (sigma : Gal(SeparableClosure (finiteFixedField K H) /
      finiteFixedField K H)) :
    letI : FiniteDimensional K
        (finiteFixedField K H) :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField
        (finiteFixedField K H) :=
      finiteExtensionSpectralNormedField K
        (finiteFixedField K H)
    letI : ValuativeRel
        (finiteFixedField K H) :=
      finiteExtensionSpectralValuativeRel K
        (finiteFixedField K H)
    letI : IsNonarchimedeanLocalField
        (finiteFixedField K H) :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K
        (finiteFixedField K H)
    localResidueDegree (finiteFixedField K H) sigma =
        (localResidueDatum K).normalizedDegree
          (H.toFiniteResidueAbstractField (localResidueDatum K))
          ((abstractSubgroupEquivGaloisGroup
            K (SeparableClosure K) H.field).symm
              (AlgEquiv.autCongr e sigma)) := by
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  let : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  let : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  let : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  let : Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation F) :=
    finiteExtensionSpectralValuation_hasExtension K F
  let A := localSeparableValuationSubring K
  let kA := decompositionResidueField F A
  let j : F →ₐ[K] SeparableClosure K :=
    (abstractFixedField K (SeparableClosure K) H.field).val
  have htop : decompositionGroup F A = ⊤ :=
    localSeparableDecompositionGroup_eq_top_finiteExtensionEquiv
      K F j e
  obtain ⟨tau, hTau⟩ := exists_abstractFixedFieldResidueEquiv K H e
  let : Fintype kA :=
    finiteExtensionDecompositionResidueFintype K F j e
  have hlocal :
      localResidueDegree F sigma =
        residueAbsoluteDegreeIn kA (selectedResidueField A)
          (residueAlgActionOfEqTop F A htop
            (AlgEquiv.autCongr e sigma)) :=
    localResidueDegree_eq_residueAbsoluteDegreeIn_finiteExtensionEquiv
      K F j e sigma
  rw [hlocal]
  exact
    residueAbsoluteDegreeIn_eq_normalizedDegree_abstractFixedFieldEquiv
      K H e sigma htop tau hTau

theorem
    localResidueDegree_eq_normalizedDegree_finiteExtensionEquiv
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (sigma : Gal(SeparableClosure F / F)),
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      letI hHabsolute : Finite
          ((baseField
            (Gal(SeparableClosure K / K))).toSubgroup ⧸
            extensionSubgroup
              (baseField (Gal(SeparableClosure K / K)))
              H₀ (le_baseField H₀)) := by
        let : FiniteDimensional K (AlgHom.fieldRange i) :=
          (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
        let G := Gal(SeparableClosure K / K)
        let Bases := { B : ClosedSubgroup G //
          H₀.toSubgroup ≤ B.toSubgroup }
        let Bfix : Bases :=
          ⟨closedFixingSubgroup K (SeparableClosure K)
              (⊥ : IntermediateField K (SeparableClosure K)),
            fixingSubgroupLeBase K (SeparableClosure K)
              (AlgHom.fieldRange i)⟩
        let Bbase : Bases :=
          ⟨baseField G, le_baseField H₀⟩
        let Q : Bases → Type := fun B =>
          B.1.toSubgroup ⧸ extensionSubgroup B.1 H₀ B.2
        have hBase : Bfix = Bbase := by
          apply Subtype.ext
          exact closedFixingSubgroup_bot_eq_baseField
            K (SeparableClosure K)
        let : Finite (Q Bfix) := by
          change Finite
            ((closedFixingSubgroup K (SeparableClosure K)
                (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
              extensionSubgroup
                (closedFixingSubgroup K (SeparableClosure K)
                  (⊥ : IntermediateField K (SeparableClosure K)))
                H₀
                (fixingSubgroupLeBase K (SeparableClosure K)
                  (AlgHom.fieldRange i)))
          infer_instance
        change Finite (Q Bbase)
        exact Finite.of_equiv (Q Bfix)
          (Equiv.cast (congrArg Q hBase))
      let H : FiniteAbstractField
          (Gal(SeparableClosure K / K)) :=
        ⟨H₀, hHabsolute⟩
      let F₀ :=
        abstractFixedField K (SeparableClosure K) H₀
      let hfixed :
          F₀ = AlgHom.fieldRange i :=
        InfiniteGalois.fixedField_fixingSubgroup
          (AlgHom.fieldRange i)
      let phi : F ≃+* F₀ :=
        ((i.equivFieldRange).trans
          (IntermediateField.equivOfEq hfixed.symm)).toRingEquiv
      let rho : Gal(SeparableClosure K / F₀) :=
        { e.symm.toRingEquiv.trans
            (sigma.toRingEquiv.trans e.toRingEquiv) with
          commutes' := fun x => by
            change e (sigma (e.symm
              (algebraMap F₀ (SeparableClosure K) x))) =
                algebraMap F₀ (SeparableClosure K) x
            have hpre :
                e.symm
                    (algebraMap F₀ (SeparableClosure K) x) =
                  algebraMap F (SeparableClosure F) (phi.symm x) := by
              apply e.injective
              rw [e.apply_symm_apply, e.commutes]
              change (x : SeparableClosure K) =
                i (phi.symm x)
              rw [← show
                ((phi (phi.symm x) : F₀) :
                    SeparableClosure K) =
                  i (phi.symm x) by rfl,
                phi.apply_symm_apply]
            rw [hpre, sigma.commutes, e.commutes]
            change i (phi.symm x) = (x : SeparableClosure K)
            rw [← show
              ((phi (phi.symm x) : F₀) :
                  SeparableClosure K) =
                i (phi.symm x) by rfl,
              phi.apply_symm_apply] }
      localResidueDegree F sigma =
        (localResidueDatum K).normalizedDegree
          (H.toFiniteResidueAbstractField
            (localResidueDatum K))
          ((abstractSubgroupEquivGaloisGroup
            K (SeparableClosure K) H₀).symm
              rho) := by
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e sigma
  dsimp only
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let hHabsolute : Finite
      ((baseField
        (Gal(SeparableClosure K / K))).toSubgroup ⧸
        extensionSubgroup
          (baseField (Gal(SeparableClosure K / K)))
          H₀ (le_baseField H₀)) := by
    let : FiniteDimensional K (AlgHom.fieldRange i) :=
      (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
    let G := Gal(SeparableClosure K / K)
    let Bases := { B : ClosedSubgroup G //
      H₀.toSubgroup ≤ B.toSubgroup }
    let Bfix : Bases :=
      ⟨closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K)),
        fixingSubgroupLeBase K (SeparableClosure K)
          (AlgHom.fieldRange i)⟩
    let Bbase : Bases :=
      ⟨baseField G, le_baseField H₀⟩
    let Q : Bases → Type := fun B =>
      B.1.toSubgroup ⧸ extensionSubgroup B.1 H₀ B.2
    have hBase : Bfix = Bbase := by
      apply Subtype.ext
      exact closedFixingSubgroup_bot_eq_baseField
        K (SeparableClosure K)
    let : Finite (Q Bfix) := by
      change Finite
        ((closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
          extensionSubgroup
            (closedFixingSubgroup K (SeparableClosure K)
              (⊥ : IntermediateField K (SeparableClosure K)))
            H₀
            (fixingSubgroupLeBase K (SeparableClosure K)
              (AlgHom.fieldRange i)))
      infer_instance
    change Finite (Q Bbase)
    exact Finite.of_equiv (Q Bfix)
      (Equiv.cast (congrArg Q hBase))
  let H : FiniteAbstractField
      (Gal(SeparableClosure K / K)) :=
    ⟨H₀, hHabsolute⟩
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  let : FiniteDimensional K F₀ :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H₀ hHabsolute
  let : NontriviallyNormedField F₀ :=
    finiteExtensionSpectralNormedField K F₀
  let : ValuativeRel F₀ :=
    finiteExtensionSpectralValuativeRel K F₀
  let : IsNonarchimedeanLocalField F₀ :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F₀
  let : Algebra.IsSeparable F₀ (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      K F₀ (SeparableClosure K)
  let : IsSepClosure F₀ (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  let : Algebra F₀ (SeparableClosure F₀) :=
    (separableClosure F₀ (AlgebraicClosure F₀)).algebra
  let e₀ : SeparableClosure F₀ ≃ₐ[F₀] SeparableClosure K :=
    IsSepClosure.equiv F₀
      (SeparableClosure F₀) (SeparableClosure K)
  have hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phiAlg : F ≃ₐ[K] F₀ :=
    (i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)
  let phi : F ≃+* F₀ := phiAlg.toRingEquiv
  let c : SeparableClosure F ≃+* SeparableClosure F₀ :=
    e.toRingEquiv.trans e₀.symm.toRingEquiv
  have hc (x : F) :
      c (algebraMap F (SeparableClosure F) x) =
        algebraMap F₀ (SeparableClosure F₀) (phi x) := by
    change e₀.symm
        (e (algebraMap F (SeparableClosure F) x)) =
      algebraMap F₀ (SeparableClosure F₀) (phi x)
    apply e₀.injective
    rw [e₀.apply_symm_apply, e.commutes, e₀.commutes]
    rfl
  have hvaluation :
      localSeparableValuationSubring F =
        (localSeparableValuationSubring F₀).comap
          c.toRingHom := by
    have hF :=
      localSeparableValuationSubring_eq_comap_finiteExtensionEquiv
        K F i e
    have hF₀ :=
      localSeparableValuationSubring_eq_comap_abstractFixedFieldEquiv
        K H e₀
    rw [hF, hF₀]
    ext x
    change
      e x ∈ localSeparableValuationSubring K ↔
        e₀ (c x) ∈ localSeparableValuationSubring K
    change
      e x ∈ localSeparableValuationSubring K ↔
        e₀ (e₀.symm (e x)) ∈ localSeparableValuationSubring K
    rw [e₀.apply_symm_apply]
  let sigma₀ : Gal(SeparableClosure F₀ / F₀) :=
    { c.symm.trans (sigma.toRingEquiv.trans c) with
      commutes' := fun x => by
        change c (sigma (c.symm
          (algebraMap F₀ (SeparableClosure F₀) x))) =
            algebraMap F₀ (SeparableClosure F₀) x
        have hc' :
            c.symm
                (algebraMap F₀ (SeparableClosure F₀) x) =
              algebraMap F (SeparableClosure F) (phi.symm x) := by
          apply c.injective
          rw [c.apply_symm_apply, hc, phi.apply_symm_apply]
        rw [hc', sigma.commutes, hc, phi.apply_symm_apply] }
  let rho : Gal(SeparableClosure K / F₀) :=
    { e.symm.toRingEquiv.trans
        (sigma.toRingEquiv.trans e.toRingEquiv) with
      commutes' := fun x => by
        change e (sigma (e.symm
          (algebraMap F₀ (SeparableClosure K) x))) =
            algebraMap F₀ (SeparableClosure K) x
        have hpre :
            e.symm
                (algebraMap F₀ (SeparableClosure K) x) =
              algebraMap F (SeparableClosure F) (phi.symm x) := by
          apply e.injective
          rw [e.apply_symm_apply, e.commutes]
          change (x : SeparableClosure K) =
            i (phi.symm x)
          rw [← show
            ((phi (phi.symm x) : F₀) :
                SeparableClosure K) =
              i (phi.symm x) by rfl,
            phi.apply_symm_apply]
        rw [hpre, sigma.commutes, e.commutes]
        change i (phi.symm x) = (x : SeparableClosure K)
        rw [← show
          ((phi (phi.symm x) : F₀) :
              SeparableClosure K) =
            i (phi.symm x) by rfl,
          phi.apply_symm_apply] }
  have hrho :
      AlgEquiv.autCongr e₀ sigma₀ = rho := by
    apply AlgEquiv.ext
    intro x
    simp only [AlgEquiv.autCongr_apply]
    change
      e₀
          (c (sigma (c.symm (e₀.symm x)))) =
        e (sigma (e.symm x))
    rw [show c.symm (e₀.symm x) = e.symm x by
      apply c.injective
      rw [c.apply_symm_apply]
      change e₀.symm x = e₀.symm (e (e.symm x))
      rw [e.apply_symm_apply]]
    change e₀ (e₀.symm (e (sigma (e.symm x)))) =
      e (sigma (e.symm x))
    rw [e₀.apply_symm_apply]
  have hdegree :
      localResidueDegree F₀ sigma₀ =
        localResidueDegree F sigma := by
    simpa only [sigma₀] using
      localResidueDegree_semilinear_conjugation
        F F₀ phi c hc hvaluation sigma
  have hfixedDegree :
      localResidueDegree F₀ sigma₀ =
        (localResidueDatum K).normalizedDegree
          (H.toFiniteResidueAbstractField
            (localResidueDatum K))
          ((abstractSubgroupEquivGaloisGroup
            K (SeparableClosure K) H₀).symm
              (AlgEquiv.autCongr e₀ sigma₀)) := by
    exact
      localResidueDegree_eq_normalizedDegree_abstractFixedFieldEquiv
        K H e₀ sigma₀
  rw [hrho] at hfixedDegree
  change
    localResidueDegree F sigma =
      (localResidueDatum K).normalizedDegree
        (H.toFiniteResidueAbstractField
          (localResidueDatum K))
        ((abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H₀).symm rho)
  exact hdegree.symm.trans hfixedDegree

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.BaseComparison.IntrinsicBaseEquivalence
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

theorem ambientEmbeddedAbsoluteQuotientFinite
    (K F : Type) [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F]
    (i : F →ₐ[K] SeparableClosure K) :
    let H₀ :=
      closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange i)
    Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let : FiniteDimensional K (AlgHom.fieldRange i) :=
    (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
  let G := Gal(SeparableClosure K / K)
  let Bases := { B : ClosedSubgroup G //
    H₀.toSubgroup ≤ B.toSubgroup }
  let Bfix : Bases :=
    ⟨closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K)),
      fixingSubgroupLeBase K (SeparableClosure K)
        (AlgHom.fieldRange i)⟩
  let Bbase : Bases :=
    ⟨baseField G, le_baseField H₀⟩
  let Q : Bases → Type := fun B =>
    B.1.toSubgroup ⧸ extensionSubgroup B.1 H₀ B.2
  have hBase : Bfix = Bbase := by
    apply Subtype.ext
    exact closedFixingSubgroup_bot_eq_baseField
      K (SeparableClosure K)
  let : Finite (Q Bfix) := by
    change Finite
      ((closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
        extensionSubgroup
          (closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K)))
          H₀
          (fixingSubgroupLeBase K (SeparableClosure K)
            (AlgHom.fieldRange i)))
    infer_instance
  change Finite (Q Bbase)
  exact Finite.of_equiv (Q Bfix)
    (Equiv.cast (congrArg Q hBase))

theorem intrinsicBase_normalizedDegree_eq_localResidueDegree
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (τ : (intrinsicAbstractBase F).toSubgroup) :
    (localResidueDatum F).normalizedDegree
        ((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) τ =
      localResidueDegree F τ.1 := by
  apply Multiplicative.ext
  have h :=
    (localResidueDatum F).residueDegree_nsmul_normalizedDegree
      ((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)) τ
  rw [show
      (((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)).residueDegree : ℕ) = 1 by
    exact intrinsicFiniteAbstractBase_residueDegree_eq_one F] at h
  simpa [localResidueDatum] using h

theorem intrinsicBase_normalizedDegree_eq_ambientFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K)) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (intrinsicAbstractBase F).toSubgroup),
    letI : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField F :=
      finiteExtensionSpectralNormedField K F
    letI : ValuativeRel F :=
      finiteExtensionSpectralValuativeRel K F
    letI : IsNonarchimedeanLocalField F :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K F
    (localResidueDatum F).normalizedDegree
        ((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) τ =
      (localResidueDatum K).normalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        ((abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field).symm
            (AlgEquiv.autCongr e τ.1)) := by
  dsimp only
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  intro e τ
  let : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  let : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  let : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  rw [intrinsicBase_normalizedDegree_eq_localResidueDegree F τ]
  exact
    localResidueDegree_eq_normalizedDegree_abstractFixedFieldEquiv
      K H e τ.1

noncomputable def intrinsicBaseEquivAmbientFixedField
    (K : Type) [Field K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K)) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    (e : SeparableClosure F ≃ₐ[F] SeparableClosure K) →
      (intrinsicAbstractBase F).toSubgroup ≃*
        H.field.toSubgroup := by
  dsimp only
  let F := abstractFixedField K (SeparableClosure K) H.field
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  intro e
  let φ :
      Gal(SeparableClosure F / F) ≃*
        H.field.toSubgroup :=
    (AlgEquiv.autCongr e).trans
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H.field).symm
  exact (intrinsicAbstractBaseEquivAbsolute F).trans φ

@[simp]
theorem intrinsicBaseEquivAmbientFixedField_apply_val
    (K : Type) [Field K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K)) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (intrinsicAbstractBase F).toSubgroup),
      (intrinsicBaseEquivAmbientFixedField K H e τ).1 =
        ((AlgEquiv.autCongr e).trans
          (abstractSubgroupEquivGaloisGroup
            K (SeparableClosure K) H.field).symm) τ.1 := by
  dsimp only
  rintro e τ
  rfl

noncomputable def
    intrinsicBaseEquivAmbientEmbeddedField
    (K F : Type) [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    (e : SeparableClosure F ≃ₐ[F] SeparableClosure K) →
      (intrinsicAbstractBase F).toSubgroup ≃*
        (closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)).toSubgroup := by
  letI : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  letI hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, hHabsolute⟩
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  letI : FiniteDimensional K F₀ :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H₀ hHabsolute
  letI : Algebra.IsSeparable F₀ (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      K F₀ (SeparableClosure K)
  letI : IsSepClosure F₀ (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  letI : Algebra F₀ (SeparableClosure F₀) :=
    (separableClosure F₀ (AlgebraicClosure F₀)).algebra
  let e₀ : SeparableClosure F₀ ≃ₐ[F₀] SeparableClosure K :=
    IsSepClosure.equiv F₀
      (SeparableClosure F₀) (SeparableClosure K)
  have hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phiAlg : F ≃ₐ[K] F₀ :=
    (i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)
  let phi : F ≃+* F₀ := phiAlg.toRingEquiv
  let c : SeparableClosure F ≃+* SeparableClosure F₀ :=
    e.toRingEquiv.trans e₀.symm.toRingEquiv
  have hc (x : F) :
      c (algebraMap F (SeparableClosure F) x) =
        algebraMap F₀ (SeparableClosure F₀) (phi x) := by
    change e₀.symm
        (e (algebraMap F (SeparableClosure F) x)) =
      algebraMap F₀ (SeparableClosure F₀) (phi x)
    apply e₀.injective
    rw [e₀.apply_symm_apply, e.commutes, e₀.commutes]
    rfl
  let theta :
      Gal(SeparableClosure F / F) ≃*
        Gal(SeparableClosure F₀ / F₀) := {
    toFun := fun sigma =>
      { c.symm.trans (sigma.toRingEquiv.trans c) with
        commutes' := fun x => by
          change c (sigma (c.symm
            (algebraMap F₀ (SeparableClosure F₀) x))) =
              algebraMap F₀ (SeparableClosure F₀) x
          have hpre :
              c.symm
                  (algebraMap F₀ (SeparableClosure F₀) x) =
                algebraMap F (SeparableClosure F) (phi.symm x) := by
            apply c.injective
            rw [c.apply_symm_apply, hc, phi.apply_symm_apply]
          rw [hpre, sigma.commutes, hc, phi.apply_symm_apply] }
    invFun := fun tau =>
      { c.trans (tau.toRingEquiv.trans c.symm) with
        commutes' := fun x => by
          change c.symm (tau (c
            (algebraMap F (SeparableClosure F) x))) =
              algebraMap F (SeparableClosure F) x
          rw [hc, tau.commutes]
          apply c.injective
          rw [c.apply_symm_apply, hc] }
    left_inv := fun sigma => by
      apply AlgEquiv.ext
      intro x
      change c.symm
          (c (sigma (c.symm (c x)))) = sigma x
      rw [c.symm_apply_apply, c.symm_apply_apply]
    right_inv := fun tau => by
      apply AlgEquiv.ext
      intro x
      change c
          (c.symm (tau (c (c.symm x)))) = tau x
      rw [c.apply_symm_apply, c.apply_symm_apply]
    map_mul' := fun sigma tau => by
      apply AlgEquiv.ext
      intro x
      change c (sigma (tau (c.symm x))) =
        c (sigma (c.symm (c (tau (c.symm x)))))
      rw [c.symm_apply_apply] }
  let psi₀ :=
    intrinsicBaseEquivAmbientFixedField K H e₀
  exact
    (intrinsicAbstractBaseEquivAbsolute F).trans
      (theta.trans
        ((intrinsicAbstractBaseEquivAbsolute F₀).symm.trans psi₀))

theorem
    intrinsicBaseEquivAmbientEmbeddedField_apply
    (K F : Type) [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup),
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      letI hHabsolute : Finite
          ((baseField
            Gal(SeparableClosure K / K)).toSubgroup ⧸
            extensionSubgroup
              (baseField Gal(SeparableClosure K / K))
              H₀ (le_baseField H₀)) := by
        exact ambientEmbeddedAbsoluteQuotientFinite K F i
      let _H : FiniteAbstractField
          Gal(SeparableClosure K / K) :=
        ⟨H₀, hHabsolute⟩
      let F₀ :=
        abstractFixedField K (SeparableClosure K) H₀
      let hfixed :
          F₀ = AlgHom.fieldRange i :=
        InfiniteGalois.fixedField_fixingSubgroup
          (AlgHom.fieldRange i)
      let phi : F ≃+* F₀ :=
        ((i.equivFieldRange).trans
          (IntermediateField.equivOfEq hfixed.symm)).toRingEquiv
      let rho : Gal(SeparableClosure K / F₀) :=
        { e.symm.toRingEquiv.trans
            (tau.1.toRingEquiv.trans e.toRingEquiv) with
          commutes' := fun x => by
            change e (tau.1 (e.symm
              (algebraMap F₀ (SeparableClosure K) x))) =
                algebraMap F₀ (SeparableClosure K) x
            have hpre :
                e.symm
                    (algebraMap F₀ (SeparableClosure K) x) =
                  algebraMap F (SeparableClosure F) (phi.symm x) := by
              apply e.injective
              rw [e.apply_symm_apply, e.commutes]
              change (x : SeparableClosure K) =
                i (phi.symm x)
              rw [← show
                ((phi (phi.symm x) : F₀) :
                    SeparableClosure K) =
                  i (phi.symm x) by rfl,
                phi.apply_symm_apply]
            rw [hpre, tau.1.commutes, e.commutes]
            change i (phi.symm x) = (x : SeparableClosure K)
            rw [← show
              ((phi (phi.symm x) : F₀) :
                  SeparableClosure K) =
                i (phi.symm x) by rfl,
              phi.apply_symm_apply] }
      intrinsicBaseEquivAmbientEmbeddedField K F i e tau =
        (abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H₀).symm rho := by
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e tau
  dsimp only
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, hHabsolute⟩
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  let : FiniteDimensional K F₀ :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H₀ hHabsolute
  let : Algebra.IsSeparable F₀ (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      K F₀ (SeparableClosure K)
  let : IsSepClosure F₀ (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  let : Algebra F₀ (SeparableClosure F₀) :=
    (separableClosure F₀ (AlgebraicClosure F₀)).algebra
  let e₀ : SeparableClosure F₀ ≃ₐ[F₀] SeparableClosure K :=
    IsSepClosure.equiv F₀
      (SeparableClosure F₀) (SeparableClosure K)
  have hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phiAlg : F ≃ₐ[K] F₀ :=
    (i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)
  let phi : F ≃+* F₀ := phiAlg.toRingEquiv
  let c : SeparableClosure F ≃+* SeparableClosure F₀ :=
    e.toRingEquiv.trans e₀.symm.toRingEquiv
  have hc (x : F) :
      c (algebraMap F (SeparableClosure F) x) =
        algebraMap F₀ (SeparableClosure F₀) (phi x) := by
    change e₀.symm
        (e (algebraMap F (SeparableClosure F) x)) =
      algebraMap F₀ (SeparableClosure F₀) (phi x)
    apply e₀.injective
    rw [e₀.apply_symm_apply, e.commutes, e₀.commutes]
    rfl
  let thetaTau : Gal(SeparableClosure F₀ / F₀) :=
    { c.symm.trans (tau.1.toRingEquiv.trans c) with
      commutes' := fun x => by
        change c (tau.1 (c.symm
          (algebraMap F₀ (SeparableClosure F₀) x))) =
            algebraMap F₀ (SeparableClosure F₀) x
        have hpre :
            c.symm
                (algebraMap F₀ (SeparableClosure F₀) x) =
              algebraMap F (SeparableClosure F) (phi.symm x) := by
          apply c.injective
          rw [c.apply_symm_apply, hc, phi.apply_symm_apply]
        rw [hpre, tau.1.commutes, hc, phi.apply_symm_apply] }
  let rho : Gal(SeparableClosure K / F₀) :=
    { e.symm.toRingEquiv.trans
        (tau.1.toRingEquiv.trans e.toRingEquiv) with
      commutes' := fun x => by
        change e (tau.1 (e.symm
          (algebraMap F₀ (SeparableClosure K) x))) =
            algebraMap F₀ (SeparableClosure K) x
        have hpre :
            e.symm
                (algebraMap F₀ (SeparableClosure K) x) =
              algebraMap F (SeparableClosure F) (phi.symm x) := by
          apply e.injective
          rw [e.apply_symm_apply, e.commutes]
          change (x : SeparableClosure K) =
            i (phi.symm x)
          rw [← show
            ((phi (phi.symm x) : F₀) :
                SeparableClosure K) =
              i (phi.symm x) by rfl,
            phi.apply_symm_apply]
        rw [hpre, tau.1.commutes, e.commutes]
        change i (phi.symm x) = (x : SeparableClosure K)
        rw [← show
          ((phi (phi.symm x) : F₀) :
              SeparableClosure K) =
            i (phi.symm x) by rfl,
          phi.apply_symm_apply] }
  have hrho :
      AlgEquiv.autCongr e₀ thetaTau = rho := by
    apply AlgEquiv.ext
    intro x
    simp only [AlgEquiv.autCongr_apply]
    change
      e₀
          (c (tau.1 (c.symm (e₀.symm x)))) =
        e (tau.1 (e.symm x))
    rw [show c.symm (e₀.symm x) = e.symm x by
      simp [c]]
    change e₀ (e₀.symm (e (tau.1 (e.symm x)))) =
      e (tau.1 (e.symm x))
    rw [e₀.apply_symm_apply]
  change
    intrinsicBaseEquivAmbientFixedField K H e₀
        ⟨thetaTau, by
          rw [intrinsicAbstractBase,
            closedFixingSubgroup_bot_eq_baseField]
          trivial⟩ =
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H₀).symm rho
  change
    (abstractSubgroupEquivGaloisGroup
      K (SeparableClosure K) H₀).symm
        (AlgEquiv.autCongr e₀ thetaTau) =
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H₀).symm rho
  rw [hrho]

theorem
    intrinsicBaseEquivAmbientEmbeddedField_apply_val
    (K F : Type) [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup)
      (x : SeparableClosure K),
      (intrinsicBaseEquivAmbientEmbeddedField
        K F i e tau).1.1 x =
        e (tau.1 (e.symm x)) := by
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e tau x
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, hHabsolute⟩
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  have hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phi : F ≃+* F₀ :=
    ((i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)).toRingEquiv
  let rho : Gal(SeparableClosure K / F₀) :=
    { e.symm.toRingEquiv.trans
        (tau.1.toRingEquiv.trans e.toRingEquiv) with
      commutes' := fun y => by
        change e (tau.1 (e.symm
          (algebraMap F₀ (SeparableClosure K) y))) =
            algebraMap F₀ (SeparableClosure K) y
        have hpre :
            e.symm
                (algebraMap F₀ (SeparableClosure K) y) =
              algebraMap F (SeparableClosure F) (phi.symm y) := by
          apply e.injective
          rw [e.apply_symm_apply, e.commutes]
          change (y : SeparableClosure K) =
            i (phi.symm y)
          rw [← show
            ((phi (phi.symm y) : F₀) :
                SeparableClosure K) =
              i (phi.symm y) by rfl,
            phi.apply_symm_apply]
        rw [hpre, tau.1.commutes, e.commutes]
        change i (phi.symm y) = (y : SeparableClosure K)
        rw [← show
          ((phi (phi.symm y) : F₀) :
              SeparableClosure K) =
            i (phi.symm y) by rfl,
          phi.apply_symm_apply] }
  have happly :=
    intrinsicBaseEquivAmbientEmbeddedField_apply
      K F i e tau
  dsimp only at happly
  rw [happly]
  calc
    ((abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H₀).symm rho).1.1 x =
        abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H₀
          ((abstractSubgroupEquivGaloisGroup
            K (SeparableClosure K) H₀).symm rho) x := rfl
    _ = rho x := by
      rw [(abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H₀).apply_symm_apply]
    _ = e (tau.1 (e.symm x)) := rfl

theorem
    intrinsicBase_normalizedDegree_eq_ambientEmbeddedField
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup),
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      letI hHabsolute : Finite
          ((baseField
            Gal(SeparableClosure K / K)).toSubgroup ⧸
            extensionSubgroup
              (baseField Gal(SeparableClosure K / K))
              H₀ (le_baseField H₀)) := by
        exact ambientEmbeddedAbsoluteQuotientFinite K F i
      let H : FiniteAbstractField
          Gal(SeparableClosure K / K) :=
        ⟨H₀, hHabsolute⟩
      (localResidueDatum F).normalizedDegree
          ((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) tau =
        (localResidueDatum K).normalizedDegree
          (H.toFiniteResidueAbstractField (localResidueDatum K))
          (intrinsicBaseEquivAmbientEmbeddedField K F i e tau) := by
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e tau
  dsimp only
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, hHabsolute⟩
  rw [intrinsicBase_normalizedDegree_eq_localResidueDegree F tau]
  have hdegree :=
    localResidueDegree_eq_normalizedDegree_finiteExtensionEquiv
      K F i e tau.1
  have hpsi :=
    intrinsicBaseEquivAmbientEmbeddedField_apply
      K F i e tau
  dsimp only at hdegree hpsi
  rw [hpsi]
  exact hdegree

end LocalClassFieldTheory
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.CompleteDVF
section
noncomputable section

open scoped Pointwise

universe u v w x

namespace RamificationTheory.HilbertRamification.CompleteDVF

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

private instance decompositionGroupMulSemiringAction :
    MulSemiringAction
      (ValuationSubring.decompositionGroup K
        target.valuation.valuationSubring)
      target.valuationSubring := by
  change MulSemiringAction
    (target.valuation.valuationSubring.decompositionSubgroup K)
    target.valuation.valuationSubring
  infer_instance

private noncomputable instance decompositionGroupResidueFieldMulSemiringAction :
    MulSemiringAction
      (ValuationSubring.decompositionGroup K
        target.valuation.valuationSubring)
      target.residueField := by
  change MulSemiringAction
    (target.valuation.valuationSubring.decompositionSubgroup K)
    (IsLocalRing.ResidueField target.valuation.valuationSubring)
  infer_instance

private theorem comapValuation_hasExtension
    (sigma : L ≃ₐ[K] L) :
    base.valuation.HasExtension
      (target.valuation.comap (sigma : L →+* L)) where
  val_isEquiv_comap := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro a
    simpa [Valuation.comap, sigma.commutes a] using
      (Valuation.HasExtension.val_map_le_one_iff
        (vR := base.valuation) (vA := target.valuation) a).symm

section ValuationUniqueness

variable [FiniteDimensional K L]

include base target

private theorem inv_smul_valuationSubring_eq
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    sigma⁻¹ • target.valuation.valuationSubring =
      target.valuation.valuationSubring := by
  let pulledBack := target.valuation.comap (sigma : L →+* L)
  let : base.valuation.HasExtension pulledBack :=
    comapValuation_hasExtension (base := base) (target := target) sigma
  have hEquiv : target.valuation.IsEquiv pulledBack :=
    (hasUniqueValuationExtension_of_finite_separable base target :
      ValuedExtension.HasUniqueValuationExtension.{u, v, w, x, x}
        (base := base) (target := target)) pulledBack
  have hSubring :
      target.valuation.valuationSubring = pulledBack.valuationSubring :=
    (Valuation.isEquiv_iff_valuationSubring
      target.valuation pulledBack).1 hEquiv
  have hComap :
      pulledBack.valuationSubring =
        sigma⁻¹ • target.valuation.valuationSubring := by
    ext z
    change target.valuation (sigma z) ≤ 1 ↔
      z ∈ sigma⁻¹ • target.valuation.valuationSubring
    rw [ValuationSubring.mem_inv_pointwise_smul_iff]
    simp [AlgEquiv.smul_def, Valuation.mem_valuationSubring_iff]
  exact hComap.symm.trans hSubring.symm

theorem automorphism_stabilizes_valuationSubring
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    sigma • target.valuation.valuationSubring =
      target.valuation.valuationSubring := by
  have hinv := inv_smul_valuationSubring_eq
    (base := base) (target := target) sigma
  calc
    sigma • target.valuation.valuationSubring =
        sigma • (sigma⁻¹ • target.valuation.valuationSubring) := by rw [hinv]
    _ = target.valuation.valuationSubring := by simp [smul_smul]

def galEquivDecompositionGroup
    [Algebra.IsSeparable K L] :
    (L ≃ₐ[K] L) ≃*
      ValuationSubring.decompositionGroup K
        target.valuation.valuationSubring where
  toFun sigma := ⟨sigma, by
    change sigma • target.valuation.valuationSubring =
      target.valuation.valuationSubring
    exact automorphism_stabilizes_valuationSubring
      (base := base) (target := target) sigma⟩
  invFun sigma := (sigma : L ≃ₐ[K] L)
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; rfl

@[simp]
theorem galEquivDecompositionGroup_coe
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    ((galEquivDecompositionGroup (base := base) (target := target) sigma :
        ValuationSubring.decompositionGroup K
      target.valuation.valuationSubring) : L ≃ₐ[K] L) = sigma :=
  rfl

end ValuationUniqueness

def decompositionResidueAction :
    ValuationSubring.decompositionGroup K
        target.valuation.valuationSubring →*
      (target.residueField ≃ₐ[base.residueField] target.residueField) where
  toFun sigma :=
    { ValuationSubring.residueAction K target.valuation.valuationSubring sigma with
      commutes' := by
        intro z
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
        change
          ValuationSubring.residueAction K target.valuation.valuationSubring sigma
              (IsLocalRing.residue target.valuationSubring
                (algebraMap base.valuationSubring target.valuationSubring a)) =
            IsLocalRing.residue target.valuationSubring
              (algebraMap base.valuationSubring target.valuationSubring a)
        change
          sigma •
              (IsLocalRing.residue target.valuationSubring
                (algebraMap base.valuationSubring target.valuationSubring a)) =
            IsLocalRing.residue target.valuationSubring
              (algebraMap base.valuationSubring target.valuationSubring a)
        change
          IsLocalRing.residue target.valuationSubring
              (sigma •
                algebraMap base.valuationSubring target.valuationSubring a) =
            IsLocalRing.residue target.valuationSubring
              (algebraMap base.valuationSubring target.valuationSubring a)
        congr 1
        apply Subtype.ext
        change
          (sigma : L ≃ₐ[K] L) (algebraMap K L (a : K)) =
            algebraMap K L (a : K)
        exact (sigma : L ≃ₐ[K] L).commutes (a : K) }
  map_one' := by
    apply AlgEquiv.ext
    intro z
    change
      ValuationSubring.residueAction K target.valuation.valuationSubring 1 z =
        (1 : target.residueField ≃ₐ[base.residueField] target.residueField) z
    rw [MonoidHom.map_one]
    exact AlgEquiv.one_apply (R := base.residueField) (A₁ := target.residueField) z
  map_mul' := by
    intro sigma tau
    apply AlgEquiv.ext
    intro z
    change
      ValuationSubring.residueAction K target.valuation.valuationSubring
          (sigma * tau) z =
        (ValuationSubring.residueAction K target.valuation.valuationSubring sigma *
          ValuationSubring.residueAction K target.valuation.valuationSubring tau) z
    rw [MonoidHom.map_mul]

@[simp]
theorem decompositionResidueAction_apply
    (sigma : ValuationSubring.decompositionGroup K
      target.valuation.valuationSubring)
    (z : target.residueField) :
    decompositionResidueAction (K := K) (base := base) (target := target) sigma z =
      ValuationSubring.residueAction K
        target.valuation.valuationSubring sigma z :=
  rfl

@[simp]
theorem decompositionResidueAction_algebraMap
    (sigma : ValuationSubring.decompositionGroup K
      target.valuation.valuationSubring)
    (z : base.residueField) :
    decompositionResidueAction (K := K) (base := base) (target := target) sigma
        (algebraMap base.residueField target.residueField z) =
      algebraMap base.residueField target.residueField z :=
  (decompositionResidueAction
    (K := K) (base := base) (target := target) sigma).commutes z

theorem decompositionResidueAction_ker :
    MonoidHom.ker
        (decompositionResidueAction
          (K := K) (base := base) (target := target)) =
      ValuationSubring.inertiaGroup K
        target.valuation.valuationSubring := by
  rw [← ValuationSubring.residueAction_ker
    (K := K) target.valuation.valuationSubring]
  ext sigma
  change
    decompositionResidueAction (K := K) (base := base) (target := target) sigma = 1 ↔
      ValuationSubring.residueAction K
        target.valuation.valuationSubring sigma = 1
  constructor
  · intro h
    apply RingEquiv.ext
    intro z
    have hz := congrArg
      (fun e : target.residueField ≃ₐ[base.residueField] target.residueField => e z) h
    simpa using hz
  · intro h
    apply AlgEquiv.ext
    intro z
    have hz := congrArg
      (fun e : target.residueField ≃+* target.residueField => e z) h
    simpa using hz

omit [base.valuation.HasExtension target.valuation] in

theorem maximalIdealInertia_eq_decompositionInertia :
    target.maximalIdeal.toAddSubgroup.inertia
        (ValuationSubring.decompositionGroup K
          target.valuation.valuationSubring) =
      ValuationSubring.inertiaGroup K
        target.valuation.valuationSubring := by
  ext sigma
  rw [← ValuationSubring.residueAction_ker
    (K := K) target.valuation.valuationSubring, MonoidHom.mem_ker]
  constructor
  · intro hsigma
    apply RingEquiv.ext
    intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    change sigma •
        (IsLocalRing.residue target.valuationSubring a : target.residueField) =
      IsLocalRing.residue target.valuationSubring a
    change
      IsLocalRing.residue target.valuationSubring (sigma • a) =
        IsLocalRing.residue target.valuationSubring a
    rw [ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
    exact hsigma a
  · intro hsigma a
    change sigma • a - a ∈ target.maximalIdeal
    rw [← ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
    have happ := congrArg
      (fun e : target.residueField ≃+* target.residueField =>
        e (IsLocalRing.residue target.valuationSubring a)) hsigma
    change sigma •
        (IsLocalRing.residue target.valuationSubring a : target.residueField) =
      IsLocalRing.residue target.valuationSubring a at happ
    change
      IsLocalRing.residue target.valuationSubring (sigma • a) =
        IsLocalRing.residue target.valuationSubring a at happ
    exact happ

theorem decompositionInertia_mulExact_decompositionResidueAction :
    Function.MulExact
      (ValuationSubring.inertiaGroup K
        target.valuation.valuationSubring).subtype
      (decompositionResidueAction
        (K := K) (base := base) (target := target)) := by
  rw [MonoidHom.mulExact_iff, decompositionResidueAction_ker]
  exact (Subgroup.range_subtype _).symm

section FullGaloisGroup

variable [FiniteDimensional K L]

include base target

def residueAction
    [Algebra.IsSeparable K L] :
    (L ≃ₐ[K] L) →*
      (target.residueField ≃ₐ[base.residueField] target.residueField) :=
  (decompositionResidueAction
    (K := K) (base := base) (target := target)).comp
    (galEquivDecompositionGroup
      (base := base) (target := target)).toMonoidHom

@[simp]
theorem residueAction_apply
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    residueAction (K := K) (base := base) (target := target) sigma =
      decompositionResidueAction
        (K := K) (base := base) (target := target)
        (galEquivDecompositionGroup
          (base := base) (target := target) sigma) :=
  rfl

def inertiaGroup
    [Algebra.IsSeparable K L] :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.comap
    (galEquivDecompositionGroup
      (base := base) (target := target)).toMonoidHom
    (ValuationSubring.inertiaGroup K
      target.valuation.valuationSubring)

@[simp]
theorem mem_inertiaGroup_iff
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    sigma ∈ inertiaGroup (K := K) (base := base) (target := target) ↔
      galEquivDecompositionGroup
          (base := base) (target := target) sigma ∈
        ValuationSubring.inertiaGroup K
          target.valuation.valuationSubring :=
  Iff.rfl

theorem inertiaGroup_map_galEquivDecompositionGroup
    [Algebra.IsSeparable K L] :
    Subgroup.map
        (galEquivDecompositionGroup
          (base := base) (target := target)).toMonoidHom
        (inertiaGroup (K := K) (base := base) (target := target)) =
      ValuationSubring.inertiaGroup K
        target.valuation.valuationSubring := by
  ext tau
  constructor
  · rintro ⟨sigma, hsigma, rfl⟩
    exact hsigma
  · intro htau
    refine ⟨(galEquivDecompositionGroup
      (base := base) (target := target)).symm tau, ?_, ?_⟩
    · change galEquivDecompositionGroup
        (base := base) (target := target)
          ((galEquivDecompositionGroup
            (base := base) (target := target)).symm tau) ∈
        ValuationSubring.inertiaGroup K
          target.valuation.valuationSubring
      simpa using htau
    · simp

theorem residueAction_ker
    [Algebra.IsSeparable K L] :
    MonoidHom.ker
        (residueAction (K := K) (base := base) (target := target)) =
      inertiaGroup (K := K) (base := base) (target := target) := by
  ext sigma
  change
    decompositionResidueAction
        (K := K) (base := base) (target := target)
        (galEquivDecompositionGroup
          (base := base) (target := target) sigma) = 1 ↔
      galEquivDecompositionGroup
          (base := base) (target := target) sigma ∈
        ValuationSubring.inertiaGroup K
          target.valuation.valuationSubring
  rw [← decompositionResidueAction_ker
    (K := K) (base := base) (target := target)]
  rfl

instance inertiaGroup_normal
    [Algebra.IsSeparable K L] :
    (inertiaGroup (K := K) (base := base) (target := target)).Normal := by
  rw [← residueAction_ker]
  infer_instance

theorem inertia_mulExact_residueAction
    [Algebra.IsSeparable K L] :
    Function.MulExact
      (inertiaGroup (K := K) (base := base) (target := target)).subtype
      (residueAction (K := K) (base := base) (target := target)) := by
  rw [MonoidHom.mulExact_iff, residueAction_ker]
  exact (Subgroup.range_subtype _).symm

theorem residueAction_surjective_of_isGalois
    [IsGalois K L] :
    Function.Surjective
      (residueAction (K := K) (base := base) (target := target)) := by
  let : IsScalarTower base.valuationSubring target.valuationSubring L :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
      base.valuation target.valuation
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : MulSemiringAction (L ≃ₐ[K] L) target.valuationSubring := by
    change MulSemiringAction (L ≃ₐ[K] L)
      target.valuation.valuationSubring
    exact MulSemiringAction.compHom
      (R := target.valuation.valuationSubring)
      (galEquivDecompositionGroup
        (base := base) (target := target)).toMonoidHom
  let : SMulDistribClass (L ≃ₐ[K] L) target.valuationSubring L :=
    { smul_distrib_smul := by
        intro sigma r z
        change sigma ((r : L) * z) = sigma (r : L) * sigma z
        rw [map_mul] }
  let : IsGaloisGroup (L ≃ₐ[K] L)
      base.valuationSubring target.valuationSubring :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L)
      base.valuationSubring target.valuationSubring K L
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    maximalIdeal_liesOver base target
  intro rho
  rcases Ideal.Quotient.stabilizerHom_surjective
      (G := L ≃ₐ[K] L) base.maximalIdeal target.maximalIdeal rho with
    ⟨sigma, hsigma⟩
  refine ⟨sigma.1, ?_⟩
  rw [← hsigma]
  apply AlgEquiv.ext
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem decompositionResidueAction_surjective_of_isGalois
    [IsGalois K L] :
    Function.Surjective
      (decompositionResidueAction
        (K := K) (base := base) (target := target)) := by
  intro rho
  obtain ⟨sigma, hsigma⟩ :=
    residueAction_surjective_of_isGalois
      (K := K) (base := base) (target := target) rho
  exact ⟨galEquivDecompositionGroup
    (base := base) (target := target) sigma, hsigma⟩

def galQuotientInertiaEquivResidueGalois
    [IsGalois K L] :
    (L ≃ₐ[K] L) ⧸
        inertiaGroup (K := K) (base := base) (target := target) ≃*
      (target.residueField ≃ₐ[base.residueField] target.residueField) :=
  (QuotientGroup.quotientMulEquivOfEq
      (residueAction_ker
        (K := K) (base := base) (target := target)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (residueAction (K := K) (base := base) (target := target))
      (residueAction_surjective_of_isGalois
        (K := K) (base := base) (target := target)))

@[simp]
theorem galQuotientInertiaEquivResidueGalois_mk
    [IsGalois K L]
    (sigma : L ≃ₐ[K] L) :
    galQuotientInertiaEquivResidueGalois
        (K := K) (base := base) (target := target)
        (QuotientGroup.mk'
          (inertiaGroup (K := K) (base := base) (target := target)) sigma) =
      residueAction (K := K) (base := base) (target := target) sigma := by
  exact residueAction_apply (base := base) (target := target) sigma

end FullGaloisGroup

end RamificationTheory.HilbertRamification.CompleteDVF

end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.ResidueNorm
section
noncomputable section

universe u

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable def integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    IntegerUnitsModPrincipalUnits L →* IntegerUnitsModPrincipalUnits K :=
  integerUnitsModPrincipalUnitsLift
    ((integerUnitsModPrincipalUnitsMk K).comp (normIntegerUnits K L))
    (by
      intro u hu
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
        IntegerUnitsModPrincipalUnits_mk_eq_one_iff]
      exact normIntegerUnits_mem_principalUnits_of_unramifiedValuation_of_isIntegralClosure
        K L 1 u hu)

@[simp]
theorem integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_mk
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (u : 𝒪[L]ˣ) :
    integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure K L
        (integerUnitsModPrincipalUnitsMk L u) =
      integerUnitsModPrincipalUnitsMk K (normIntegerUnits K L u) :=
  integerUnitsModPrincipalUnitsLift_mk
    ((integerUnitsModPrincipalUnitsMk K).comp (normIntegerUnits K L)) _ u

theorem residueUnitsMap_normIntegerUnits_eq_galoisGroup_residue_prod_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (u : 𝒪[L]ˣ) :
    residueUnitsMapOfValuationExtension K L
        (integerUnitsToResidueUnits K (normIntegerUnits K L u)) =
      Finset.univ.prod (fun σ : Gal(L / K) =>
        Units.mapEquiv
          (galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ).toMulEquiv
          (integerUnitsToResidueUnits L u)) := by
  rw [residueUnitsMap_integerUnitsToResidueUnits K L (normIntegerUnits K L u)]
  rw [integerUnitsMap_normIntegerUnits_eq_galoisGroup_prod_of_isIntegralClosure K L u]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro σ _
  exact
    (galoisGroupResidueFieldEquivOfIsIntegralClosure_integerUnitsToResidueUnits
      K L σ u).symm

theorem residueUnitsMap_normIntegerUnits_eq_galoisGroup_residue_algEquiv_prod_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (u : 𝒪[L]ˣ) :
    residueUnitsMapOfValuationExtension K L
        (integerUnitsToResidueUnits K (normIntegerUnits K L u)) =
      Finset.univ.prod (fun σ : Gal(L / K) =>
        Units.mapEquiv
          (galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ).toMulEquiv
          (integerUnitsToResidueUnits L u)) := by
  rw [residueUnitsMap_normIntegerUnits_eq_galoisGroup_residue_prod_of_isIntegralClosure
    K L u]
  all_goals
    apply Finset.prod_congr rfl
    intro σ _
    apply Units.ext
    rfl

theorem integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_residue_algEquiv_base_extend
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : IntegerUnitsModPrincipalUnits L) :
    residueUnitsMapOfValuationExtension K L
        (integerUnitsModPrincipalUnitsEquivResidueUnits K
          (integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure K L x)) =
      Finset.univ.prod (fun σ : Gal(L / K) =>
        Units.mapEquiv
          (galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ).toMulEquiv
          (integerUnitsModPrincipalUnitsEquivResidueUnits L x)) := by
  refine IntegerUnitsModPrincipalUnits.inductionOn
    (motive := fun x =>
      residueUnitsMapOfValuationExtension K L
          (integerUnitsModPrincipalUnitsEquivResidueUnits K
            (integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure K L x)) =
        Finset.univ.prod (fun σ : Gal(L / K) =>
          Units.mapEquiv
            (galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ).toMulEquiv
            (integerUnitsModPrincipalUnitsEquivResidueUnits L x)))
    x ?_
  intro u
  rw [integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_mk]
  rw [integerUnitsModPrincipalUnitsEquivResidueUnits_mk]
  rw [integerUnitsModPrincipalUnitsEquivResidueUnits_mk]
  exact
    residueUnitsMap_normIntegerUnits_eq_galoisGroup_residue_algEquiv_prod_of_isIntegralClosure
      K L u

theorem integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_residue_base_extend_eq_residueNorm
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : IntegerUnitsModPrincipalUnits L) :
    residueUnitsMapOfValuationExtension K L
        (integerUnitsModPrincipalUnitsEquivResidueUnits K
          (integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure K L x)) =
      residueUnitsMapOfValuationExtension K L
        (integerUnitsModPrincipalUnitsEquivResidueUnits K
          (integerUnitsModPrincipalUnitsResidueNormOfValuationExtension K L x)) := by
  rw [integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_residue_algEquiv_base_extend]
  rw [integerUnitsModPrincipalUnitsResidueNorm_base_extend_eq_prod_algEquiv]
  exact
    galoisGroupResidueAlgEquivOfIsIntegralClosure_prod_eq_prod_algEquiv_of_unramifiedValuation
      K L (integerUnitsModPrincipalUnitsEquivResidueUnits L x)

theorem integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_eq_residueNorm_of_unramifiedValuation
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure K L =
      integerUnitsModPrincipalUnitsResidueNormOfValuationExtension K L := by
  apply MonoidHom.ext
  intro x
  apply (integerUnitsModPrincipalUnitsEquivResidueUnits K).injective
  apply residueUnitsMapOfValuationExtension_injective K L
  exact
    integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_residue_base_extend_eq_residueNorm
      K L x

theorem integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_surjective_of_unramifiedValuation
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Function.Surjective
      (integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure K L) := by
  rw [integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_eq_residueNorm_of_unramifiedValuation
    K L]
  exact integerUnitsModPrincipalUnitsResidueNorm_surjective_of_valuationExtension K L

end LocalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.FiniteCharacterEquiv
section
noncomputable section

namespace KummerTheory

section FiniteKummerCharacterIso

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def finiteKummerRadicalSubgroup (n : ℕ+) : Subgroup Kˣ where
  carrier := {a | ∃ β : Lˣ,
    β ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨α, hα⟩ ⟨β, hβ⟩
    refine ⟨α * β, ?_⟩
    rw [mul_pow, hα, hβ, map_mul]
  inv_mem' := by
    rintro a ⟨α, hα⟩
    refine ⟨α⁻¹, ?_⟩
    rw [inv_pow, hα, map_inv]

@[simp] theorem mem_finiteKummerRadicalSubgroup_iff
    (n : ℕ+) {a : Kˣ} :
    a ∈ finiteKummerRadicalSubgroup (K := K) (L := L) n ↔
      ∃ β : Lˣ, β ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a :=
  Iff.rfl

def chosenFiniteKummerRadicalDatum (n : ℕ+) : RadicalDatum (K := K) (L := L) n where
  carrier := finiteKummerRadicalSubgroup (K := K) (L := L) n
  root a := Classical.choose a.property
  root_pow_eq a := Classical.choose_spec a.property

def NthRootsOfUnityInBase (n : ℕ+) : Prop :=
  ∀ u : Lˣ, u ^ (n : ℕ) = 1 →
    ∃ zeta : Kˣ, Units.map (algebraMap K L).toMonoidHom zeta = u

theorem nthRootsOfUnity_fixed
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := L) n)
    (sigma : Gal(L/K)) (u : Lˣ) (hu : u ^ (n : ℕ) = 1) :
    sigma • u = u := by
  obtain ⟨zeta, rfl⟩ := hmu u hu
  exact RadicalDatum.smul_algebraMap_unit (K := K) (L := L) sigma zeta

theorem finiteKummerQuotientCharacter_surjective
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := L) n) :
    Function.Surjective
      ((chosenFiniteKummerRadicalDatum (K := K) (L := L) n).quotientKummerCharacterWithoutSection
          (nthRootsOfUnity_fixed (K := K) (L := L) n hmu)) := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hfixed : ∀ sigma : Gal(L/K), ∀ u : Lˣ,
      u ^ (n : ℕ) = 1 → sigma • u = u :=
    nthRootsOfUnity_fixed (K := K) (L := L) n hmu
  intro chi
  let f : Gal(L/K) → Lˣ := fun sigma => (chi sigma).1
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro sigma tau
    change (chi (sigma * tau)).1 = sigma • (chi tau).1 * (chi sigma).1
    rw [map_mul, hfixed sigma (chi tau).1 (chi tau).2, mul_comm]
    rfl
  obtain ⟨beta, hbeta_div⟩ :=
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  have hbeta : ∀ sigma : Gal(L/K), sigma • beta = f sigma * beta := by
    intro sigma
    rw [← hbeta_div sigma]
    exact (div_mul_cancel (sigma • beta) beta).symm
  have hbeta_pow_fixed : ∀ sigma : Gal(L/K),
      sigma • (beta ^ (n : ℕ)) = beta ^ (n : ℕ) := by
    intro sigma
    calc
      sigma • (beta ^ (n : ℕ)) = (sigma • beta) ^ (n : ℕ) := by
        exact map_pow (MulDistribMulAction.toMonoidHom Lˣ sigma) beta (n : ℕ)
      _ = (f sigma * beta) ^ (n : ℕ) := by rw [hbeta sigma]
      _ = (f sigma) ^ (n : ℕ) * beta ^ (n : ℕ) := mul_pow _ _ _
      _ = beta ^ (n : ℕ) := by
        rw [show (f sigma) ^ (n : ℕ) = 1 from (chi sigma).2, one_mul]
  have hbeta_pow_range : ((beta ^ (n : ℕ) : Lˣ) : L) ∈
      Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed
      (((beta ^ (n : ℕ) : Lˣ) : L))).2
    intro sigma
    exact congrArg Units.val (hbeta_pow_fixed sigma)
  obtain ⟨a, ha⟩ := hbeta_pow_range
  have ha_ne : a ≠ 0 := by
    intro ha_zero
    have : (((beta ^ (n : ℕ) : Lˣ) : L)) = 0 := by
      simpa [ha_zero] using ha.symm
    exact (beta ^ (n : ℕ)).ne_zero this
  let aunit : Kˣ := Units.mk0 a ha_ne
  have hbeta_pow : beta ^ (n : ℕ) =
      Units.map (algebraMap K L).toMonoidHom aunit := by
    apply Units.ext
    exact ha.symm
  let delta : D.carrier := ⟨aunit, beta, hbeta_pow⟩
  refine ⟨D.radicalQuotientMk delta, ?_⟩
  rw [D.quotientKummerCharacterWithoutSection_mk]
  apply MonoidHom.ext
  intro sigma
  apply Subtype.ext
  change D.rootCharacter delta hfixed sigma = (chi sigma).1
  rw [← D.rootCharacter_eq_of_same_pow hfixed delta hbeta_pow sigma]
  simp [rootQuotient, hbeta sigma, f]

def finiteKummerCharacterEquiv
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := L) n) :
    (chosenFiniteKummerRadicalDatum (K := K) (L := L) n).RadicalQuotient ≃*
      (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  MulEquiv.ofBijective
    ((chosenFiniteKummerRadicalDatum (K := K) (L := L) n).quotientKummerCharacterWithoutSection
        (nthRootsOfUnity_fixed (K := K) (L := L) n hmu))
    ⟨(chosenFiniteKummerRadicalDatum (K := K) (L := L) n).quotientKummerCharacterWithoutSection_injective
          (nthRootsOfUnity_fixed (K := K) (L := L) n hmu),
      finiteKummerQuotientCharacter_surjective (K := K) (L := L) n hmu⟩

end FiniteKummerCharacterIso

end KummerTheory
end
end


-- Catalan.Density.CyclicCentralizer
section
noncomputable section
namespace Catalan.GroupTheory

lemma cyclic_subgroup_eq_zpowers_of_centralizer_exponent
    (G : Type*) [Group G] (q : ℕ) (hq : q.Prime)
    (σ : G) (hσ : σ ≠ 1) (hpow : σ ^ q = 1)
    (hcentral : ∀ τ : G, τ * σ = σ * τ → τ ^ q = 1)
    (D : Subgroup G) [IsCyclic D] (hmem : σ ∈ D) :
    D = Subgroup.zpowers σ := by
  have horder (x : G) (hx : x ≠ 1) (hxpow : x ^ q = 1) : orderOf x = q :=
    (hq.eq_one_or_self_of_dvd (orderOf x) (orderOf_dvd_of_pow_eq_one hxpow)).resolve_left
      (fun h => hx (orderOf_eq_one_iff.mp h))
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top D).mp inferInstance
  have hgmem : g ∈ D := hg ▸ Subgroup.mem_zpowers g
  have hgcomm : g * σ = σ * g :=
    congrArg (fun x : D => (x : G))
      ((isMulCommutative_iff.mp (inferInstance : IsMulCommutative D))
        ⟨g, hgmem⟩ ⟨σ, hmem⟩)
  have hgpow : g ^ q = 1 := hcentral g hgcomm
  have hgne : g ≠ 1 := by
    intro h
    apply hσ
    simpa [← hg, h] using hmem
  have hcard : Nat.card D = q := by
    rw [← hg, Nat.card_zpowers, horder g hgne hgpow]
  let instFiniteD : Finite D := Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
  rw [hcard, Nat.card_zpowers, horder σ hσ hpow]

end Catalan.GroupTheory
end
end

