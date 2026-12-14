import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book046AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book047LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book048LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book049LocalField

-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.LocalHenselianValuation
section
theorem localHenselianFiniteRank {k E : Type*} [Field k] [AddCommGroup E] [Finite k] [Finite E]
    (a b : Module k E) : @Module.finrank k E _ _ a = @Module.finrank k E _ _ b := by
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite E
  apply Nat.pow_right_injective (a := Fintype.card k) Fintype.one_lt_card
  calc
    _ = Fintype.card E := by letI := a; exact Module.card_eq_pow_finrank.symm
    _ = _ := by letI := b; exact Module.card_eq_pow_finrank

namespace LocalClassFieldTheory

open ClassFormation LocalFieldTheory

noncomputable section

open scoped NNReal ValuativeRel

noncomputable def localHenselianValuation
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ValuationData (localResidueDatum K)
      (galoisAmbientUnitsRep K (SeparableClosure K)) := by
  refine
    { toAddMonoidHom := localBaseValuation K
      integers_mem := intToProCInteger_mem_localBaseValuation_range K
      canonical_value_quotient_bijective :=
        localCanonicalValueQuotientMap_bijective K
      norm_range := ?_ }
  intro F
  let H := F.field
  let := F.finite
  let E := abstractFixedField K (SeparableClosure K) H
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional K (SeparableClosure K) H F.finite

  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  let : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)

  let : NontriviallyNormedField E :=
    spectralNorm.nontriviallyNormedField K E
  let : NormedSpace K E := spectralNorm.normedSpace K E
  let : CompleteSpace E := spectralNorm.completeSpace K E
  let : LocallyCompactSpace E :=
    LocallyCompactSpace.of_finiteDimensional_of_complete K E
  let : IsUltrametricDist E :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := E) (x - y) (y - z)⟩
  let : Valued E ℝ≥0 := NormedField.toValued
  let vE : Valuation E ℝ≥0 := Valued.v
  let : vE.IsNontrivial :=
    (inferInstance : (NormedField.valuation (K := E)).IsNontrivial)
  let : ValuativeRel E := ValuativeRel.ofValuation vE
  let : vE.Compatible := Valuation.Compatible.ofValuation vE
  let : ValuativeRel.IsNontrivial E :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vE).2 inferInstance
  let : IsValuativeTopology E :=
    isValuativeTopology_of_valued_ofValuation E ℝ≥0
  let : IsNonarchimedeanLocalField E :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

  let : (ValuativeRel.valuation K).HasExtension
      (ValuativeRel.valuation E) := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change ValuativeRel.valuation E (algebraMap K E x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
    rw [← (ValuativeRel.valuation E).vle_one_iff, vE.vle_one_iff]
    change spectralNorm K E (algebraMap K E x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
    rw [spectralNorm_extends]
    exact Valued.toNormedField.norm_le_one_iff

  let : Algebra.IsIntegral 𝒪[K] 𝒪[E] := ⟨by
    intro y
    have hyv : vE (y : E) ≤ 1 := by
      apply (vE.vle_one_iff).1
      apply ((ValuativeRel.valuation E).vle_one_iff).2
      exact y.property
    have hynorm : ‖(y : E)‖ ≤ 1 := by
      have hynnnorm : ‖(y : E)‖₊ ≤ 1 := by
        simpa [vE, NormedField.valuation_apply] using hyv
      exact_mod_cast hynnnorm
    change spectralNorm K E (y : E) ≤ 1 at hynorm
    have hcoeffNorm :
        ∀ n : ℕ, ‖(minpoly K (y : E)).coeff n‖ ≤ 1 :=
      (spectralValue_le_one_iff
        (minpoly.monic (Algebra.IsIntegral.isIntegral (y : E)))).1
        (by simpa [spectralNorm] using hynorm)
    have hcoeff :
        (↑(minpoly K (y : E)).coeffs : Set K) ⊆
          (ValuativeRel.valuation K).integer := by
      intro c hc
      obtain ⟨n, _hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact ((ValuativeRel.valuation K).mem_integer_iff _).2
        (Valued.toNormedField.norm_le_one_iff.mp (hcoeffNorm n))
    let p : Polynomial 𝒪[K] :=
      (minpoly K (y : E)).toSubring
        (ValuativeRel.valuation K).integer hcoeff
    refine ⟨p, ?_, ?_⟩
    · exact (Polynomial.monic_toSubring
        (minpoly K (y : E)) (ValuativeRel.valuation K).integer hcoeff).2
          (minpoly.monic (Algebra.IsIntegral.isIntegral (y : E)))
    · apply Subtype.ext
      have hmaproot :
          Polynomial.aeval (y : E)
            (p.map (algebraMap 𝒪[K] K)) = 0 := by
        dsimp only [p]
        rw [show algebraMap 𝒪[K] K =
          (ValuativeRel.valuation K).integer.subtype from rfl,
          Polynomial.map_toSubring]
        exact minpoly.aeval K (y : E)
      change (ValuativeRel.valuation E).integer.subtype
        (Polynomial.eval₂ (algebraMap 𝒪[K] 𝒪[E]) y p) = (0 : E)
      rw [Polynomial.hom_eval₂]
      change Polynomial.aeval (y : E) p = 0
      rwa [Polynomial.aeval_map_algebraMap K (y : E) p] at hmaproot⟩

  let : Algebra.IsIntegral
      (ValuativeRel.valuation K).valuationSubring
      (ValuativeRel.valuation E).valuationSubring := by
    change Algebra.IsIntegral 𝒪[K] 𝒪[E]
    infer_instance
  let hIntegralClosure : IsIntegralClosure
      (ValuativeRel.valuation E).valuationSubring
      (ValuativeRel.valuation K).valuationSubring E :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isIntegralClosure_of_isIntegral
      (ValuativeRel.valuation K) (ValuativeRel.valuation E)
  let : IsIntegralClosure 𝒪[E] 𝒪[K] E := by
    change IsIntegralClosure
      (ValuativeRel.valuation E).valuationSubring
      (ValuativeRel.valuation K).valuationSubring E
    exact hIntegralClosure

  rw [localResidueDatum_residueDegree_eq_residueFinrank K F]
  convert localBaseValuation_comp_normToBase_range_eq_residueFinrank K H using 1

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.Quotient
section
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology
open CyclicCohomology.ProfiniteCohomology.Herbrand
open scoped TensorProduct

noncomputable section

namespace LocalClassFieldTheory

section LocalTateComparison

variable {k ell : Type}
    [Field k] [Field ell] [Algebra k ell]
    [FiniteDimensional k ell] [IsGalois k ell]

theorem localUnits_herbrandQuotient_eq_localDegree
    (vK : AbsoluteValue k ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK ell)
    (σ : ell ≃ₐ[k] ell)
    (hgen : ∀ τ : ell ≃ₐ[k] ell,
      τ ∈ Subgroup.zpowers σ)
    [ValuativeRel vK.Completion]
    [IsNonarchimedeanLocalField vK.Completion] :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := k) w.1
    letI : SMul k w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    letI : FiniteDimensional vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    letI : IsGalois vK.Completion
        (LocalizedCompletion vK w) :=
      HilbertRamification.algebraicLocalization_isGalois vK w
    letI : Fintype (absoluteValueDecompositionGroup k w.1) :=
      Fintype.ofFinite _
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI : Finite
        (HerbrandH0
          (absoluteValueDecompositionGroup k w.1)
          (LocalizedCompletion vK w)ˣ) :=
      localHerbrandH0Finite vK hvK w σ hgen
    letI : Finite
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup k w.1)
          (LocalizedCompletion vK w)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup k w.1)
            σ hgen)) :=
      localHerbrandHMinusOneFinite
        vK hvK w σ hgen
    herbrandQuotient
        (G := absoluteValueDecompositionGroup k w.1)
        (A := (LocalizedCompletion vK w)ˣ)
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.1)
          σ hgen) =
      (Module.finrank vK.Completion
        (LocalizedCompletion vK w) : ℚ) := by
  let _ := localizedCompletionBaseAlgebra vK w
  let _ := localizedCompletionGlobalAlgebra vK w
  let _ := localizedCompletionIsScalarTower vK w
  let _ : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionFiniteDimensional vK hvK w
  let _ : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  let _ := localizedCompletionDecompositionGroupFintype vK w
  let _ :=
    decompositionGroupLocalUnitsAction vK hvK w
  let _ : Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ) :=
    localHerbrandH0Finite vK hvK w σ hgen
  let _ : Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.1)
          σ hgen)) :=
    localHerbrandHMinusOneFinite
      vK hvK w σ hgen
  rw [herbrandQuotient_eq_card_ratio,
    localHerbrandH0_card_eq_localDegree
      vK hvK w σ hgen,
    localHerbrandHMinusOne_card_eq_one
      vK hvK w σ hgen]
  simp

end LocalTateComparison

end LocalClassFieldTheory
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.InverseLimitCore
section
noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

noncomputable def chosenPrincipalUnitPadicUniformizer
    (F : CompleteDVF.{u, v} K) : F.valuationSubring :=
  Classical.choose F.exists_uniformizer

theorem chosenPrincipalUnitPadicUniformizer_isUniformizer
    (F : CompleteDVF.{u, v} K) :
    F.valuation.IsUniformizer (chosenPrincipalUnitPadicUniformizer F : K) :=
  Classical.choose_spec F.exists_uniformizer

theorem chosenPrincipalUnitPadicUniformizer_irreducible
    (F : CompleteDVF.{u, v} K) :
    Irreducible (chosenPrincipalUnitPadicUniformizer F) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  exact F.maximalIdeal_eq_span_uniformizer
    (chosenPrincipalUnitPadicUniformizer_isUniformizer F)

theorem higherUnitSubgroup_chosenPrincipalUnitPadicUniformizer
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    higherUnitSubgroup (chosenPrincipalUnitPadicUniformizer F) n =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n := by
  ext x
  rw [mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal,
    higherPrincipalUnitGroup.mem_iff]
  have hideal :
      uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) n =
        F.maximalIdeal ^ n := by
    calc
      uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) n =
        (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1) ^ n :=
        (dvrPowerIdeal_one_pow _ n).symm
      _ = F.maximalIdeal ^ n := by
        rw [uniformizerPowerIdeal, pow_one,
          ← F.maximalIdeal_eq_span_uniformizer
            (chosenPrincipalUnitPadicUniformizer_isUniformizer F)]
  rw [hideal]

def Internal.higherUnitQuotientTransition
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n) :
    F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1) →*
      F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (m + 1) :=
  (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).quotient_principalUnitSubgroup_mapOfLe
    (Nat.succ_le_succ hmn)

abbrev Internal.higherUnitInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) : Type u :=
  compatibleGroupFamilies
    (fun n : ℕ =>
      F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1))
    (fun {_ _} hmn => Internal.higherUnitQuotientTransition F hmn)

open Internal

noncomputable def Internal.uniformizerHigherUnitQuotientEquiv
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    F.valuationSubringˣ ⧸
        higherUnitSubgroup (chosenPrincipalUnitPadicUniformizer F) (n + 1) ≃*
      F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1) :=
  QuotientGroup.quotientMulEquivOfEq
    (higherUnitSubgroup_chosenPrincipalUnitPadicUniformizer F (n + 1))

@[simp] theorem Internal.uniformizerHigherUnitQuotientEquiv_mk
    (F : CompleteDVF.{u, v} K) (n : ℕ) (x : F.valuationSubringˣ) :
    uniformizerHigherUnitQuotientEquiv F n (QuotientGroup.mk x) =
      QuotientGroup.mk x := by
  exact QuotientGroup.quotientMulEquivOfEq_mk _ x

noncomputable def Internal.uniformizerHigherUnitInverseLimitEquiv
    (F : CompleteDVF.{u, v} K) :
    dvrHigherUnitQuotientInverseLimit
        (chosenPrincipalUnitPadicUniformizer F) ≃*
      Internal.higherUnitInverseLimitCarrier F :=
  (dvrHigherUnitQuotientInverseLimitRepresentation
      (chosenPrincipalUnitPadicUniformizer F)).trans
    (compatibleGroupFamiliesMulEquiv
      (fun n : ℕ =>
        F.valuationSubringˣ ⧸
          higherUnitSubgroup (chosenPrincipalUnitPadicUniformizer F) (n + 1))
      (fun n : ℕ =>
        F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1))
      (fun {_ _} hmn =>
        dvrHigherUnitQuotientTransition
          (chosenPrincipalUnitPadicUniformizer F) hmn)
      (fun {_ _} hmn => higherUnitQuotientTransition F hmn)
      (uniformizerHigherUnitQuotientEquiv F)
      (by
        intro m n hmn q
        refine QuotientGroup.induction_on q ?_
        intro x
        rw [uniformizerHigherUnitQuotientEquiv_mk]
        change QuotientGroup.mk x = QuotientGroup.mk x
        rfl))

noncomputable def Internal.unitsEquivHigherUnitQuotientInverseLimit
    (F : CompleteDVF.{u, v} K) :
    F.valuationSubringˣ ≃* Internal.higherUnitInverseLimitCarrier F := by
  let pi := chosenPrincipalUnitPadicUniformizer F
  have hpi : Irreducible pi := chosenPrincipalUnitPadicUniformizer_irreducible F
  letI : IsAdicComplete (uniformizerPowerIdeal pi 1) F.valuationSubring := by
    have hmax : uniformizerPowerIdeal pi 1 = F.maximalIdeal := by
      rw [uniformizerPowerIdeal, pow_one,
        ← F.maximalIdeal_eq_span_uniformizer
          (chosenPrincipalUnitPadicUniformizer_isUniformizer F)]
    rw [hmax]
    exact ValuationTheory.DiscreteValuationField.Valuation.isAdicComplete F.valuation
  exact
    (dvrUnitsEquivHigherUnitQuotientInverseLimit hpi).trans
      (uniformizerHigherUnitInverseLimitEquiv F)

theorem Internal.unitsEquivHigherUnitQuotientInverseLimit_apply
    (F : CompleteDVF.{u, v} K) (x : F.valuationSubringˣ) (n : ℕ) :
    (unitsEquivHigherUnitQuotientInverseLimit F x).1 n =
      QuotientGroup.mk x := by
  let pi := chosenPrincipalUnitPadicUniformizer F
  have hpi : Irreducible pi := chosenPrincipalUnitPadicUniformizer_irreducible F
  let : IsAdicComplete (uniformizerPowerIdeal pi 1) F.valuationSubring := by
    have hmax : uniformizerPowerIdeal pi 1 = F.maximalIdeal := by
      rw [uniformizerPowerIdeal, pow_one,
        ← F.maximalIdeal_eq_span_uniformizer
          (chosenPrincipalUnitPadicUniformizer_isUniformizer F)]
    rw [hmax]
    exact ValuationTheory.DiscreteValuationField.Valuation.isAdicComplete F.valuation
  change
    uniformizerHigherUnitQuotientEquiv F n
        (dvrHigherUnitQuotientInverseLimit_eval pi n
          (dvrUnitsEquivHigherUnitQuotientInverseLimit hpi x)) =
      QuotientGroup.mk x
  rw [dvrUnitsEquivHigherUnitQuotientInverseLimit_apply,
    uniformizerHigherUnitQuotientEquiv_mk]

noncomputable def Internal.uniformizerHigherUnitInverseLimitHomeomorphIntrinsic
    (F : CompleteDVF.{u, v} K) :
    letI : (n : ℕ) → TopologicalSpace
        (F.valuationSubringˣ ⧸
          higherUnitSubgroup (chosenPrincipalUnitPadicUniformizer F) (n + 1)) :=
      fun _ => ⊥
    letI : (n : ℕ) → TopologicalSpace
        (F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) :=
      fun _ => ⊥
    dvrHigherUnitQuotientInverseLimit
        (chosenPrincipalUnitPadicUniformizer F) ≃ₜ
      Internal.higherUnitInverseLimitCarrier F := by
  letI : (n : ℕ) → TopologicalSpace
      (F.valuationSubringˣ ⧸
        higherUnitSubgroup (chosenPrincipalUnitPadicUniformizer F) (n + 1)) :=
    fun _ => ⊥
  letI : (n : ℕ) → TopologicalSpace
      (F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) :=
    fun _ => ⊥
  letI : (n : ℕ) → DiscreteTopology
      (F.valuationSubringˣ ⧸
        higherUnitSubgroup (chosenPrincipalUnitPadicUniformizer F) (n + 1)) :=
    fun _ => ⟨rfl⟩
  letI : (n : ℕ) → DiscreteTopology
      (F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) :=
    fun _ => ⟨rfl⟩
  let e := uniformizerHigherUnitInverseLimitEquiv F
  refine
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change Continuous fun x => e x
    exact Continuous.subtype_mk
      (continuous_pi fun n => by
        change Continuous fun x :
            dvrHigherUnitQuotientInverseLimit
              (chosenPrincipalUnitPadicUniformizer F) =>
          uniformizerHigherUnitQuotientEquiv F n
            (dvrHigherUnitQuotientInverseLimit_eval
              (chosenPrincipalUnitPadicUniformizer F) n x)
        have heval : Continuous fun x :
            dvrHigherUnitQuotientInverseLimit
              (chosenPrincipalUnitPadicUniformizer F) =>
            dvrHigherUnitQuotientInverseLimit_eval
              (chosenPrincipalUnitPadicUniformizer F) n x :=
          (DiscreteHigherUnitQuotient.homeomorph
            (chosenPrincipalUnitPadicUniformizer F) (n + 1)).continuous.comp
            (dvrHigherUnitQuotientInverseLimit_discreteEval_continuous
              (chosenPrincipalUnitPadicUniformizer F) n)
        exact continuous_of_discreteTopology.comp heval)
      (fun x : dvrHigherUnitQuotientInverseLimit
          (chosenPrincipalUnitPadicUniformizer F) => by
        intro i j hij
        show higherUnitQuotientTransition F hij
            (uniformizerHigherUnitQuotientEquiv F j
              (dvrHigherUnitQuotientInverseLimit_eval
                (chosenPrincipalUnitPadicUniformizer F) j x)) =
          uniformizerHigherUnitQuotientEquiv F i
            (dvrHigherUnitQuotientInverseLimit_eval
              (chosenPrincipalUnitPadicUniformizer F) i x)
        exact (e x).2 hij)
  · change Continuous fun x => e.symm x
    apply (dvrHigherUnitQuotientInverseLimit_continuous_iff
      (chosenPrincipalUnitPadicUniformizer F) (fun x => e.symm x)).2
    intro n
    change Continuous fun x : Internal.higherUnitInverseLimitCarrier F =>
      DiscreteHigherUnitQuotient.of
        (chosenPrincipalUnitPadicUniformizer F) (n + 1)
        ((uniformizerHigherUnitQuotientEquiv F n).symm (x.1 n))
    exact
      (DiscreteHigherUnitQuotient.homeomorph
        (chosenPrincipalUnitPadicUniformizer F) (n + 1)).symm.continuous.comp
        (continuous_of_discreteTopology.comp
          ((continuous_apply n).comp continuous_subtype_val))

noncomputable def Internal.unitsHomeomorphHigherUnitQuotientInverseLimit
    (F : CompleteDVF.{u, v} K) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    letI : (n : ℕ) → TopologicalSpace
        (F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) :=
      fun _ => ⊥
    F.valuationSubringˣ ≃ₜ Internal.higherUnitInverseLimitCarrier F := by
  let pi := chosenPrincipalUnitPadicUniformizer F
  letI : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal pi 1).adicTopology
  letI : (n : ℕ) → TopologicalSpace
      (F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) :=
    fun _ => ⊥
  letI : (n : ℕ) → TopologicalSpace
      (F.valuationSubringˣ ⧸ higherUnitSubgroup pi (n + 1)) :=
    fun _ => ⊥
  have hpi : Irreducible pi := chosenPrincipalUnitPadicUniformizer_irreducible F
  letI : IsAdicComplete (uniformizerPowerIdeal pi 1) F.valuationSubring := by
    have hmax : uniformizerPowerIdeal pi 1 = F.maximalIdeal := by
      rw [uniformizerPowerIdeal, pow_one,
        ← F.maximalIdeal_eq_span_uniformizer
          (chosenPrincipalUnitPadicUniformizer_isUniformizer F)]
    rw [hmax]
    exact ValuationTheory.DiscreteValuationField.Valuation.isAdicComplete F.valuation
  exact
    (WithTopology.homeomorph
      (α := F.valuationSubringˣ)
      (topology := adicUnitsTopology (uniformizerPowerIdeal pi 1))).symm.trans
      ((unitsEquivHigherUnitQuotientInverseLimitHomeomorph hpi).trans
        (Internal.uniformizerHigherUnitInverseLimitHomeomorphIntrinsic F))

theorem Internal.unitsHomeomorphHigherUnitQuotientInverseLimit_apply
    (F : CompleteDVF.{u, v} K) (x : F.valuationSubringˣ) (n : ℕ) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    letI : (n : ℕ) → TopologicalSpace
        (F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) :=
      fun _ => ⊥
    (Internal.unitsHomeomorphHigherUnitQuotientInverseLimit F x).1 n =
      QuotientGroup.mk x := by
  let pi := chosenPrincipalUnitPadicUniformizer F
  let : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal pi 1).adicTopology
  let : (n : ℕ) → TopologicalSpace
      (F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) :=
    fun _ => ⊥
  let : (n : ℕ) → TopologicalSpace
      (F.valuationSubringˣ ⧸ higherUnitSubgroup pi (n + 1)) :=
    fun _ => ⊥
  have hpi : Irreducible pi := chosenPrincipalUnitPadicUniformizer_irreducible F
  let : IsAdicComplete (uniformizerPowerIdeal pi 1) F.valuationSubring := by
    have hmax : uniformizerPowerIdeal pi 1 = F.maximalIdeal := by
      rw [uniformizerPowerIdeal, pow_one,
        ← F.maximalIdeal_eq_span_uniformizer
          (chosenPrincipalUnitPadicUniformizer_isUniformizer F)]
    rw [hmax]
    exact ValuationTheory.DiscreteValuationField.Valuation.isAdicComplete F.valuation
  change uniformizerHigherUnitQuotientEquiv F n
      (dvrHigherUnitQuotientInverseLimit_eval pi n
        (unitsEquivHigherUnitQuotientInverseLimitHomeomorph
          hpi
          (WithTopology.toTopology (adicUnitsTopology (uniformizerPowerIdeal pi 1)) x))) =
    QuotientGroup.mk x
  change uniformizerHigherUnitQuotientEquiv F n (QuotientGroup.mk x) =
    QuotientGroup.mk x
  exact uniformizerHigherUnitQuotientEquiv_mk F n x

abbrev Internal.principalUnitQuotientCarrier
    (F : CompleteDVF.{u, v} K) (n : ℕ) : Type u :=
  (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotient
    1 (n + 1)

def Internal.principalUnitQuotientCarrierTransition
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n) :
    Internal.principalUnitQuotientCarrier F n →*
      Internal.principalUnitQuotientCarrier F m := by
  let U := higherPrincipalUnitGroup.toPrincipalUnitFiltration F
  change U.principalUnitSubquotient 1 (n + 1) →*
    U.principalUnitSubquotient 1 (m + 1)
  refine U.principalUnitSubquotientLift 1 (n + 1)
    (U.principalUnitSubquotientMk 1 (m + 1)) ?_
  intro x hx
  rw [MonoidHom.mem_ker,
    U.principalUnitSubquotient_mk_eq_one_iff]
  change (x : F.valuationSubringˣ) ∈
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
      (m + 1)
  exact higherPrincipalUnitGroup.antitone F (Nat.succ_le_succ hmn) hx

@[simp] theorem Internal.principalUnitQuotientCarrierTransition_mk
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    principalUnitQuotientCarrierTransition F hmn
        ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
          1 (n + 1) x) =
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
        1 (m + 1) x :=
  rfl

abbrev Internal.principalUnitInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) : Type u :=
  compatibleGroupFamilies
    (Internal.principalUnitQuotientCarrier F)
    (fun {_ _} hmn => principalUnitQuotientCarrierTransition F hmn)

def Internal.principalUnitInverseLimitCarrierEval
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    Internal.principalUnitInverseLimitCarrier F →*
      Internal.principalUnitQuotientCarrier F n :=
  compatibleGroupFamiliesEval
    (Internal.principalUnitQuotientCarrier F)
    (fun {_ _} hmn => principalUnitQuotientCarrierTransition F hmn) n

@[simp]
theorem Internal.principalUnitInverseLimitCarrierEval_apply
    (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Internal.principalUnitInverseLimitCarrier F) :
    principalUnitInverseLimitCarrierEval F n x = x.1 n :=
  rfl

theorem Internal.principalUnitInverseLimitCarrier_compatible
    (F : CompleteDVF.{u, v} K)
    (x : Internal.principalUnitInverseLimitCarrier F)
    {m n : ℕ} (hmn : m ≤ n) :
    principalUnitQuotientCarrierTransition F hmn
        (principalUnitInverseLimitCarrierEval F n x) =
      principalUnitInverseLimitCarrierEval F m x :=
  compatibleGroupFamilies_transition
    (Internal.principalUnitQuotientCarrier F)
    (fun {_ _} hij => principalUnitQuotientCarrierTransition F hij) x hmn

theorem Internal.principalUnitInverseLimitCarrier_ext
    (F : CompleteDVF.{u, v} K)
    {x y : Internal.principalUnitInverseLimitCarrier F}
    (h : ∀ n, principalUnitInverseLimitCarrierEval F n x =
      principalUnitInverseLimitCarrierEval F n y) : x = y :=
  compatibleGroupFamilies_ext
    (Internal.principalUnitQuotientCarrier F)
    (fun {_ _} hij => principalUnitQuotientCarrierTransition F hij) h
end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.TensorNorm
section
open scoped BigOperators TensorProduct

noncomputable section

namespace LocalClassFieldTheory

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalFieldTheory
open ValuationTheory.Completion

universe u

variable {K L : Type u}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

def localTensorDetNorm
    (vK : AbsoluteValue K ℝ) :
    (LocalTensorAlgebra (L := L) vK)ˣ →*
      vK.Completionˣ :=
  Units.map (Algebra.norm vK.Completion)

def localTensorNormSubgroup
    (vK : AbsoluteValue K ℝ) :
    Subgroup vK.Completionˣ :=
  (localTensorDetNorm (K := K) (L := L) vK).range

section ChosenCompletion

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)

noncomputable def rightCosetCompletionAlgEquiv
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1)) :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI :
        Algebra vK.Completion
          (rightCosetExtensionEquiv vK hvK w q).1.Completion :=
      AbsoluteValue.completionAlgebra vK
        (rightCosetExtensionEquiv vK hvK w q).1
        (rightCosetExtensionEquiv vK hvK w q).2
    (rightCosetExtensionEquiv vK hvK w q).1.Completion ≃ₐ[
      vK.Completion] LocalizedCompletion vK w := by
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  letI :
      Algebra vK.Completion
        (rightCosetExtensionEquiv vK hvK w q).1.Completion :=
    AbsoluteValue.completionAlgebra vK
      (rightCosetExtensionEquiv vK hvK w q).1
      (rightCosetExtensionEquiv vK hvK w q).2
  let eConj :
      (rightCosetExtensionEquiv vK hvK w q).1.Completion ≃ₐ[
        vK.Completion] w.1.Completion :=
    { conjugateExtensionCompletionRingEquiv
        vK w (Quotient.out q) with
      commutes' :=
        conjugateExtensionCompletionRingEquiv_algebraMap
          vK w (Quotient.out q) }
  exact eConj.trans
    (localizedCompletionEquivCompletion vK hvK w).symm

theorem normUnits_rightCosetCompletionAlgEquiv
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1))
    (z :
      ((rightCosetExtensionEquiv vK hvK w q).1.Completion)ˣ) :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI :
        Algebra vK.Completion
          (rightCosetExtensionEquiv vK hvK w q).1.Completion :=
      AbsoluteValue.completionAlgebra vK
        (rightCosetExtensionEquiv vK hvK w q).1
        (rightCosetExtensionEquiv vK hvK w q).2
    letI : Module.Finite vK.Completion
        (rightCosetExtensionEquiv vK hvK w q).1.Completion :=
      completionModuleFinite vK hvK
        (rightCosetExtensionEquiv vK hvK w q)
    letI : Module.Finite vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    normUnits vK.Completion (LocalizedCompletion vK w)
        (Units.mapEquiv
          (rightCosetCompletionAlgEquiv
            vK hvK w q).toMulEquiv z) =
      Units.map (Algebra.norm vK.Completion) z := by
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ :
      Algebra vK.Completion
        (rightCosetExtensionEquiv vK hvK w q).1.Completion :=
    AbsoluteValue.completionAlgebra vK
      (rightCosetExtensionEquiv vK hvK w q).1
      (rightCosetExtensionEquiv vK hvK w q).2
  let _ : Module.Finite vK.Completion
      (rightCosetExtensionEquiv vK hvK w q).1.Completion :=
    completionModuleFinite vK hvK
      (rightCosetExtensionEquiv vK hvK w q)
  let _ : Module.Finite vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionModuleFinite vK hvK w
  apply Units.ext
  change
    Algebra.norm vK.Completion
        (rightCosetCompletionAlgEquiv vK hvK w q
          (z :
            (rightCosetExtensionEquiv
              vK hvK w q).1.Completion)) =
      Algebra.norm vK.Completion
        (z :
          (rightCosetExtensionEquiv
            vK hvK w q).1.Completion)
  exact Algebra.norm_eq_of_algEquiv
    (rightCosetCompletionAlgEquiv vK hvK w q) _

noncomputable def localTensorUnitsEquivChosenCoordinates :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    (LocalTensorAlgebra (L := L) vK)ˣ ≃*
      (InducedRightCosets
          (absoluteValueDecompositionGroup K w.1) →
        (LocalizedCompletion vK w)ˣ) := by
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  letI : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  exact
    (localTensorUnitsEquivCompletionProduct
      vK hvK).trans
      (completionProductUnitsEquivRightCosets
        vK hvK w)

noncomputable def decompositionRightCosetsFinset :
    Finset
      (InducedRightCosets
        (absoluteValueDecompositionGroup K w.1)) :=
  @Finset.univ _ (Fintype.ofFinite _)

omit [IsGalois K L] in
@[simp]
theorem mem_decompositionRightCosetsFinset
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1)) :
    q ∈ decompositionRightCosetsFinset
      (K := K) (vK := vK) (w := w) := by
  simp [decompositionRightCosetsFinset]

theorem normUnits_completionProductUnitsEquivRightCosets
    (p : ∀ w' : AbsoluteValueExtension vK L,
      w'.1.Completionˣ)
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1)) :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w'.1.Completion :=
      fun w' ↦ completionModuleFinite vK hvK w'
    letI : Module.Finite vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    normUnits vK.Completion (LocalizedCompletion vK w)
        (completionProductUnitsEquivRightCosets
          vK hvK w p q) =
      Units.map (Algebra.norm vK.Completion)
        (p (rightCosetExtensionEquiv vK hvK w q)) := by
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w'.1.Completion :=
    fun w' ↦ completionModuleFinite vK hvK w'
  let _ : Module.Finite vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionModuleFinite vK hvK w
  rw [← normUnits_rightCosetCompletionAlgEquiv
    vK hvK w q
      (p (rightCosetExtensionEquiv vK hvK w q))]
  congr 1

theorem localTensorDetNorm_eq_prod_chosenCoordinates
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w'.1.Completion :=
      fun w' ↦ completionModuleFinite vK hvK w'
    letI : Module.Finite vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    localTensorDetNorm (K := K) (L := L) vK z =
      ∏ q ∈ decompositionRightCosetsFinset
          (K := K) (vK := vK) (w := w),
        normUnits vK.Completion
          (LocalizedCompletion vK w)
          (localTensorUnitsEquivChosenCoordinates
            vK hvK w z q) := by
  classical
  let _ :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w'.1.Completion :=
    fun w' ↦ completionModuleFinite vK hvK w'
  let _ : Module.Finite vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionModuleFinite vK hvK w
  apply Units.ext
  change
    Algebra.norm vK.Completion
        (z : LocalTensorAlgebra (L := L) vK) =
      ((∏ q ∈ decompositionRightCosetsFinset
          (K := K) (vK := vK) (w := w),
        normUnits vK.Completion
          (LocalizedCompletion vK w)
          (localTensorUnitsEquivChosenCoordinates
            vK hvK w z q) : vK.Completionˣ) :
        vK.Completion)
  have hnorm :=
    RelativeIdeleGroup.localNorm_units_eq_prod
      vK hvK z
  change
    Algebra.norm vK.Completion
        (z : LocalTensorAlgebra (L := L) vK) =
      ∏ w' : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK
            (z : LocalTensorAlgebra (L := L) vK) w')
    at hnorm
  rw [hnorm]
  change
    (∏ w' : AbsoluteValueExtension vK L,
      Algebra.norm vK.Completion
        (completionTensorDecomposition_left
          (K := K) (L := L) vK hvK
          (z : LocalTensorAlgebra (L := L) vK) w')) =
      Units.coeHom vK.Completion
        (∏ q ∈ decompositionRightCosetsFinset
            (K := K) (vK := vK) (w := w),
          normUnits vK.Completion
            (LocalizedCompletion vK w)
            (localTensorUnitsEquivChosenCoordinates
              vK hvK w z q))
  rw [map_prod]
  rw [show decompositionRightCosetsFinset
      (K := K) (vK := vK) (w := w) =
      Finset.univ by
    ext q
    simp]
  rw [← (rightCosetExtensionEquiv
    vK hvK w).prod_comp]
  apply Finset.prod_congr rfl
  intro q _
  have h :=
    normUnits_completionProductUnitsEquivRightCosets
      vK hvK w
      (localTensorUnitsEquivCompletionProduct vK hvK z) q
  exact (congrArg (fun x : vK.Completionˣ ↦
    (x : vK.Completion)) h).symm

theorem localTensorNormSubgroup_eq_localNormSubgroup
    (hvK : vK.IsNontrivial) :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : Module.Finite vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    localTensorNormSubgroup (K := K) (L := L) vK =
      localNormSubgroup vK.Completion
        (LocalizedCompletion vK w) := by
  classical
  let _ :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w'.1.Completion :=
    fun w' ↦ completionModuleFinite vK hvK w'
  let _ : Module.Finite vK.Completion
      (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
  ext x
  change
    (∃ z : (LocalTensorAlgebra (L := L) vK)ˣ,
      localTensorDetNorm (K := K) (L := L) vK z = x) ↔
      ∃ y : (LocalizedCompletion vK w)ˣ,
        normUnits vK.Completion
          (LocalizedCompletion vK w) y = x
  constructor
  · rintro ⟨z, rfl⟩
    refine
      ⟨∏ q ∈ decompositionRightCosetsFinset
          (K := K) (vK := vK) (w := w),
        localTensorUnitsEquivChosenCoordinates
          vK hvK w z q, ?_⟩
    rw [map_prod,
      localTensorDetNorm_eq_prod_chosenCoordinates
        vK hvK w z]
  · rintro ⟨y, rfl⟩
    let q₀ : InducedRightCosets
        (absoluteValueDecompositionGroup K w.1) :=
      Quotient.mk'' (1 : L ≃ₐ[K] L)
    let f :
        InducedRightCosets
            (absoluteValueDecompositionGroup K w.1) →
          (LocalizedCompletion vK w)ˣ :=
      fun q ↦ if q₀ = q then y else 1
    let z : (LocalTensorAlgebra (L := L) vK)ˣ :=
      (localTensorUnitsEquivChosenCoordinates
        vK hvK w).symm f
    refine ⟨z, ?_⟩
    rw [localTensorDetNorm_eq_prod_chosenCoordinates
      vK hvK w z]
    change
      (∏ q ∈ decompositionRightCosetsFinset
          (K := K) (vK := vK) (w := w),
        normUnits vK.Completion
          (LocalizedCompletion vK w)
          (localTensorUnitsEquivChosenCoordinates
            vK hvK w z q)) =
        normUnits vK.Completion
          (LocalizedCompletion vK w) y
    rw [(localTensorUnitsEquivChosenCoordinates
      vK hvK w).apply_symm_apply f]
    have hq₀ :
        q₀ ∈ decompositionRightCosetsFinset
          (K := K) (vK := vK) (w := w) :=
      mem_decompositionRightCosetsFinset
        (K := K) (vK := vK) (w := w) q₀
    simpa only [f, apply_ite, map_one] using
      Finset.prod_ite_eq_of_mem
        (decompositionRightCosetsFinset
          (K := K) (vK := vK) (w := w))
        q₀
        (fun _ ↦
          normUnits vK.Completion
            (LocalizedCompletion vK w) y)
        hq₀

end ChosenCompletion

end LocalClassFieldTheory
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.TopologyModelTypes
section
noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

noncomputable abbrev principalUnitAdicTopology
    (F : CompleteDVF.{u, v} K) :
    TopologicalSpace
      (Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) := by
  letI : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
  exact inferInstance

structure AdicPrincipalUnits (F : CompleteDVF.{u, v} K) where

  val : Additive
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)

namespace AdicPrincipalUnits

def equiv (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) where
  toFun := AdicPrincipalUnits.val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

noncomputable instance (F : CompleteDVF.{u, v} K) :
    TopologicalSpace (AdicPrincipalUnits F) :=
  (principalUnitAdicTopology F).induced AdicPrincipalUnits.val

noncomputable def homeomorph (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃ₜ
      WithTopology
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1))
        (principalUnitAdicTopology F) where
  toEquiv := (equiv F).trans
    (WithTopology.equiv _ (principalUnitAdicTopology F)).symm
  continuous_toFun := by
    let : TopologicalSpace
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :=
      principalUnitAdicTopology F
    change Continuous fun x : AdicPrincipalUnits F =>
      WithTopology.toTopology (principalUnitAdicTopology F) x.val
    exact
      (WithTopology.continuous_toTopology (principalUnitAdicTopology F)).comp
        continuous_induced_dom
  continuous_invFun := by
    let : TopologicalSpace
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :=
      principalUnitAdicTopology F
    change Continuous fun x : WithTopology
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1))
        (principalUnitAdicTopology F) =>
      (⟨x.ofTopology⟩ : AdicPrincipalUnits F)
    exact
      continuous_induced_rng.2
        (WithTopology.continuous_ofTopology (principalUnitAdicTopology F))

instance (F : CompleteDVF.{u, v} K) : AddCommGroup (AdicPrincipalUnits F) :=
  (equiv F).addCommGroup

def of (F : CompleteDVF.{u, v} K)
    (x : Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    AdicPrincipalUnits F :=
  ⟨x⟩

@[simp] theorem val_of (F : CompleteDVF.{u, v} K)
    (x : Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    (of F x).val = x := rfl

@[simp] theorem of_val (F : CompleteDVF.{u, v} K)
    (x : AdicPrincipalUnits F) : of F x.val = x := by
  cases x
  rfl

def addEquiv (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃+
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :=
  (equiv F).addEquiv

end AdicPrincipalUnits

structure DiscretePrincipalUnitQuotient
    (F : CompleteDVF.{u, v} K) (n : ℕ) where

  val : Additive (Internal.principalUnitQuotientCarrier F n)

namespace DiscretePrincipalUnitQuotient

theorem ext {F : CompleteDVF.{u, v} K} {n : ℕ}
    {x y : DiscretePrincipalUnitQuotient F n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

def equiv (F : CompleteDVF.{u, v} K) (n : ℕ) :
    DiscretePrincipalUnitQuotient F n ≃
      Additive (Internal.principalUnitQuotientCarrier F n) where
  toFun := DiscretePrincipalUnitQuotient.val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

instance (F : CompleteDVF.{u, v} K) (n : ℕ) :
    TopologicalSpace (DiscretePrincipalUnitQuotient F n) := ⊥

instance (F : CompleteDVF.{u, v} K) (n : ℕ) :
    DiscreteTopology (DiscretePrincipalUnitQuotient F n) :=
  ⟨rfl⟩

instance (F : CompleteDVF.{u, v} K) (n : ℕ) :
    AddCommGroup (DiscretePrincipalUnitQuotient F n) :=
  (equiv F n).addCommGroup

def addEquiv (F : CompleteDVF.{u, v} K) (n : ℕ) :
    DiscretePrincipalUnitQuotient F n ≃+
      Additive (Internal.principalUnitQuotientCarrier F n) :=
  (equiv F n).addEquiv

@[simp] theorem addEquiv_apply (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : DiscretePrincipalUnitQuotient F n) :
    addEquiv F n x = x.val :=
  rfl

def of (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F n)) :
    DiscretePrincipalUnitQuotient F n :=
  ⟨x⟩

@[simp] theorem addEquiv_symm_apply (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F n)) :
    (addEquiv F n).symm x = of F n x :=
  rfl

@[simp] theorem val_of (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F n)) :
    (of F n x).val = x := rfl

@[simp] theorem addEquiv_of (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F n)) :
    addEquiv F n (of F n x) = x := by
  rw [addEquiv_apply, val_of]

@[simp] theorem of_val (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : DiscretePrincipalUnitQuotient F n) :
    of F n x.val = x := by
  cases x
  rfl

end DiscretePrincipalUnitQuotient

noncomputable abbrev principalUnitProdiscreteTopology
    (F : CompleteDVF.{u, v} K) :
    TopologicalSpace (Additive (Internal.principalUnitInverseLimitCarrier F)) := by
  letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  exact inferInstance

structure PrincipalUnitProdiscreteLimit (F : CompleteDVF.{u, v} K) where

  val : Additive (Internal.principalUnitInverseLimitCarrier F)

namespace PrincipalUnitProdiscreteLimit

def equiv (F : CompleteDVF.{u, v} K) :
    PrincipalUnitProdiscreteLimit F ≃
      Additive (Internal.principalUnitInverseLimitCarrier F) where
  toFun := PrincipalUnitProdiscreteLimit.val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

noncomputable instance (F : CompleteDVF.{u, v} K) :
    TopologicalSpace (PrincipalUnitProdiscreteLimit F) :=
  (principalUnitProdiscreteTopology F).induced PrincipalUnitProdiscreteLimit.val

noncomputable def homeomorph (F : CompleteDVF.{u, v} K) :
    PrincipalUnitProdiscreteLimit F ≃ₜ
      WithTopology
        (Additive (Internal.principalUnitInverseLimitCarrier F))
        (principalUnitProdiscreteTopology F) where
  toEquiv := (equiv F).trans
    (WithTopology.equiv _ (principalUnitProdiscreteTopology F)).symm
  continuous_toFun := by
    let : TopologicalSpace
        (Additive (Internal.principalUnitInverseLimitCarrier F)) :=
      principalUnitProdiscreteTopology F
    change Continuous fun x : PrincipalUnitProdiscreteLimit F =>
      WithTopology.toTopology (principalUnitProdiscreteTopology F) x.val
    exact
      (WithTopology.continuous_toTopology (principalUnitProdiscreteTopology F)).comp
        continuous_induced_dom
  continuous_invFun := by
    let : TopologicalSpace
        (Additive (Internal.principalUnitInverseLimitCarrier F)) :=
      principalUnitProdiscreteTopology F
    change Continuous fun x : WithTopology
        (Additive (Internal.principalUnitInverseLimitCarrier F))
        (principalUnitProdiscreteTopology F) =>
      (⟨x.ofTopology⟩ : PrincipalUnitProdiscreteLimit F)
    exact
      continuous_induced_rng.2
        (WithTopology.continuous_ofTopology (principalUnitProdiscreteTopology F))

instance (F : CompleteDVF.{u, v} K) :
    AddCommGroup (PrincipalUnitProdiscreteLimit F) :=
  (equiv F).addCommGroup

def addEquiv (F : CompleteDVF.{u, v} K) :
    PrincipalUnitProdiscreteLimit F ≃+
      Additive (Internal.principalUnitInverseLimitCarrier F) :=
  (equiv F).addEquiv

@[simp] theorem addEquiv_apply (F : CompleteDVF.{u, v} K)
    (x : PrincipalUnitProdiscreteLimit F) :
    addEquiv F x = x.val :=
  rfl

def of (F : CompleteDVF.{u, v} K)
    (x : Additive (Internal.principalUnitInverseLimitCarrier F)) :
    PrincipalUnitProdiscreteLimit F :=
  ⟨x⟩

@[simp] theorem addEquiv_symm_apply (F : CompleteDVF.{u, v} K)
    (x : Additive (Internal.principalUnitInverseLimitCarrier F)) :
    (addEquiv F).symm x = of F x :=
  rfl

@[simp] theorem val_of (F : CompleteDVF.{u, v} K)
    (x : Additive (Internal.principalUnitInverseLimitCarrier F)) :
    (of F x).val = x := rfl

@[simp] theorem of_val (F : CompleteDVF.{u, v} K)
    (x : PrincipalUnitProdiscreteLimit F) : of F x.val = x := by
  cases x
  rfl

def coordinate (F : CompleteDVF.{u, v} K) (n : ℕ) :
    PrincipalUnitProdiscreteLimit F →+
      DiscretePrincipalUnitQuotient F n :=
  (DiscretePrincipalUnitQuotient.addEquiv F n).symm.toAddMonoidHom.comp
    ((MonoidHom.toAdditive
      (Internal.principalUnitInverseLimitCarrierEval F n)).comp
        (addEquiv F).toAddMonoidHom)

@[simp] theorem coordinate_apply (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : PrincipalUnitProdiscreteLimit F) :
    coordinate F n x = DiscretePrincipalUnitQuotient.of F n
      (Additive.ofMul
        (Internal.principalUnitInverseLimitCarrierEval F n
          (Additive.toMul (addEquiv F x)))) :=
  rfl

end PrincipalUnitProdiscreteLimit

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.InverseLimitTopology
section
noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

noncomputable def Internal.principalUnitQuotientCarrierToFull
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    Internal.principalUnitQuotientCarrier F n →*
      F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1) :=
  ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
      1 (n + 1)).subtype.comp
    ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientEquivClassInQuotientOfLe
      (Nat.le_add_left 1 n)).toMonoidHom

@[simp] theorem Internal.principalUnitQuotientCarrierToFull_mk
    (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    principalUnitQuotientCarrierToFull F n
        ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
          1 (n + 1) x) =
      (QuotientGroup.mk (x : F.valuationSubringˣ) :
        F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) := by
  exact
    (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).coe_principalUnitSubquotientEquivClassInQuotientOfLe_mk
        (Nat.le_add_left 1 n) x

theorem Internal.principalUnitQuotientCarrierToFull_injective
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    Function.Injective (principalUnitQuotientCarrierToFull F n) := by
  exact Subtype.val_injective.comp
    ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientEquivClassInQuotientOfLe
        (Nat.le_add_left 1 n)).injective

def Internal.principalUnitToClassInFullQuotient
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →*
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
        1 (n + 1) where
  toFun x :=
    ⟨QuotientGroup.mk (x : F.valuationSubringˣ),
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient_mk_mem
        x.property⟩
  map_one' := by ext; rfl
  map_mul' x y := by ext; rfl

@[simp] theorem Internal.principalUnitQuotientCarrierEquivClass_symm_toClass
    (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientEquivClassInQuotientOfLe
          (Nat.le_add_left 1 n)).symm
        (principalUnitToClassInFullQuotient F n x) =
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
        1 (n + 1) x := by
  apply ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientEquivClassInQuotientOfLe
      (Nat.le_add_left 1 n)).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  exact ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).coe_principalUnitSubquotientEquivClassInQuotientOfLe_mk
      (Nat.le_add_left 1 n) x).symm

theorem Internal.principalUnitQuotientCarrierToFull_transition
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n)
    (q : Internal.principalUnitQuotientCarrier F n) :
    higherUnitQuotientTransition F hmn
        (principalUnitQuotientCarrierToFull F n q) =
      principalUnitQuotientCarrierToFull F m
        (principalUnitQuotientCarrierTransition F hmn q) := by
  refine
    AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
      (motive := fun q =>
        higherUnitQuotientTransition F hmn
            (principalUnitQuotientCarrierToFull F n q) =
          principalUnitQuotientCarrierToFull F m
            (principalUnitQuotientCarrierTransition F hmn q))
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F) 1 (n + 1) q ?_
  intro x
  exact (congrArg (higherUnitQuotientTransition F hmn)
    (principalUnitQuotientCarrierToFull_mk F n x)).trans
      (principalUnitQuotientCarrierToFull_mk F m x).symm

noncomputable def Internal.principalUnitInverseLimitCarrierToFull
    (F : CompleteDVF.{u, v} K) :
    Internal.principalUnitInverseLimitCarrier F →*
      Internal.higherUnitInverseLimitCarrier F where
  toFun q :=
    ⟨fun n => principalUnitQuotientCarrierToFull F n (q.1 n), by
      intro m n hmn
      rw [principalUnitQuotientCarrierToFull_transition, q.2 hmn]⟩
  map_one' := by
    apply Subtype.ext
    funext n
    change principalUnitQuotientCarrierToFull F n 1 = 1
    exact map_one _
  map_mul' q r := by
    apply Subtype.ext
    funext n
    change principalUnitQuotientCarrierToFull F n (q.1 n * r.1 n) =
      principalUnitQuotientCarrierToFull F n (q.1 n) *
        principalUnitQuotientCarrierToFull F n (r.1 n)
    exact map_mul _ _ _

def Internal.principalUnitToInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →*
      Internal.principalUnitInverseLimitCarrier F where
  toFun x :=
    ⟨fun n =>
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
          1 (n + 1) x, by
      intro m n hmn
      exact principalUnitQuotientCarrierTransition_mk F hmn x⟩
  map_one' := by ext n; rfl
  map_mul' x y := by ext n; rfl

theorem Internal.principalUnitInverseLimitCarrierToFull_to
    (F : CompleteDVF.{u, v} K) (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    principalUnitInverseLimitCarrierToFull F
        (principalUnitToInverseLimitCarrier F x) =
      unitsEquivHigherUnitQuotientInverseLimit F
        (x : F.valuationSubringˣ) := by
  ext n
  rw [unitsEquivHigherUnitQuotientInverseLimit_apply]
  exact principalUnitQuotientCarrierToFull_mk F n x

theorem Internal.principalUnitQuotientCarrierToFull_zero_eq_one
    (F : CompleteDVF.{u, v} K)
    (q : Internal.principalUnitQuotientCarrier F 0) :
    principalUnitQuotientCarrierToFull F 0 q = 1 := by
  refine
    AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
      (motive := fun q => principalUnitQuotientCarrierToFull F 0 q = 1)
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F) 1 1 q ?_
  intro x
  exact (principalUnitQuotientCarrierToFull_mk F 0 x).trans
    ((QuotientGroup.eq_one_iff (x : F.valuationSubringˣ)).2 x.property)

noncomputable def Internal.principalUnitInverseLimitCarrierInv
    (F : CompleteDVF.{u, v} K)
    (q : Internal.principalUnitInverseLimitCarrier F) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 := by
  let e := unitsEquivHigherUnitQuotientInverseLimit F
  let qfull := principalUnitInverseLimitCarrierToFull F q
  refine ⟨e.symm qfull, ?_⟩
  rw [← QuotientGroup.eq_one_iff]
  calc
    (QuotientGroup.mk (e.symm qfull) :
        F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) =
        (e (e.symm qfull)).1 0 :=
      (unitsEquivHigherUnitQuotientInverseLimit_apply F (e.symm qfull) 0).symm
    _ = qfull.1 0 := by rw [e.apply_symm_apply]
    _ = 1 := principalUnitQuotientCarrierToFull_zero_eq_one F (q.1 0)

theorem Internal.unitsEquiv_principalUnitInverseLimitCarrierInv
    (F : CompleteDVF.{u, v} K)
    (q : Internal.principalUnitInverseLimitCarrier F) :
    unitsEquivHigherUnitQuotientInverseLimit F
        (principalUnitInverseLimitCarrierInv F q : F.valuationSubringˣ) =
      principalUnitInverseLimitCarrierToFull F q := by
  exact (unitsEquivHigherUnitQuotientInverseLimit F).apply_symm_apply _

noncomputable def Internal.principalUnitMulEquivInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Internal.principalUnitInverseLimitCarrier F where
  toFun := principalUnitToInverseLimitCarrier F
  invFun := principalUnitInverseLimitCarrierInv F
  left_inv x := by
    apply Subtype.ext
    change
      (unitsEquivHigherUnitQuotientInverseLimit F).symm
          (principalUnitInverseLimitCarrierToFull F
            (principalUnitToInverseLimitCarrier F x)) =
        (x : F.valuationSubringˣ)
    rw [principalUnitInverseLimitCarrierToFull_to]
    exact (unitsEquivHigherUnitQuotientInverseLimit F).symm_apply_apply _
  right_inv q := by
    ext n
    apply principalUnitQuotientCarrierToFull_injective F n
    change
      principalUnitQuotientCarrierToFull F n
          ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
            1 (n + 1) (principalUnitInverseLimitCarrierInv F q)) =
        principalUnitQuotientCarrierToFull F n (q.1 n)
    rw [principalUnitQuotientCarrierToFull_mk]
    calc
      (QuotientGroup.mk
          (principalUnitInverseLimitCarrierInv F q : F.valuationSubringˣ) :
          F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) =
          (unitsEquivHigherUnitQuotientInverseLimit F
            (principalUnitInverseLimitCarrierInv F q :
              F.valuationSubringˣ)).1 n :=
        (unitsEquivHigherUnitQuotientInverseLimit_apply F _ n).symm
      _ = (principalUnitInverseLimitCarrierToFull F q).1 n := by
        rw [unitsEquiv_principalUnitInverseLimitCarrierInv]
      _ = principalUnitQuotientCarrierToFull F n (q.1 n) := rfl
  map_mul' x y := by
    exact (principalUnitToInverseLimitCarrier F).map_mul x y

noncomputable def Internal.principalUnitHomeomorphInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
      fun _ => ⊥
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃ₜ
      Internal.principalUnitInverseLimitCarrier F := by
  let pi := chosenPrincipalUnitPadicUniformizer F
  letI : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal pi 1).adicTopology
  letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  letI : (n : ℕ) → DiscreteTopology (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⟨rfl⟩
  let fullQuotientTopology (n : ℕ) : TopologicalSpace
      (F.valuationSubringˣ ⧸
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
          (n + 1)) := ⊥
  letI : (n : ℕ) → TopologicalSpace
      (F.valuationSubringˣ ⧸
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
          (n + 1)) :=
    fullQuotientTopology
  letI : (n : ℕ) → DiscreteTopology
      (F.valuationSubringˣ ⧸
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
          (n + 1)) :=
    fun _ => ⟨rfl⟩
  let e := principalUnitMulEquivInverseLimitCarrier F
  let hfull := Internal.unitsHomeomorphHigherUnitQuotientInverseLimit F
  refine
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change Continuous fun x => e x
    exact Continuous.subtype_mk
      (continuous_pi fun n => by
        change Continuous fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 =>
          (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
            1 (n + 1) x
        have hfullCoord : Continuous fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 =>
            (QuotientGroup.mk (x : F.valuationSubringˣ) :
              F.valuationSubringˣ ⧸
                (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                  (n + 1)) := by
          have hsub : Continuous fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 =>
              (x : F.valuationSubringˣ) := continuous_subtype_val
          have hcoord : Continuous fun z : Internal.higherUnitInverseLimitCarrier F =>
              z.1 n :=
            (continuous_apply n).comp continuous_subtype_val
          have h := hcoord.comp (hfull.continuous.comp hsub)
          convert h using 1
          funext x
          have hx :=
            Internal.unitsHomeomorphHigherUnitQuotientInverseLimit_apply
              F (x : F.valuationSubringˣ) n
          simpa only [hfull, Function.comp_apply] using hx.symm
        let f := principalUnitQuotientCarrierToFull F n
        let decode :
            (F.valuationSubringˣ ⧸
              (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                (n + 1)) →
              Internal.principalUnitQuotientCarrier F n :=
          Function.invFun f
        have hdecode : Continuous decode :=
          continuous_of_discreteTopology
        have hstage : Continuous fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 =>
            decode
              (QuotientGroup.mk (x : F.valuationSubringˣ) :
                F.valuationSubringˣ ⧸
                  (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                    (n + 1)) :=
          hdecode.comp hfullCoord
        convert hstage using 1
        funext x
        symm
        change Function.invFun f
            (QuotientGroup.mk (x : F.valuationSubringˣ) :
              F.valuationSubringˣ ⧸
                (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                  (n + 1)) =
          (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
            1 (n + 1) x
        rw [← principalUnitQuotientCarrierToFull_mk F n x]
        exact Function.leftInverse_invFun
          (principalUnitQuotientCarrierToFull_injective F n) _)
      (fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 => by
        intro i j hij
        exact (e x).2 hij)
  · have hToFull : Continuous fun q : Internal.principalUnitInverseLimitCarrier F =>
        principalUnitInverseLimitCarrierToFull F q := by
      exact Continuous.subtype_mk
        (continuous_pi fun n => by
          change Continuous fun q : Internal.principalUnitInverseLimitCarrier F =>
            principalUnitQuotientCarrierToFull F n (q.1 n)
          exact continuous_of_discreteTopology.comp
            ((continuous_apply n).comp continuous_subtype_val))
        (fun q : Internal.principalUnitInverseLimitCarrier F => by
          intro i j hij
          exact (principalUnitInverseLimitCarrierToFull F q).2 hij)
    have hInvFull : Continuous fun q : Internal.principalUnitInverseLimitCarrier F =>
        hfull.symm (principalUnitInverseLimitCarrierToFull F q) :=
      hfull.continuous_symm.comp hToFull
    change Continuous fun q => e.symm q
    exact Continuous.subtype_mk
      (by
        convert hInvFull using 1
        funext q
        change
          (principalUnitInverseLimitCarrierInv F q : F.valuationSubringˣ) =
            hfull.symm (principalUnitInverseLimitCarrierToFull F q)
        apply hfull.injective
        rw [hfull.apply_symm_apply]
        ext n
        change
          (hfull
            (principalUnitInverseLimitCarrierInv F q :
              F.valuationSubringˣ)).1 n =
            (principalUnitInverseLimitCarrierToFull F q).1 n
        calc
          (hfull
              (principalUnitInverseLimitCarrierInv F q :
                F.valuationSubringˣ)).1 n =
              (QuotientGroup.mk
                (principalUnitInverseLimitCarrierInv F q :
                  F.valuationSubringˣ) :
              F.valuationSubringˣ ⧸
                (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                  (n + 1)) := by
            simpa only [hfull] using
              (Internal.unitsHomeomorphHigherUnitQuotientInverseLimit_apply F
                (principalUnitInverseLimitCarrierInv F q :
                  F.valuationSubringˣ) n)
          _ =
              (unitsEquivHigherUnitQuotientInverseLimit F
                (principalUnitInverseLimitCarrierInv F q :
                  F.valuationSubringˣ)).1 n :=
            (unitsEquivHigherUnitQuotientInverseLimit_apply F _ n).symm
          _ = (principalUnitInverseLimitCarrierToFull F q).1 n := by
            rw [unitsEquiv_principalUnitInverseLimitCarrierInv])
      (fun q : Internal.principalUnitInverseLimitCarrier F => (e.symm q).property)

@[simp] theorem Internal.principalUnitMulEquivInverseLimitCarrier_apply
    (F : CompleteDVF.{u, v} K)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) (n : ℕ) :
    principalUnitInverseLimitCarrierEval F n
        (principalUnitMulEquivInverseLimitCarrier F x) =
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
        1 (n + 1) x :=
  rfl

noncomputable def Internal.principalUnitAddEquivInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) ≃+
      Additive (Internal.principalUnitInverseLimitCarrier F) where
  toFun x := Additive.ofMul
    (principalUnitMulEquivInverseLimitCarrier F (Additive.toMul x))
  invFun x := Additive.ofMul
    ((principalUnitMulEquivInverseLimitCarrier F).symm (Additive.toMul x))
  left_inv x := by
    change Additive.ofMul
        ((principalUnitMulEquivInverseLimitCarrier F).symm
          (principalUnitMulEquivInverseLimitCarrier F (Additive.toMul x))) = x
    rw [(principalUnitMulEquivInverseLimitCarrier F).symm_apply_apply]
    rfl
  right_inv x := by
    change Additive.ofMul
        (principalUnitMulEquivInverseLimitCarrier F
          ((principalUnitMulEquivInverseLimitCarrier F).symm
            (Additive.toMul x))) = x
    rw [(principalUnitMulEquivInverseLimitCarrier F).apply_symm_apply]
    rfl
  map_add' x y := by
    change Additive.ofMul
        (principalUnitMulEquivInverseLimitCarrier F
          (Additive.toMul x * Additive.toMul y)) =
      Additive.ofMul
        (principalUnitMulEquivInverseLimitCarrier F (Additive.toMul x) *
          principalUnitMulEquivInverseLimitCarrier F (Additive.toMul y))
    rw [map_mul]

noncomputable def Internal.principalUnitAddHomeomorphInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
      fun _ => ⊥
    Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) ≃ₜ
      Additive (Internal.principalUnitInverseLimitCarrier F) :=
  Internal.principalUnitHomeomorphInverseLimitCarrier F

@[simp]
theorem Internal.principalUnitAddHomeomorphInverseLimitCarrier_apply
    (F : CompleteDVF.{u, v} K)
    (x : Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    letI : (n : ℕ) → TopologicalSpace
        (Internal.principalUnitQuotientCarrier F n) := fun _ => ⊥
    Internal.principalUnitAddHomeomorphInverseLimitCarrier F x =
      Internal.principalUnitAddEquivInverseLimitCarrier F x :=
  rfl

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.FiniteQuotientPadicModule
section
namespace LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

theorem isOpen_ker_padicIntToZModPow
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsOpen
      ((RingHom.ker (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) :
        Ideal ℤ_[p]) : Set ℤ_[p]) := by
  rw [PadicInt.ker_toZModPow]
  have hp0 : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hr : (p : ℝ) ^ (-n : ℤ) ≠ 0 := zpow_ne_zero (-n : ℤ) hp0
  have hball :
      IsOpen (Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-n : ℤ))) :=
    IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) hr
  have heq :
      ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) =
        Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-n : ℤ)) := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm
  rw [heq]
  exact hball

theorem Internal.continuous_padicIntToZModPow
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    @Continuous ℤ_[p] (ZMod (p ^ n))
      (inferInstance : TopologicalSpace ℤ_[p]) ⊥
      (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  let : TopologicalSpace (ZMod (p ^ n)) := ⊥
  let : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
  apply continuous_of_continuousAt_zero
    (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n))
  rw [ContinuousAt, nhds_discrete (ZMod (p ^ n)), map_zero, Filter.tendsto_pure]
  exact (isOpen_ker_padicIntToZModPow p n).mem_nhds
    (RingHom.ker (PadicInt.toZModPow n)).zero_mem

end LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

noncomputable section

namespace LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

open ValuationTheory.DiscreteValuationField
open Internal

universe u v

variable {K : Type u} [Field K]

def Internal.principalUnitQuotientCarrierTransitionAdd
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n) :
    Additive (Internal.principalUnitQuotientCarrier F n) →+
      Additive (Internal.principalUnitQuotientCarrier F m) where
  toFun x := Additive.ofMul
    (principalUnitQuotientCarrierTransition F hmn (Additive.toMul x))
  map_zero' := by
    change Additive.ofMul
        (principalUnitQuotientCarrierTransition F hmn 1) = Additive.ofMul 1
    rw [map_one]
  map_add' x y := by
    change Additive.ofMul
        (principalUnitQuotientCarrierTransition F hmn
          (Additive.toMul x * Additive.toMul y)) =
      Additive.ofMul
        (principalUnitQuotientCarrierTransition F hmn (Additive.toMul x) *
          principalUnitQuotientCarrierTransition F hmn (Additive.toMul y))
    rw [map_mul]

namespace DiscretePrincipalUnitQuotient

def transition (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n) :
    DiscretePrincipalUnitQuotient F n →+
      DiscretePrincipalUnitQuotient F m where
  toFun x := of F m
    (Internal.principalUnitQuotientCarrierTransitionAdd F hmn x.val)
  map_zero' := by
    apply (addEquiv F m).injective
    change Internal.principalUnitQuotientCarrierTransitionAdd F hmn 0 = 0
    exact (Internal.principalUnitQuotientCarrierTransitionAdd F hmn).map_zero
  map_add' x y := by
    apply (addEquiv F m).injective
    change Internal.principalUnitQuotientCarrierTransitionAdd F hmn
        (x.val + y.val) =
      Internal.principalUnitQuotientCarrierTransitionAdd F hmn x.val +
        Internal.principalUnitQuotientCarrierTransitionAdd F hmn y.val
    exact (Internal.principalUnitQuotientCarrierTransitionAdd F hmn).map_add x.val y.val

@[simp] theorem val_transition
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n)
    (x : DiscretePrincipalUnitQuotient F n) :
    (transition F hmn x).val =
      Internal.principalUnitQuotientCarrierTransitionAdd F hmn x.val :=
  rfl

end DiscretePrincipalUnitQuotient

end LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

noncomputable def principalUnitResidueDegree
    (F : LocalField.{u, v} K) : ℕ+ := by
  letI := Fintype.ofFinite F.residueField
  exact Classical.choose
    (FiniteField.card F.residueField F.residueCharacteristic)

theorem residueCharacteristic_prime_and_card_eq_pow_residueDegree
    (F : LocalField.{u, v} K) :
    F.residueCharacteristic.Prime ∧
      Nat.card F.residueField =
        F.residueCharacteristic ^ (principalUnitResidueDegree F : ℕ) := by
  let := Fintype.ofFinite F.residueField
  have h := Classical.choose_spec
    (FiniteField.card F.residueField F.residueCharacteristic)
  refine ⟨h.1, ?_⟩
  simpa [principalUnitResidueDegree, Nat.card_eq_fintype_card] using h.2

theorem principalUnitResidueDegree_unique
    (F : LocalField.{u, v} K) (d : ℕ+)
    (hcard :
      Nat.card F.residueField =
        F.residueCharacteristic ^ (d : ℕ)) :
    d = principalUnitResidueDegree F := by
  have hselected :=
    residueCharacteristic_prime_and_card_eq_pow_residueDegree F
  apply Subtype.ext
  apply Nat.pow_right_injective hselected.1.two_le
  exact hcard.symm.trans hselected.2

instance Internal.principalUnitQuotientCarrier_finite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := by
  have : Finite
      (F.valuationSubringˣ ⧸
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) (n + 1)) :=
    higherPrincipalUnitGroup.finite_unitsModHigherPrincipalUnitGroup_of_finite_residue
      F.toCompleteDVF (n + 1)
  exact Finite.of_injective
    (principalUnitQuotientCarrierToFull F.toCompleteDVF n)
    (principalUnitQuotientCarrierToFull_injective F.toCompleteDVF n)

theorem Internal.card_principalUnitQuotientCarrier_eq_residueCharacteristic_pow
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =
      F.residueCharacteristic ^ ((principalUnitResidueDegree F : ℕ) * n) := by
  have hcard :=
    higherPrincipalUnitGroup.card_principalUnitSubquotient_one_eq_residue_pow_of_uniformizer
      F.toCompleteDVF
      (chosenPrincipalUnitPadicUniformizer_isUniformizer F.toCompleteDVF)
      (Nat.le_add_left 1 n)
  rw [show n + 1 - 1 = n by omega] at hcard
  have hcard' :
      Nat.card (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =
        Nat.card F.residueField ^ n := by
    let e :
        Internal.principalUnitQuotientCarrier F.toCompleteDVF n ≃
          (higherPrincipalUnitGroup F.toCompleteDVF 1 ⧸
            (higherPrincipalUnitGroup F.toCompleteDVF (n + 1)).subgroupOf
              (higherPrincipalUnitGroup F.toCompleteDVF 1)) := by
      change
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration
            F.toCompleteDVF).principalUnitSubquotient 1 (n + 1) ≃
          ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
              F.toCompleteDVF).principalUnitSubgroup 1 ⧸
            ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
              F.toCompleteDVF).principalUnitSubgroup (n + 1)).subgroupOf
                ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
                  F.toCompleteDVF).principalUnitSubgroup 1))
      exact
        (AntitoneSubgroupFiltration.principalUnitSubquotientConcreteEquiv
          (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF)
          1 (n + 1)).toEquiv
    let : Finite
        (higherPrincipalUnitGroup F.toCompleteDVF 1 ⧸
          (higherPrincipalUnitGroup F.toCompleteDVF (n + 1)).subgroupOf
            (higherPrincipalUnitGroup F.toCompleteDVF 1)) :=
      Finite.of_equiv
        (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)
        e
    calc
      Nat.card (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =
          Nat.card
            (higherPrincipalUnitGroup F.toCompleteDVF 1 ⧸
              (higherPrincipalUnitGroup F.toCompleteDVF (n + 1)).subgroupOf
                (higherPrincipalUnitGroup F.toCompleteDVF 1)) :=
        Nat.card_congr e
      _ = Nat.card F.residueField ^ n := by
        exact hcard
  rw [hcard',
    (residueCharacteristic_prime_and_card_eq_pow_residueDegree F).2,
    pow_mul]

instance discretePrincipalUnitQuotientFinite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (DiscretePrincipalUnitQuotient F.toCompleteDVF n) :=
  Finite.of_injective
    (fun x : DiscretePrincipalUnitQuotient F.toCompleteDVF n => x.val)
    (DiscretePrincipalUnitQuotient.equiv F.toCompleteDVF n).injective

theorem card_discretePrincipalUnitQuotient_eq_residueCharacteristic_pow
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card (DiscretePrincipalUnitQuotient F.toCompleteDVF n) =
      F.residueCharacteristic ^ ((principalUnitResidueDegree F : ℕ) * n) := by
  rw [show
    Nat.card (DiscretePrincipalUnitQuotient F.toCompleteDVF n) =
        Nat.card
          (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) by
    exact
      Nat.card_congr
        (DiscretePrincipalUnitQuotient.equiv F.toCompleteDVF n)]
  calc
    Nat.card
        (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) =
        Nat.card
          (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) :=
      Nat.card_congr Additive.toMul
    _ = F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n) :=
      Internal.card_principalUnitQuotientCarrier_eq_residueCharacteristic_pow F n

theorem Internal.principalUnitQuotientCarrier_pow_residueCharacteristic_pow_eq_one
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : Internal.principalUnitQuotientCarrier F.toCompleteDVF n) :
    x ^ (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n)) = 1 := by
  rw [← card_principalUnitQuotientCarrier_eq_residueCharacteristic_pow F n]
  exact pow_card_eq_one'

theorem Internal.principalUnitQuotientCarrier_nsmul_residueCharacteristic_pow_eq_zero
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :
    (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n)) • x = 0 := by
  change Additive.ofMul
      ((Additive.toMul x) ^ (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n))) = Additive.ofMul 1
  rw [principalUnitQuotientCarrier_pow_residueCharacteristic_pow_eq_one]

theorem discretePrincipalUnitQuotient_nsmul_residueCharacteristic_pow_eq_zero
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : DiscretePrincipalUnitQuotient F.toCompleteDVF n) :
    (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n)) • x = 0 := by
  apply (DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n).injective
  simpa only [map_nsmul, map_zero,
    DiscretePrincipalUnitQuotient.addEquiv_apply] using
    Internal.principalUnitQuotientCarrier_nsmul_residueCharacteristic_pow_eq_zero
      F n x.val

noncomputable abbrev Internal.principalUnitQuotientCarrierZModModule
    (F : LocalField.{u, v} K) (n : ℕ) :
    Module
      (ZMod (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :=
  AddCommGroup.zmodModule
    (n := F.residueCharacteristic ^
      ((principalUnitResidueDegree F : ℕ) * n))
    (G := Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n))
    (principalUnitQuotientCarrier_nsmul_residueCharacteristic_pow_eq_zero F n)

noncomputable instance Internal.principalUnitQuotientCarrierPadicModule
    (F : LocalField.{u, v} K) (n : ℕ) :
    Module ℤ_[F.residueCharacteristic]
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := by
  letI := principalUnitQuotientCarrierZModModule F n
  exact Module.compHom _
    (PadicInt.toZModPow ((principalUnitResidueDegree F : ℕ) * n))

noncomputable instance discretePrincipalUnitQuotientPadicModule
    (F : LocalField.{u, v} K) (n : ℕ) :
    Module ℤ_[F.residueCharacteristic]
      (DiscretePrincipalUnitQuotient F.toCompleteDVF n) :=
  AddEquiv.module
    (β := Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n))
    ℤ_[F.residueCharacteristic]
    (DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n)

@[simp]
theorem DiscretePrincipalUnitQuotient.addEquiv_map_smul
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : ℤ_[F.residueCharacteristic])
    (x : DiscretePrincipalUnitQuotient F.toCompleteDVF n) :
    DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n (a • x) =
      a • DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n x :=
  rfl

noncomputable def Internal.principalUnitQuotientCarrierPadicScalar
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :
    Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := by
  letI := principalUnitQuotientCarrierZModModule F n
  exact PadicInt.toZModPow
    ((principalUnitResidueDegree F : ℕ) * n) a • x

@[simp] theorem Internal.principalUnitQuotientCarrierPadicScalar_eq_smul
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :
    principalUnitQuotientCarrierPadicScalar F n a x = a • x :=
  rfl

theorem Internal.continuous_principalUnitQuotientCarrierPadicScalar
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : TopologicalSpace
        (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := ⊥
    Continuous fun z : ℤ_[F.residueCharacteristic] ×
        Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =>
      principalUnitQuotientCarrierPadicScalar F n z.1 z.2 := by
  let p := F.residueCharacteristic
  let f : ℕ := principalUnitResidueDegree F
  let : TopologicalSpace
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := ⊥
  let : DiscreteTopology
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := ⟨rfl⟩
  let : TopologicalSpace (ZMod (p ^ (f * n))) := ⊥
  let : DiscreteTopology (ZMod (p ^ (f * n))) := ⟨rfl⟩
  let : Module (ZMod (p ^ (f * n)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := by
    simpa [p, f] using principalUnitQuotientCarrierZModModule F n
  have hred : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =>
      PadicInt.toZModPow (f * n) z.1 :=
    (Internal.continuous_padicIntToZModPow p (f * n)).comp continuous_fst
  have hact : Continuous fun z : ZMod (p ^ (f * n)) ×
      Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =>
      z.1 • z.2 :=
    continuous_of_discreteTopology
  change Continuous fun z : ℤ_[F.residueCharacteristic] ×
      Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =>
    PadicInt.toZModPow (f * n) z.1 • z.2
  exact hact.comp (hred.prodMk continuous_snd)

theorem continuous_discretePrincipalUnitQuotientPadic_smul
    (F : LocalField.{u, v} K) (n : ℕ) :
    Continuous fun z : ℤ_[F.residueCharacteristic] ×
        DiscretePrincipalUnitQuotient F.toCompleteDVF n =>
      z.1 • z.2 := by
  let : TopologicalSpace
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := ⊥
  let : DiscreteTopology
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := ⟨rfl⟩
  let e : DiscretePrincipalUnitQuotient F.toCompleteDVF n ≃ₜ
      Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) :=
    { toEquiv := DiscretePrincipalUnitQuotient.equiv F.toCompleteDVF n
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hpair : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      DiscretePrincipalUnitQuotient F.toCompleteDVF n =>
      (z.1, e z.2) :=
    continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have h := e.continuous_symm.comp
    ((Internal.continuous_principalUnitQuotientCarrierPadicScalar F n).comp hpair)
  refine h.congr fun z => ?_
  apply e.injective
  simp only [Function.comp_apply, e.apply_symm_apply]
  change
    Internal.principalUnitQuotientCarrierPadicScalar F n z.1
        (DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n z.2) =
      DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n (z.1 • z.2)
  rw [Internal.principalUnitQuotientCarrierPadicScalar_eq_smul,
    DiscretePrincipalUnitQuotient.addEquiv_map_smul]

theorem Internal.principalUnitQuotientCarrierTransitionAdd_map_smul
    (F : LocalField.{u, v} K) {m n : ℕ} (hmn : m ≤ n)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :
    principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn (a • x) =
      a • principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x := by
  let f : ℕ := principalUnitResidueDegree F
  let p : ℕ := F.residueCharacteristic
  have hlevels : f * m ≤ f * n := Nat.mul_le_mul_left f hmn
  let sourceModule : Module (ZMod (p ^ (f * n)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := by
    simpa [p, f] using principalUnitQuotientCarrierZModModule F n
  let targetModule : Module (ZMod (p ^ (f * m)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF m)) := by
    simpa [p, f] using principalUnitQuotientCarrierZModModule F m
  let targetModuleAtN : Module (ZMod (p ^ (f * n)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF m)) :=
    Module.compHom _
      (ZMod.castHom (pow_dvd_pow p hlevels) (ZMod (p ^ (f * m))))
  change
    principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn
        (PadicInt.toZModPow (f * n) a • x) =
      PadicInt.toZModPow (f * m) a •
        principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x
  calc
    principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn
        (PadicInt.toZModPow (f * n) a • x) =
        PadicInt.toZModPow (f * n) a •
          principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x :=
      ZMod.map_smul
        (principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn)
        _ _
    _ = (PadicInt.toZModPow (f * n) a).cast •
          principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x := rfl
    _ = PadicInt.toZModPow (f * m) a •
          principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x := by
      rw [PadicInt.cast_toZModPow (f * m) (f * n) hlevels]

namespace DiscretePrincipalUnitQuotient

noncomputable def transitionLinear
    (F : LocalField.{u, v} K) {m n : ℕ} (hmn : m ≤ n) :
    DiscretePrincipalUnitQuotient F.toCompleteDVF n →ₗ[
      ℤ_[F.residueCharacteristic]]
      DiscretePrincipalUnitQuotient F.toCompleteDVF m where
  toFun := transition F.toCompleteDVF hmn
  map_add' := fun x y => (transition F.toCompleteDVF hmn).map_add x y
  map_smul' a x := by
    have hx : (a • x).val = a • x.val := by
      simpa only [addEquiv_apply] using
        addEquiv_map_smul F n a x
    have hy :
        (a • transition F.toCompleteDVF hmn x).val =
          a • (transition F.toCompleteDVF hmn x).val := by
      simpa only [addEquiv_apply] using
        addEquiv_map_smul F m a (transition F.toCompleteDVF hmn x)
    apply (addEquiv F.toCompleteDVF m).injective
    simpa only [addEquiv_apply, val_transition, RingHom.id_apply, hx, hy] using
      Internal.principalUnitQuotientCarrierTransitionAdd_map_smul
        F hmn a x.val

end DiscretePrincipalUnitQuotient

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.ProdiscretePadicModule
section
noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

noncomputable instance Internal.principalUnitInverseLimitCarrierPadicSMul
    (F : LocalField.{u, v} K) :
    SMul ℤ_[F.residueCharacteristic]
      (Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF)) where
  smul a x := Additive.ofMul
    ⟨fun n => Additive.toMul
        (a • Additive.ofMul ((Additive.toMul x).1 n)), by
      intro m n hmn
      apply Additive.ofMul.injective
      change
        principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn
            (a • Additive.ofMul ((Additive.toMul x).1 n)) =
          a • Additive.ofMul ((Additive.toMul x).1 m)
      rw [principalUnitQuotientCarrierTransitionAdd_map_smul]
      change
        a • Additive.ofMul
            (principalUnitQuotientCarrierTransition F.toCompleteDVF hmn
              ((Additive.toMul x).1 n)) =
          a • Additive.ofMul ((Additive.toMul x).1 m)
      rw [(Additive.toMul x).2 hmn]⟩

@[simp] theorem Internal.principalUnitInverseLimitCarrierPadic_smul_apply
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF))
    (n : ℕ) :
    Additive.ofMul
        (Internal.principalUnitInverseLimitCarrierEval F.toCompleteDVF n
          (Additive.toMul (a • x))) =
      a • Additive.ofMul
        (Internal.principalUnitInverseLimitCarrierEval F.toCompleteDVF n
          (Additive.toMul x)) :=
  rfl

noncomputable instance Internal.principalUnitInverseLimitCarrierPadicModule
    (F : LocalField.{u, v} K) :
    Module ℤ_[F.residueCharacteristic]
      (Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF)) :=
  Module.ofMinimalAxioms
    (fun (a : ℤ_[F.residueCharacteristic])
        (x y : Additive
          (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF)) => by
      apply Additive.toMul.injective
      apply Subtype.ext
      funext n
      let : Module ℤ_[F.residueCharacteristic]
          (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :=
        principalUnitQuotientCarrierPadicModule F n
      apply Additive.ofMul.injective
      change
        a • (Additive.ofMul ((Additive.toMul x).1 n) +
          Additive.ofMul ((Additive.toMul y).1 n)) =
        a • Additive.ofMul ((Additive.toMul x).1 n) +
          a • Additive.ofMul ((Additive.toMul y).1 n)
      exact (principalUnitQuotientCarrierPadicModule F n).smul_add a
        (Additive.ofMul ((Additive.toMul x).1 n))
        (Additive.ofMul ((Additive.toMul y).1 n)))
    (fun (a b : ℤ_[F.residueCharacteristic])
        (x : Additive
          (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF)) => by
      apply Additive.toMul.injective
      apply Subtype.ext
      funext n
      let : Module ℤ_[F.residueCharacteristic]
          (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :=
        principalUnitQuotientCarrierPadicModule F n
      apply Additive.ofMul.injective
      change
        (a + b) • Additive.ofMul ((Additive.toMul x).1 n) =
          a • Additive.ofMul ((Additive.toMul x).1 n) +
            b • Additive.ofMul ((Additive.toMul x).1 n)
      exact (principalUnitQuotientCarrierPadicModule F n).add_smul a b
        (Additive.ofMul ((Additive.toMul x).1 n)))
    (fun (a b : ℤ_[F.residueCharacteristic])
        (x : Additive
          (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF)) => by
      apply Additive.toMul.injective
      apply Subtype.ext
      funext n
      let : Module ℤ_[F.residueCharacteristic]
          (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :=
        principalUnitQuotientCarrierPadicModule F n
      apply Additive.ofMul.injective
      change
        (a * b) • Additive.ofMul ((Additive.toMul x).1 n) =
          a • b • Additive.ofMul ((Additive.toMul x).1 n)
      exact (principalUnitQuotientCarrierPadicModule F n).mul_smul a b
        (Additive.ofMul ((Additive.toMul x).1 n)))
    (fun (x : Additive
        (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF)) => by
      apply Additive.toMul.injective
      apply Subtype.ext
      funext n
      let : Module ℤ_[F.residueCharacteristic]
          (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :=
        principalUnitQuotientCarrierPadicModule F n
      apply Additive.ofMul.injective
      change
        (1 : ℤ_[F.residueCharacteristic]) •
            Additive.ofMul ((Additive.toMul x).1 n) =
          Additive.ofMul ((Additive.toMul x).1 n)
      exact (principalUnitQuotientCarrierPadicModule F n).one_smul
        (Additive.ofMul ((Additive.toMul x).1 n)))

noncomputable instance principalUnitProdiscreteLimitPadicModule
    (F : LocalField.{u, v} K) :
    Module ℤ_[F.residueCharacteristic]
      (PrincipalUnitProdiscreteLimit F.toCompleteDVF) :=
  AddEquiv.module
    (β := Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF))
    ℤ_[F.residueCharacteristic]
    (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF)

@[simp]
theorem PrincipalUnitProdiscreteLimit.addEquiv_map_smul
    (F : LocalField.{u, v} K) (a : ℤ_[F.residueCharacteristic])
    (x : PrincipalUnitProdiscreteLimit F.toCompleteDVF) :
    PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF (a • x) =
      a • PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF x :=
  rfl

@[simp] theorem PrincipalUnitProdiscreteLimit.coordinate_smul
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : ℤ_[F.residueCharacteristic])
    (x : PrincipalUnitProdiscreteLimit F.toCompleteDVF) :
    PrincipalUnitProdiscreteLimit.coordinate F.toCompleteDVF n (a • x) =
      a • PrincipalUnitProdiscreteLimit.coordinate F.toCompleteDVF n x := by
  apply (DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n).injective
  rw [DiscretePrincipalUnitQuotient.addEquiv_map_smul,
    PrincipalUnitProdiscreteLimit.coordinate_apply,
    PrincipalUnitProdiscreteLimit.coordinate_apply,
    DiscretePrincipalUnitQuotient.addEquiv_of,
    DiscretePrincipalUnitQuotient.addEquiv_of,
    PrincipalUnitProdiscreteLimit.addEquiv_map_smul]
  exact Internal.principalUnitInverseLimitCarrierPadic_smul_apply F a
    (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF x) n

noncomputable def PrincipalUnitProdiscreteLimit.coordinateLinear
    (F : LocalField.{u, v} K) (n : ℕ) :
    PrincipalUnitProdiscreteLimit F.toCompleteDVF →ₗ[
      ℤ_[F.residueCharacteristic]]
      DiscretePrincipalUnitQuotient F.toCompleteDVF n where
  toFun := PrincipalUnitProdiscreteLimit.coordinate F.toCompleteDVF n
  map_add' := fun x y =>
    (PrincipalUnitProdiscreteLimit.coordinate F.toCompleteDVF n).map_add x y
  map_smul' := PrincipalUnitProdiscreteLimit.coordinate_smul F n

theorem Internal.continuous_principalUnitInverseLimitCarrierPadic_smul
    (F : LocalField.{u, v} K) :
    letI : (n : ℕ) → TopologicalSpace
        (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := fun _ => ⊥
    Continuous fun z : ℤ_[F.residueCharacteristic] ×
        Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
      z.1 • z.2 := by
  let : (n : ℕ) → TopologicalSpace
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := fun _ => ⊥
  let : (n : ℕ) → DiscreteTopology
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := fun _ => ⟨rfl⟩
  have hmul : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
      Additive.toMul (z.1 • z.2) := by
    exact Continuous.subtype_mk
      (continuous_pi fun n => by
        have hlimval : Continuous fun x : Additive
            (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
            (Additive.toMul x).1 :=
          continuous_subtype_val
        have hcoord : Continuous fun z : ℤ_[F.residueCharacteristic] ×
            Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
            Additive.ofMul ((Additive.toMul z.2).1 n) :=
          ((continuous_apply n).comp hlimval).comp continuous_snd
        have hs := (Internal.continuous_principalUnitQuotientCarrierPadicScalar F n).comp
          (continuous_fst.prodMk hcoord)
        change Continuous fun z : ℤ_[F.residueCharacteristic] ×
            Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
          Additive.toMul
            (principalUnitQuotientCarrierPadicScalar F n z.1
              (Additive.ofMul ((Additive.toMul z.2).1 n)))
        exact hs)
      (fun z : ℤ_[F.residueCharacteristic] ×
          Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) => by
        intro i j hij
        exact (Additive.toMul (z.1 • z.2)).2 hij)
  exact hmul

theorem continuous_principalUnitProdiscreteLimitPadic_smul
    (F : LocalField.{u, v} K) :
    Continuous fun z : ℤ_[F.residueCharacteristic] ×
        PrincipalUnitProdiscreteLimit F.toCompleteDVF =>
      z.1 • z.2 := by
  let : (n : ℕ) → TopologicalSpace
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := fun _ => ⊥
  let e := (PrincipalUnitProdiscreteLimit.homeomorph F.toCompleteDVF).trans
    (WithTopology.homeomorph
      (α := Additive
        (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF))
      (topology := principalUnitProdiscreteTopology F.toCompleteDVF))
  have hpair : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      PrincipalUnitProdiscreteLimit F.toCompleteDVF =>
      (z.1, e z.2) :=
    continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have h := e.continuous_symm.comp
    ((Internal.continuous_principalUnitInverseLimitCarrierPadic_smul F).comp hpair)
  exact h

noncomputable instance principalUnitProdiscreteLimitContinuousSMul
    (F : LocalField.{u, v} K) :
    ContinuousSMul ℤ_[F.residueCharacteristic]
      (PrincipalUnitProdiscreteLimit F.toCompleteDVF) :=
  ⟨continuous_principalUnitProdiscreteLimitPadic_smul F⟩

noncomputable instance principalUnitProdiscreteLimitContinuousAdd
    (F : LocalField.{u, v} K) :
    ContinuousAdd (PrincipalUnitProdiscreteLimit F.toCompleteDVF) := by
  let : (n : ℕ) → TopologicalSpace
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := fun _ => ⊥
  let : (n : ℕ) → DiscreteTopology
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := fun _ => ⟨rfl⟩
  let e := (PrincipalUnitProdiscreteLimit.homeomorph F.toCompleteDVF).trans
    (WithTopology.homeomorph
      (α := Additive
        (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF))
      (topology := principalUnitProdiscreteTopology F.toCompleteDVF))
  refine ⟨?_⟩
  have hlim : Continuous fun z :
      Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) ×
        Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
      z.1 + z.2 := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    have hx : Continuous fun z :
        Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) ×
          Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
        (Additive.toMul z.1).1 n :=
      (continuous_apply n).comp
        (continuous_subtype_val.comp continuous_fst)
    have hy : Continuous fun z :
        Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) ×
          Additive (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
        (Additive.toMul z.2).1 n :=
      (continuous_apply n).comp
        (continuous_subtype_val.comp continuous_snd)
    exact (continuous_of_discreteTopology : Continuous fun z :
      Internal.principalUnitQuotientCarrier F.toCompleteDVF n ×
        Internal.principalUnitQuotientCarrier F.toCompleteDVF n => z.1 * z.2).comp
      (hx.prodMk hy)
  have hpair : Continuous fun z :
      PrincipalUnitProdiscreteLimit F.toCompleteDVF ×
        PrincipalUnitProdiscreteLimit F.toCompleteDVF =>
      (e z.1, e z.2) :=
    (e.continuous.comp continuous_fst).prodMk
      (e.continuous.comp continuous_snd)
  have htransport := e.continuous_symm.comp (hlim.comp hpair)
  exact htransport

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.AdicProdiscreteComparison
section
noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

namespace Internal

noncomputable def adicPrincipalUnitsHomeomorphUnderlying
    (F : CompleteDVF.{u, v} K) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal
        (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    AdicPrincipalUnits F ≃ₜ
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) := by
  letI : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal
      (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
  exact (AdicPrincipalUnits.homeomorph F).trans
    (WithTopology.homeomorph
      (α := Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1))
      (topology := principalUnitAdicTopology F))

@[simp]
theorem adicPrincipalUnitsHomeomorphUnderlying_apply
    (F : CompleteDVF.{u, v} K) (x : AdicPrincipalUnits F) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal
        (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    adicPrincipalUnitsHomeomorphUnderlying F x =
      AdicPrincipalUnits.addEquiv F x :=
  rfl

noncomputable def principalUnitProdiscreteLimitHomeomorphUnderlying
    (F : CompleteDVF.{u, v} K) :
    letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
      fun _ => ⊥
    PrincipalUnitProdiscreteLimit F ≃ₜ
      Additive (Internal.principalUnitInverseLimitCarrier F) := by
  letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  exact (PrincipalUnitProdiscreteLimit.homeomorph F).trans
    (WithTopology.homeomorph
      (α := Additive (Internal.principalUnitInverseLimitCarrier F))
      (topology := principalUnitProdiscreteTopology F))

@[simp]
theorem principalUnitProdiscreteLimitHomeomorphUnderlying_apply
    (F : CompleteDVF.{u, v} K) (x : PrincipalUnitProdiscreteLimit F) :
    letI : (n : ℕ) → TopologicalSpace
        (Internal.principalUnitQuotientCarrier F n) := fun _ => ⊥
    principalUnitProdiscreteLimitHomeomorphUnderlying F x =
      PrincipalUnitProdiscreteLimit.addEquiv F x :=
  rfl

end Internal

noncomputable def adicPrincipalUnitsHomeomorphProdiscreteLimit
    (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃ₜ PrincipalUnitProdiscreteLimit F := by
  letI : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal
      (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
  letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  let source := Internal.adicPrincipalUnitsHomeomorphUnderlying F
  let target := Internal.principalUnitProdiscreteLimitHomeomorphUnderlying F
  exact source.trans
    ((Internal.principalUnitAddHomeomorphInverseLimitCarrier F).trans target.symm)

@[simp]
theorem adicPrincipalUnitsHomeomorphProdiscreteLimit_to_addEquiv
    (F : CompleteDVF.{u, v} K) (x : AdicPrincipalUnits F) :
    PrincipalUnitProdiscreteLimit.addEquiv F
        (adicPrincipalUnitsHomeomorphProdiscreteLimit F x) =
      principalUnitAddEquivInverseLimitCarrier F
        (AdicPrincipalUnits.addEquiv F x) := by
  let : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal
      (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
  let : (n : ℕ) → TopologicalSpace
      (Internal.principalUnitQuotientCarrier F n) := fun _ => ⊥
  let source := Internal.adicPrincipalUnitsHomeomorphUnderlying F
  let target := Internal.principalUnitProdiscreteLimitHomeomorphUnderlying F
  calc
    PrincipalUnitProdiscreteLimit.addEquiv F
        (adicPrincipalUnitsHomeomorphProdiscreteLimit F x) =
      target (adicPrincipalUnitsHomeomorphProdiscreteLimit F x) := by
        rw [Internal.principalUnitProdiscreteLimitHomeomorphUnderlying_apply]
    _ = principalUnitAddHomeomorphInverseLimitCarrier F (source x) := by
      exact target.apply_symm_apply _
    _ = principalUnitAddEquivInverseLimitCarrier F
        (AdicPrincipalUnits.addEquiv F x) := by
      rw [principalUnitAddHomeomorphInverseLimitCarrier_apply,
        Internal.adicPrincipalUnitsHomeomorphUnderlying_apply]

noncomputable instance principalUnitProdiscreteLimitT2Space
    (F : CompleteDVF.{u, v} K) :
    T2Space (PrincipalUnitProdiscreteLimit F) := by
  let : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  let : (n : ℕ) → DiscreteTopology (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⟨rfl⟩
  let : (n : ℕ) → T2Space (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => DiscreteTopology.toT2Space
  let : T2Space (Internal.principalUnitInverseLimitCarrier F) := by
    infer_instance
  let : T2Space (Additive (Internal.principalUnitInverseLimitCarrier F)) := by
    change T2Space (Internal.principalUnitInverseLimitCarrier F)
    infer_instance
  exact T2Space.of_injective_continuous
    (Internal.principalUnitProdiscreteLimitHomeomorphUnderlying F).injective
    (Internal.principalUnitProdiscreteLimitHomeomorphUnderlying F).continuous

noncomputable def adicPrincipalUnitsAddEquivProdiscreteLimit
    (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃+ PrincipalUnitProdiscreteLimit F :=
  (AdicPrincipalUnits.addEquiv F).trans
    ((principalUnitAddEquivInverseLimitCarrier F).trans
      (PrincipalUnitProdiscreteLimit.addEquiv F).symm)

@[simp] theorem adicPrincipalUnitsHomeomorphProdiscreteLimit_apply
    (F : CompleteDVF.{u, v} K) (x : AdicPrincipalUnits F) :
    adicPrincipalUnitsHomeomorphProdiscreteLimit F x =
      adicPrincipalUnitsAddEquivProdiscreteLimit F x :=
  (PrincipalUnitProdiscreteLimit.addEquiv F).injective (by
    rw [adicPrincipalUnitsHomeomorphProdiscreteLimit_to_addEquiv]
    change
      principalUnitAddEquivInverseLimitCarrier F
          (AdicPrincipalUnits.addEquiv F x) =
        PrincipalUnitProdiscreteLimit.addEquiv F
          ((PrincipalUnitProdiscreteLimit.addEquiv F).symm
            (principalUnitAddEquivInverseLimitCarrier F
              (AdicPrincipalUnits.addEquiv F x)))
    exact ((PrincipalUnitProdiscreteLimit.addEquiv F).apply_symm_apply _).symm)

noncomputable def adicPrincipalUnitsContinuousAddEquivProdiscreteLimit
    (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃ₜ+ PrincipalUnitProdiscreteLimit F :=
  ContinuousAddEquiv.mk'
    (adicPrincipalUnitsHomeomorphProdiscreteLimit F)
    (fun x y => by
      simpa only [adicPrincipalUnitsHomeomorphProdiscreteLimit_apply] using
        (adicPrincipalUnitsAddEquivProdiscreteLimit F).map_add x y)

noncomputable instance adicPrincipalUnitsT2Space
    (F : CompleteDVF.{u, v} K) : T2Space (AdicPrincipalUnits F) :=
  (adicPrincipalUnitsHomeomorphProdiscreteLimit F).symm.t2Space

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.AdicPadicModule
section
noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

noncomputable instance principalUnitPadicSMul
    (F : LocalField.{u, v} K) :
    SMul ℤ_[F.residueCharacteristic]
      (Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) where
  smul a x :=
    (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).symm
      (a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x)

@[simp] theorem principalUnitPadic_smul_def
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) :
    a • x =
      (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).symm
        (a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x) :=
  rfl

noncomputable instance principalUnitPadicModule
    (F : LocalField.{u, v} K) :
    Module ℤ_[F.residueCharacteristic]
      (Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) :=
  Module.ofMinimalAxioms
    (fun (a : ℤ_[F.residueCharacteristic])
        (x y : Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) => by
      apply (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).injective
      simp only [principalUnitPadic_smul_def, AddEquiv.apply_symm_apply,
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).map_add]
      exact (principalUnitInverseLimitCarrierPadicModule F).smul_add a
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x)
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF y))
    (fun (a b : ℤ_[F.residueCharacteristic])
        (x : Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) => by
      apply (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).injective
      simp only [principalUnitPadic_smul_def, AddEquiv.apply_symm_apply,
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).map_add]
      exact (principalUnitInverseLimitCarrierPadicModule F).add_smul a b
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x))
    (fun (a b : ℤ_[F.residueCharacteristic])
        (x : Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) => by
      apply (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).injective
      simp only [principalUnitPadic_smul_def, AddEquiv.apply_symm_apply]
      exact (principalUnitInverseLimitCarrierPadicModule F).mul_smul a b
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x))
    (fun (x : Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) => by
      apply (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).injective
      simp only [principalUnitPadic_smul_def, AddEquiv.apply_symm_apply]
      exact (principalUnitInverseLimitCarrierPadicModule F).one_smul
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x))

noncomputable instance adicPrincipalUnitsPadicModule
    (F : LocalField.{u, v} K) :
    Module ℤ_[F.residueCharacteristic]
      (AdicPrincipalUnits F.toCompleteDVF) :=
  AddEquiv.module
    (β := Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
        F.toCompleteDVF) 1))
    ℤ_[F.residueCharacteristic]
    (AdicPrincipalUnits.addEquiv F.toCompleteDVF)

@[simp]
theorem AdicPrincipalUnits.addEquiv_map_smul
    (F : LocalField.{u, v} K) (a : ℤ_[F.residueCharacteristic])
    (x : AdicPrincipalUnits F.toCompleteDVF) :
    AdicPrincipalUnits.addEquiv F.toCompleteDVF (a • x) =
      a • AdicPrincipalUnits.addEquiv F.toCompleteDVF x :=
  rfl

noncomputable def AdicPrincipalUnits.linearEquivUnderlying
    (F : LocalField.{u, v} K) :
    AdicPrincipalUnits F.toCompleteDVF ≃ₗ[ℤ_[F.residueCharacteristic]]
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
          F.toCompleteDVF) 1) :=
  { AdicPrincipalUnits.addEquiv F.toCompleteDVF with
    map_smul' := AdicPrincipalUnits.addEquiv_map_smul F }

@[simp] theorem Internal.principalUnitAddEquivInverseLimitCarrier_map_smul
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) :
    principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF (a • x) =
      a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x := by
  change
    principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF
        ((principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).symm
          (a • principalUnitAddEquivInverseLimitCarrier
            F.toCompleteDVF x)) =
      a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x
  exact (principalUnitAddEquivInverseLimitCarrier
    F.toCompleteDVF).apply_symm_apply _

@[simp] theorem Internal.principalUnitPadic_smul_carrier_coordinate
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) (n : ℕ) :
    Additive.ofMul
        ((principalUnitMulEquivInverseLimitCarrier F.toCompleteDVF
          (Additive.toMul (a • Additive.ofMul x))).1 n) =
      principalUnitQuotientCarrierPadicScalar F n a
        (Additive.ofMul
          ((principalUnitMulEquivInverseLimitCarrier F.toCompleteDVF x).1 n)) := by
  rw [principalUnitQuotientCarrierPadicScalar_eq_smul]
  have h := congrArg
    (fun z : Additive
        (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
      Additive.ofMul ((Additive.toMul z).1 n))
      (principalUnitAddEquivInverseLimitCarrier_map_smul
      F a (Additive.ofMul x))
  exact h

theorem adicPrincipalUnitsHomeomorphProdiscreteLimit_map_smul
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : AdicPrincipalUnits F.toCompleteDVF) :
    adicPrincipalUnitsHomeomorphProdiscreteLimit F.toCompleteDVF (a • x) =
      a • adicPrincipalUnitsHomeomorphProdiscreteLimit F.toCompleteDVF x := by
  apply (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).injective
  rw [adicPrincipalUnitsHomeomorphProdiscreteLimit_to_addEquiv,
    PrincipalUnitProdiscreteLimit.addEquiv_map_smul,
    adicPrincipalUnitsHomeomorphProdiscreteLimit_to_addEquiv,
    AdicPrincipalUnits.addEquiv_map_smul,
    Internal.principalUnitAddEquivInverseLimitCarrier_map_smul]

@[simp]
theorem adicPrincipalUnitsAddEquivProdiscreteLimit_map_smul
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : AdicPrincipalUnits F.toCompleteDVF) :
    adicPrincipalUnitsAddEquivProdiscreteLimit F.toCompleteDVF (a • x) =
      a • adicPrincipalUnitsAddEquivProdiscreteLimit F.toCompleteDVF x := by
  apply (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).injective
  change
    PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF
        ((PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).symm
          (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF
            (AdicPrincipalUnits.addEquiv F.toCompleteDVF (a • x)))) =
      PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF
        (a •
          (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).symm
            (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF
              (AdicPrincipalUnits.addEquiv F.toCompleteDVF x)))
  rw [(PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).apply_symm_apply,
    PrincipalUnitProdiscreteLimit.addEquiv_map_smul,
    (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).apply_symm_apply,
    AdicPrincipalUnits.addEquiv_map_smul,
    Internal.principalUnitAddEquivInverseLimitCarrier_map_smul]

noncomputable def adicPrincipalUnitsLinearEquivProdiscreteLimit
    (F : LocalField.{u, v} K) :
    AdicPrincipalUnits F.toCompleteDVF ≃ₗ[ℤ_[F.residueCharacteristic]]
      PrincipalUnitProdiscreteLimit F.toCompleteDVF :=
  { adicPrincipalUnitsAddEquivProdiscreteLimit F.toCompleteDVF with
    map_smul' := adicPrincipalUnitsAddEquivProdiscreteLimit_map_smul F }

noncomputable def adicPrincipalUnitsCoordinateLinear
    (F : LocalField.{u, v} K) (n : ℕ) :
    AdicPrincipalUnits F.toCompleteDVF →ₗ[ℤ_[F.residueCharacteristic]]
      DiscretePrincipalUnitQuotient F.toCompleteDVF n :=
  (PrincipalUnitProdiscreteLimit.coordinateLinear F n).comp
    (adicPrincipalUnitsLinearEquivProdiscreteLimit F).toLinearMap

theorem continuous_adicPrincipalUnitsPadic_smul
    (F : LocalField.{u, v} K) :
    Continuous fun z : ℤ_[F.residueCharacteristic] ×
        AdicPrincipalUnits F.toCompleteDVF =>
      z.1 • z.2 := by
  let e := adicPrincipalUnitsHomeomorphProdiscreteLimit F.toCompleteDVF
  have hpair : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      AdicPrincipalUnits F.toCompleteDVF =>
      (z.1, e z.2) :=
    continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have htransport := e.continuous_symm.comp (continuous_smul.comp hpair)
  exact htransport

noncomputable instance adicPrincipalUnitsContinuousSMul
    (F : LocalField.{u, v} K) :
    ContinuousSMul ℤ_[F.residueCharacteristic]
      (AdicPrincipalUnits F.toCompleteDVF) :=
  ⟨continuous_adicPrincipalUnitsPadic_smul F⟩

noncomputable instance adicPrincipalUnitsContinuousAdd
    (F : LocalField.{u, v} K) :
    ContinuousAdd (AdicPrincipalUnits F.toCompleteDVF) := by
  let e := adicPrincipalUnitsContinuousAddEquivProdiscreteLimit F.toCompleteDVF
  refine ⟨?_⟩
  have hpair : Continuous fun z :
      AdicPrincipalUnits F.toCompleteDVF ×
        AdicPrincipalUnits F.toCompleteDVF =>
      (e z.1, e z.2) :=
    (e.continuous.comp continuous_fst).prodMk
      (e.continuous.comp continuous_snd)
  have h := e.continuous_symm.comp
    (continuous_add.comp hpair)
  convert h using 1
  funext z
  change z.1 + z.2 = e.symm (e z.1 + e z.2)
  apply e.injective
  rw [e.apply_symm_apply]
  exact e.map_add z.1 z.2

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField
section
noncomputable section

open scoped ValuativeRel WithZero

namespace LocalFieldTheory.Padic

variable (p : ℕ) [Fact p.Prime]

theorem mulValuation_le_one_iff_norm_le_one
    (x : ℚ_[p]) :
    Padic.mulValuation (p := p) x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  · rw [Padic.norm_le_one_iff_val_nonneg]
    change (if x = 0 then 0 else WithZero.exp (-x.valuation)) ≤ 1 ↔
      0 ≤ x.valuation
    rw [ite_eq_right hx, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

theorem integer_mem_iff_norm_le_one (x : ℚ_[p]) :
    x ∈ (ValuativeRel.valuation ℚ_[p]).integer ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff,
    ← Valuation.vle_one_iff (ValuativeRel.valuation ℚ_[p]),
    Valuation.vle_one_iff (Padic.mulValuation (p := p)),
    mulValuation_le_one_iff_norm_le_one]

theorem normedFieldValuation_compatible_padic :
    (NormedField.valuation : Valuation ℚ_[p] NNReal).Compatible := by
  classical
  constructor
  intro x y
  rw [(Padic.mulValuation (p := p)).vle_iff_le]
  change Padic.mulValuation x ≤ Padic.mulValuation y ↔ ‖x‖₊ ≤ ‖y‖₊
  rw [← NNReal.coe_le_coe]
  change Padic.mulValuation x ≤ Padic.mulValuation y ↔ ‖x‖ ≤ ‖y‖
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy, hx]
  rw [Padic.norm_eq_zpow_neg_valuation hx,
    Padic.norm_eq_zpow_neg_valuation hy]
  change (if x = 0 then 0 else WithZero.exp (-x.valuation)) ≤
      (if y = 0 then 0 else WithZero.exp (-y.valuation)) ↔
    (p : ℝ) ^ (-x.valuation) ≤ (p : ℝ) ^ (-y.valuation)
  rw [ite_eq_right hx, ite_eq_right hy, WithZero.exp_le_exp]
  have hpone : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  exact (zpow_right_strictMono₀ hpone).le_iff_le.symm

theorem padicIsValuativeTopology : IsValuativeTopology ℚ_[p] := by
  let v : Valuation ℚ_[p] NNReal := NormedField.valuation
  let : Valued ℚ_[p] NNReal := NormedField.toValued
  let : v.Compatible := normedFieldValuation_compatible_padic p
  apply IsValuativeTopology.of_mem_nhds_zero_iff_vle v
  intro s
  exact Valued.mem_nhds_zero

noncomputable instance padicIsNonarchimedeanLocalField :
    IsNonarchimedeanLocalField ℚ_[p] where
  toIsValuativeTopology := padicIsValuativeTopology p
  toLocallyCompactSpace := inferInstance
  toIsNontrivial := inferInstance

end LocalFieldTheory.Padic
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.FinitePlaceCompletionInstances
section
open scoped NumberField ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

noncomputable instance finitePlaceAdicCompletion_isCompleteDiscrete
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete
      (Valued.v :
        Valuation (v₀.adicCompletion K)
          (WithZero (Multiplicative ℤ))) where
  isRankOneDiscrete := inferInstance
  isAdicComplete :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete

noncomputable instance finitePlaceAdicCompletion_charZero
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    CharZero (v₀.adicCompletion K) :=
  charZero_of_injective_algebraMap
    (algebraMap K (v₀.adicCompletion K)).injective

noncomputable instance finitePlaceAdicCompletion_residueFinite
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    Finite
      (IsLocalRing.ResidueField
        (Valued.v :
          Valuation (v₀.adicCompletion K)
            (WithZero (Multiplicative ℤ))).valuationSubring) := by
  change Finite (Valued.ResidueField (v₀.adicCompletion K))
  exact finite_adicCompletion_residueField K v₀

end GlobalClassFieldTheory.ClassFieldAxiom

end
end

