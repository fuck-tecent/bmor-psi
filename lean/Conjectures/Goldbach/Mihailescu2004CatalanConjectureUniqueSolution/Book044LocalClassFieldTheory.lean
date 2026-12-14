import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book038LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book039LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book040LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book041Valuation

-- ValuedFieldTheory.Valuation.Completion.ExtensionInvariants
section
noncomputable section

open scoped BigOperators

namespace AlgebraicNumberTheory.Valuations

universe u v

theorem completionNonarchimedean
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (AbsoluteValue.completionAbsoluteValue vK) :=
  (AbsoluteValue.isNonarchimedean_iff_bounded_nat
    (AbsoluteValue.completionAbsoluteValue vK)).1
    (AbsoluteValue.completionAbsoluteValue_isNonarchimedean vK
      ((AbsoluteValue.isNonarchimedean_iff_bounded_nat vK).2 hv))

theorem mem_absoluteValueExponentialSubring_iff
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) (x : K) :
    x ∈ LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation a ha) ↔ a x ≤ 1 := by
  rw [LubinTate.Valuations.mem_exponentialValuationSubring_iff]
  by_cases hx : x = 0
  · subst x
    simp [absoluteValueExponentialValuation]
  · rw [absoluteValueExponentialValuation_apply_ne_zero a ha hx]
    rw [WithTop.coe_nonneg]
    constructor
    · intro h
      by_contra hnot
      have hone : 1 < a x := lt_of_not_ge hnot
      linarith [Real.log_pos hone]
    · intro h
      exact neg_nonneg.mpr (Real.log_nonpos (a.nonneg x) h)

theorem completionExponentialValueSubgroup_eq
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    exponentialValueSubgroup
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue a)
          (completionNonarchimedean a ha)) =
      exponentialValueSubgroup
        (absoluteValueExponentialValuation a ha) := by
  let aC := AbsoluteValue.completionAbsoluteValue a
  let haC := completionNonarchimedean a ha
  let v := absoluteValueExponentialValuation a ha
  let vC := absoluteValueExponentialValuation aC haC
  ext r
  constructor
  · rintro ⟨x, hx, hxr⟩
    have hrange : aC x ∈ Set.range aC := ⟨x, rfl⟩
    have hrange' : aC x ∈ Set.range a := by
      rw [← AbsoluteValue.completionAbsoluteValue_range_eq a
        ((AbsoluteValue.isNonarchimedean_iff_bounded_nat a).2 ha)]
      exact hrange
    obtain ⟨y, hy⟩ := hrange'
    have hy0 : y ≠ 0 := by
      intro hyzero
      subst y
      have : aC x = 0 := by simpa using hy.symm
      exact hx (aC.eq_zero.mp this)
    refine ⟨y, hy0, ?_⟩
    rw [absoluteValueExponentialValuation_apply_ne_zero a ha hy0]
    rw [absoluteValueExponentialValuation_apply_ne_zero aC haC hx] at hxr
    simpa [hy] using hxr
  · rintro ⟨x, hx, hxr⟩
    let xC : a.Completion := algebraMap K a.Completion x
    have hxC : xC ≠ 0 := (algebraMap K a.Completion).injective.ne hx
    refine ⟨xC, hxC, ?_⟩
    rw [absoluteValueExponentialValuation_apply_ne_zero aC haC hxC]
    rw [absoluteValueExponentialValuation_apply_ne_zero a ha hx] at hxr
    rw [show aC xC = a x by
      exact AbsoluteValue.completionAbsoluteValue_coe a x]
    exact hxr

theorem completionRamificationIndex_eq
    {K : Type u} {L : Type v} [Field K] [Field L]
    (a : AbsoluteValue K ℝ) (b : AbsoluteValue L ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hb : LubinTate.Valuations.NonarchimedeanAbsoluteValue b) :
    exponentialRamificationIndex
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue a)
          (completionNonarchimedean a ha))
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue b)
          (completionNonarchimedean b hb)) =
      exponentialRamificationIndex
        (absoluteValueExponentialValuation a ha)
        (absoluteValueExponentialValuation b hb) := by
  unfold exponentialRamificationIndex ExponentialValueGroupQuotient
  rw [completionExponentialValueSubgroup_eq a ha,
    completionExponentialValueSubgroup_eq b hb]

theorem mem_absoluteValueExponentialSubring_maximalIdeal_iff
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (x : LubinTate.Valuations.exponentialValuationSubring
      (absoluteValueExponentialValuation a ha)) :
    x ∈ IsLocalRing.maximalIdeal
        (LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation a ha)) ↔
      a (x : K) < 1 := by
  rw [← LubinTate.Valuations.exponentialMaxIdeal_eq_maximalIdeal]
  change (0 : WithTop ℝ) <
      absoluteValueExponentialValuation a ha (x : K) ↔ _
  by_cases hx : (x : K) = 0
  · simp [hx, absoluteValueExponentialValuation]
  · exact (LubinTate.Valuations.associatedAbsoluteValue_lt_one_iff
      (absoluteValueExponentialValuation_associated a ha) hx).symm

def completionExponentialSubringMap
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation a ha) →+*
      LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue a)
          (completionNonarchimedean a ha)) :=
  (algebraMap K a.Completion).restrict _ _ fun x hx => by
    rw [mem_absoluteValueExponentialSubring_iff] at hx ⊢
    change AbsoluteValue.completionAbsoluteValue a (algebraMap K a.Completion x) ≤ 1
    rw [AbsoluteValue.completionAbsoluteValue_coe]
    exact hx

@[simp] theorem completionExponentialSubringMap_apply
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (x : LubinTate.Valuations.exponentialValuationSubring
      (absoluteValueExponentialValuation a ha)) :
    ((completionExponentialSubringMap a ha x :
      LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue a)
          (completionNonarchimedean a ha))) : a.Completion) =
      algebraMap K a.Completion (x : K) := rfl

theorem completionExponentialSubringMap_isLocalHom
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    IsLocalHom (completionExponentialSubringMap a ha) := by
  constructor
  intro x hx
  rw [LubinTate.Valuations.associatedAbsoluteValue_isUnit_iff_eq_one
    (absoluteValueExponentialValuation_associated a ha)]
  rw [LubinTate.Valuations.associatedAbsoluteValue_isUnit_iff_eq_one
    (absoluteValueExponentialValuation_associated
      (AbsoluteValue.completionAbsoluteValue a)
      (completionNonarchimedean a ha))] at hx
  change AbsoluteValue.completionAbsoluteValue a
      (algebraMap K a.Completion (x : K)) = 1 at hx
  rw [AbsoluteValue.completionAbsoluteValue_coe] at hx
  exact hx

theorem completionResidueMap_surjective
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    letI : IsLocalHom (completionExponentialSubringMap a ha) :=
      completionExponentialSubringMap_isLocalHom a ha
    Function.Surjective
      (IsLocalRing.ResidueField.map (completionExponentialSubringMap a ha)) := by
  let v := absoluteValueExponentialValuation a ha
  let aC := AbsoluteValue.completionAbsoluteValue a
  let haC := completionNonarchimedean a ha
  let vC := absoluteValueExponentialValuation aC haC
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let VC := LubinTate.Valuations.exponentialValuationSubring vC
  let f : V →+* VC := completionExponentialSubringMap a ha
  let : IsLocalHom f := completionExponentialSubringMap_isLocalHom a ha
  intro z
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
  let vId : AbsoluteValueExtension a K := ⟨a, fun _ => rfl⟩
  obtain ⟨x, hx⟩ :=
    (AbsoluteValue.denseRange_toCompletion vId.1).exists_dist_lt
      (y : a.Completion) zero_lt_one
  have hclose : aC (algebraMap K a.Completion x - (y : a.Completion)) < 1 := by
    change ‖algebraMap K a.Completion x - (y : a.Completion)‖ < 1
    rw [dist_eq_norm] at hx
    change ‖(y : a.Completion) - algebraMap K a.Completion x‖ < 1 at hx
    simpa only [norm_sub_rev] using hx
  have hy_le : aC (y : a.Completion) ≤ 1 := by
    exact (mem_absoluteValueExponentialSubring_iff aC haC (y : a.Completion)).1 y.property
  have hx_leC : aC (algebraMap K a.Completion x) ≤ 1 := by
    calc
      aC (algebraMap K a.Completion x) =
          aC ((algebraMap K a.Completion x - (y : a.Completion)) + y) := by
            congr 1
            ring
      _ ≤ max (aC (algebraMap K a.Completion x - (y : a.Completion)))
          (aC (y : a.Completion)) :=
        LubinTate.Valuations.strong_triangle_of_nonarchimedean aC haC _ _
      _ ≤ 1 := max_le hclose.le hy_le
  have hx_le : a x ≤ 1 := by
    change aC (algebraMap K a.Completion x) ≤ 1 at hx_leC
    rwa [AbsoluteValue.completionAbsoluteValue_coe] at hx_leC
  let xV : V := ⟨x, (mem_absoluteValueExponentialSubring_iff a ha x).2 hx_le⟩
  refine ⟨IsLocalRing.residue V xV, ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  rw [ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
  rw [mem_absoluteValueExponentialSubring_maximalIdeal_iff aC haC]
  exact hclose

noncomputable def completionResidueEquiv
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    IsLocalRing.ResidueField
        (LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation a ha)) ≃+*
      IsLocalRing.ResidueField
        (LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation
            (AbsoluteValue.completionAbsoluteValue a)
            (completionNonarchimedean a ha))) := by
  letI : IsLocalHom (completionExponentialSubringMap a ha) :=
    completionExponentialSubringMap_isLocalHom a ha
  exact ValuationTheory.DiscreteValuationField.ResidueField.ringEquivOfSurjective
    (completionExponentialSubringMap a ha)
    (completionResidueMap_surjective a ha)

@[simp] theorem completionResidueEquiv_residue
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (x : LubinTate.Valuations.exponentialValuationSubring
      (absoluteValueExponentialValuation a ha)) :
    completionResidueEquiv a ha
        (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (completionExponentialSubringMap a ha x) := by
  let : IsLocalHom (completionExponentialSubringMap a ha) :=
    completionExponentialSubringMap_isLocalHom a ha
  exact IsLocalRing.ResidueField.map_residue _ _

theorem absoluteValueExtension_nonarchimedean
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : AbsoluteValue K ℝ) (b : AbsoluteValue L ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hExt : AbsoluteValue.Extends a b) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue b := by
  rcases ha with ⟨C, hC⟩
  refine ⟨C, fun n => ?_⟩
  simpa only [map_natCast] using (hExt (n : K)).trans_le (hC n)

theorem completionAbsoluteValue_extends_base
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : AbsoluteValue K ℝ) (w : AbsoluteValueExtension a L) :
    letI := AbsoluteValue.completionAlgebra a w.1 w.2
    AbsoluteValue.Extends
      (AbsoluteValue.completionAbsoluteValue a)
      (AbsoluteValue.completionAbsoluteValue w.1) := by
  let := AbsoluteValue.completionAlgebra a w.1 w.2
  intro x
  change ‖algebraMap a.Completion w.1.Completion x‖ = ‖x‖
  exact (AbsoluteValue.completionMap_isometry a w.1 w.2).norm_map_of_map_zero
    (map_zero _) x

theorem completionExponentialValuation_discrete
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hdisc : LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation a ha)) :
    LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation
        (AbsoluteValue.completionAbsoluteValue a)
        (completionNonarchimedean a ha)) := by
  let aC := AbsoluteValue.completionAbsoluteValue a
  let haC := completionNonarchimedean a ha
  let v := absoluteValueExponentialValuation a ha
  let vC := absoluteValueExponentialValuation aC haC
  rcases hdisc with ⟨s, hs, hvalues, pi, hpival⟩
  have hpi0 : pi ≠ 0 := LubinTate.Valuations.discretePrimeElement_ne_zero_of_value v hpival
  refine ⟨s, hs, ?_, algebraMap K a.Completion pi, ?_⟩
  · intro x hx
    obtain ⟨r, hxr⟩ := LubinTate.Valuations.exponentialValuation_exists_real_of_ne_zero vC hx
    have hrC : r ∈ exponentialValueSubgroup vC := ⟨x, hx, hxr⟩
    have hr : r ∈ exponentialValueSubgroup v := by
      rw [← completionExponentialValueSubgroup_eq a ha]
      exact hrC
    obtain ⟨y, hy, hyr⟩ := hr
    obtain ⟨m, hym⟩ := hvalues y hy
    refine ⟨m, ?_⟩
    exact hxr.trans (hyr.symm.trans hym)
  · have hpiC : (algebraMap K a.Completion pi) ≠ 0 :=
      (algebraMap K a.Completion).injective.ne hpi0
    rw [absoluteValueExponentialValuation_apply_ne_zero aC haC hpiC]
    rw [absoluteValueExponentialValuation_apply_ne_zero a ha hpi0] at hpival
    rw [show aC (algebraMap K a.Completion pi) = a pi by
      change aC (algebraMap K a.Completion pi) = a pi
      exact AbsoluteValue.completionAbsoluteValue_coe a pi]
    exact hpival

theorem completionExponentialSubringMap_square
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : AbsoluteValue K ℝ) (b : AbsoluteValue L ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hb : LubinTate.Valuations.NonarchimedeanAbsoluteValue b)
    (hExt : AbsoluteValue.Extends a b) :
    letI := AbsoluteValue.completionAlgebra a b hExt
    let v := absoluteValueExponentialValuation a ha
    let w := absoluteValueExponentialValuation b hb
    let aC := AbsoluteValue.completionAbsoluteValue a
    let bC := AbsoluteValue.completionAbsoluteValue b
    let haC := completionNonarchimedean a ha
    let hbC := completionNonarchimedean b hb
    let vC := absoluteValueExponentialValuation aC haC
    let wC := absoluteValueExponentialValuation bC hbC
    let hvw := absoluteValueExponentialValuation_extends a b ha hb hExt
    let hvwC := absoluteValueExponentialValuation_extends aC bC haC hbC
      (completionAbsoluteValue_extends_base a ⟨b, hExt⟩)
    (completionExponentialSubringMap b hb).comp (exponentialValuationRingMap v w hvw) =
      (exponentialValuationRingMap vC wC hvwC).comp
        (completionExponentialSubringMap a ha) := by
  let := AbsoluteValue.completionAlgebra a b hExt
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change (algebraMap L b.Completion) (algebraMap K L (x : K)) =
    algebraMap a.Completion b.Completion (algebraMap K a.Completion (x : K))
  exact (AbsoluteValue.completionMap_coe a b hExt (x : K)).symm

theorem completionResidueDegree_eq
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : AbsoluteValue K ℝ) (b : AbsoluteValue L ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hb : LubinTate.Valuations.NonarchimedeanAbsoluteValue b)
    (hExt : AbsoluteValue.Extends a b) :
    letI := AbsoluteValue.completionAlgebra a b hExt
    let v := absoluteValueExponentialValuation a ha
    let w := absoluteValueExponentialValuation b hb
    let aC := AbsoluteValue.completionAbsoluteValue a
    let bC := AbsoluteValue.completionAbsoluteValue b
    let haC := completionNonarchimedean a ha
    let hbC := completionNonarchimedean b hb
    let vC := absoluteValueExponentialValuation aC haC
    let wC := absoluteValueExponentialValuation bC hbC
    let hvw := absoluteValueExponentialValuation_extends a b ha hb hExt
    let hvwC := absoluteValueExponentialValuation_extends aC bC haC hbC
      (completionAbsoluteValue_extends_base a ⟨b, hExt⟩)
    exponentialResidueDegree v w hvw = exponentialResidueDegree vC wC hvwC := by
  let := AbsoluteValue.completionAlgebra a b hExt
  let v := absoluteValueExponentialValuation a ha
  let w := absoluteValueExponentialValuation b hb
  let aC := AbsoluteValue.completionAbsoluteValue a
  let bC := AbsoluteValue.completionAbsoluteValue b
  let haC := completionNonarchimedean a ha
  let hbC := completionNonarchimedean b hb
  let vC := absoluteValueExponentialValuation aC haC
  let wC := absoluteValueExponentialValuation bC hbC
  let hvw := absoluteValueExponentialValuation_extends a b ha hb hExt
  let hvwC := absoluteValueExponentialValuation_extends aC bC haC hbC
    (completionAbsoluteValue_extends_base a ⟨b, hExt⟩)
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let VC := LubinTate.Valuations.exponentialValuationSubring vC
  let WC := LubinTate.Valuations.exponentialValuationSubring wC
  let i := exponentialValuationRingMap v w hvw
  let iC := exponentialValuationRingMap vC wC hvwC
  let cv := completionExponentialSubringMap a ha
  let cw := completionExponentialSubringMap b hb
  let : IsLocalHom i := exponentialValuationRingMap_isLocalHom v w hvw
  let : IsLocalHom iC := exponentialValuationRingMap_isLocalHom vC wC hvwC
  let : IsLocalHom cv := completionExponentialSubringMap_isLocalHom a ha
  let : IsLocalHom cw := completionExponentialSubringMap_isLocalHom b hb
  let : Algebra V W := i.toAlgebra
  let : Algebra VC WC := iC.toAlgebra
  let ev := completionResidueEquiv a ha
  let ew := completionResidueEquiv b hb
  change Module.finrank (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) =
    Module.finrank (IsLocalRing.ResidueField VC)
      (IsLocalRing.ResidueField WC)
  apply Algebra.finrank_eq_of_equiv_equiv ev ew
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  change IsLocalRing.residue WC (iC (cv x)) =
    IsLocalRing.residue WC (cw (i x))
  have hsquare := DFunLike.congr_fun
    (completionExponentialSubringMap_square a b ha hb hExt) x
  exact congrArg (IsLocalRing.residue WC) hsquare.symm

theorem completionExtension_isSeparable
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (a : AbsoluteValue K ℝ) (ha : a.IsNontrivial)
    (w : AbsoluteValueExtension a L) :
    letI := AbsoluteValue.completionAlgebra a w.1 w.2
    Algebra.IsSeparable a.Completion w.1.Completion := by
  let pb := completionTensorDecomposition_powerBasis K L
  let α : L := pb.gen
  let hα : IsIntegral K α := pb.isIntegral_gen
  let hgen : Algebra.adjoin K ({α} : Set L) = ⊤ := pb.adjoin_gen_eq_top
  let τ := absoluteValueExtension_embeddingOfExtension a w
  let hτ := absoluteValueExtension_extension_eq_pullback_embeddingOfExtension a ha w
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra a w.1 w.2
  let : IsScalarTower K a.Completion w.1.Completion :=
    AbsoluteValue.completion_isScalarTower a w.1 w.2
  have hsepMapped :
      ((minpoly K α).map (algebraMap K a.Completion)).Separable :=
    Polynomial.Separable.map
      (Algebra.IsSeparable.isSeparable K α)
  have hdvd : minpoly a.Completion (τ α) ∣
      (minpoly K α).map (algebraMap K a.Completion) := by
    let g := completionExtensionFactor_extensionToFactor a
      (minpoly.irreducible hα) (minpoly.aeval K α) w
    have hgdvd := (completionExtensionFactor_factor_irreducible_monic_dvd_minpoly a
      (minpoly.irreducible hα) (minpoly.aeval K α) g).2.2
    rw [completionExtensionFactor_embeddingOfExtension_minpoly a α w]
    simpa [g, completionExtensionFactor_extensionToFactor] using hgdvd
  have hτα : IsSeparable a.Completion (τ α) :=
    hsepMapped.of_dvd hdvd
  let E := IntermediateField.adjoin a.Completion
    ({τ α} : Set (absoluteValueExtension_algebraicCompletionClosure a))
  have hEsep : Algebra.IsSeparable a.Completion E :=
    Iff.mpr (IntermediateField.isSeparable_adjoin_iff_isSeparable
      a.Completion (absoluteValueExtension_algebraicCompletionClosure a)) (by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact hτα)
  let : Algebra.IsSeparable a.Completion E := hEsep
  exact AlgEquiv.Algebra.isSeparable
    (completionExtensionFactor_completionEquivSimpleRoot
      a ha α hα hgen w τ hτ).symm

theorem completionExtensionInvariants_local_identity
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (a : AbsoluteValue K ℝ) (ha0 : a.IsNontrivial)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hdisc : LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation a ha))
    (w : AbsoluteValueExtension a L) :
    let hb := absoluteValueExtension_nonarchimedean a w.1 ha w.2
    let v := absoluteValueExponentialValuation a ha
    let wv := absoluteValueExponentialValuation w.1 hb
    let hvw := absoluteValueExponentialValuation_extends
      a w.1 ha hb w.2
    letI := AbsoluteValue.completionAlgebra a w.1 w.2
    Module.finrank a.Completion w.1.Completion =
      exponentialRamificationIndex v wv * exponentialResidueDegree v wv hvw := by
  let hb := absoluteValueExtension_nonarchimedean a w.1 ha w.2
  let v := absoluteValueExponentialValuation a ha
  let wv := absoluteValueExponentialValuation w.1 hb
  let hvw := absoluteValueExponentialValuation_extends
    a w.1 ha hb w.2
  let aC := AbsoluteValue.completionAbsoluteValue a
  let bC := AbsoluteValue.completionAbsoluteValue w.1
  let haC := completionNonarchimedean a ha
  let hbC := completionNonarchimedean w.1 hb
  let vC := absoluteValueExponentialValuation aC haC
  let wC := absoluteValueExponentialValuation bC hbC
  let := AbsoluteValue.completionAlgebra a w.1 w.2
  let hvwC := absoluteValueExponentialValuation_extends
    aC bC haC hbC (completionAbsoluteValue_extends_base a w)
  let : Module.Finite a.Completion w.1.Completion :=
    completionModuleFinite a ha0 w
  let : Algebra.IsSeparable a.Completion w.1.Completion :=
    completionExtension_isSeparable a ha0 w
  have hhensC : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring vC).valuation := by
    rw [associatedAbsoluteValue_valuationSubring_eq
      vC (Real.exp 1) aC haC
        (absoluteValueExponentialValuation_associated aC haC)]
    exact henselianValuation_of_complete aC
      ((absoluteValueCompleteness_completeSpace_withAbs_iff_complete _).1
        (AbsoluteValue.completionAbsoluteValue_complete a))
      haC
  have hlocal :=
    ramificationInvariants_fundamental_identity_of_discrete_of_separable
      vC wC hvwC (completionExponentialValuation_discrete a ha hdisc) hhensC
  calc
    Module.finrank a.Completion w.1.Completion =
        exponentialRamificationIndex vC wC * exponentialResidueDegree vC wC hvwC := hlocal
    _ = exponentialRamificationIndex v wv * exponentialResidueDegree v wv hvw := by
      rw [completionRamificationIndex_eq a w.1 ha hb,
        ← completionResidueDegree_eq a w.1 ha hb w.2]

theorem absoluteValue_isNontrivial_of_discrete
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hdisc : LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation a ha)) :
    a.IsNontrivial := by
  let v := absoluteValueExponentialValuation a ha
  rcases hdisc with ⟨s, hs, _hvalues, pi, hpival⟩
  have hpi0 : pi ≠ 0 := LubinTate.Valuations.discretePrimeElement_ne_zero_of_value v hpival
  refine ⟨pi, hpi0, ?_⟩
  intro hpi
  have hvpi0 : v pi = 0 := by
    rw [absoluteValueExponentialValuation_apply_ne_zero a ha hpi0,
      hpi, Real.log_one]
    norm_num
  rw [hvpi0] at hpival
  have hs0 : s = 0 := by
    apply WithTop.coe_eq_coe.mp
    simpa using hpival.symm
  exact (ne_of_gt hs) hs0

theorem completionExtensionInvariants
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hdisc : LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation a ha)) :
    let ha0 := absoluteValue_isNontrivial_of_discrete a ha hdisc
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) a ha0
    (∑ w : AbsoluteValueExtension a L,
      let hw := absoluteValueExtension_nonarchimedean a w.1 ha w.2
      let va := absoluteValueExponentialValuation a ha
      let vw := absoluteValueExponentialValuation w.1 hw
      let hvw := absoluteValueExponentialValuation_extends
        a w.1 ha hw w.2
      exponentialRamificationIndex va vw * exponentialResidueDegree va vw hvw) =
        Module.finrank K L := by
  let ha0 := absoluteValue_isNontrivial_of_discrete a ha hdisc
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) a ha0
  rw [completionDegreeNormTrace_degree (K := K) (L := L) a ha0]
  apply Finset.sum_congr rfl
  intro w _hw
  exact (completionExtensionInvariants_local_identity a ha0 ha hdisc w).symm

end AlgebraicNumberTheory.Valuations
end
end


-- ValuedFieldTheory.Ramification.GaloisValuation.AbsoluteGalois.FiniteExtensionCorrespondence
section
namespace RamificationTheory

open ValuationTheory

noncomputable section

universe u v w z

namespace Field
namespace absoluteGaloisGroup

open scoped Topology Pointwise
open CategoryTheory

variable (K : Type u) [Field K]

section FiniteExtension

variable {L : Type v} [Field L] [Algebra K L]

local instance fieldRangeIsScalarTower
    (i : L →ₐ[K] AlgebraicClosure K) :
    IsScalarTower K (AlgHom.fieldRange i) (AlgebraicClosure K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem finiteDimensional_fieldRange [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    FiniteDimensional K (AlgHom.fieldRange i) :=
  (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional

def fixingSubgroupOfExtension (i : L →ₐ[K] AlgebraicClosure K) :
    Subgroup (Field.absoluteGaloisGroup K) where
  carrier :=
    {σ | ∀ x : L,
      (show Gal(AlgebraicClosure K / K) from σ) (i x) = i x}
  one_mem' := by
    intro x
    rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    change (show Gal(AlgebraicClosure K / K) from σ)
      ((show Gal(AlgebraicClosure K / K) from τ) (i x)) = i x
    rw [hτ x, hσ x]
  inv_mem' := by
    intro σ hσ x
    change (show Gal(AlgebraicClosure K / K) from σ).symm (i x) = i x
    have h :=
      congrArg (fun y =>
        (show Gal(AlgebraicClosure K / K) from σ).symm y) (hσ x)
    exact h.symm.trans
      ((show Gal(AlgebraicClosure K / K) from σ).symm_apply_apply (i x))

@[simp]
theorem mem_fixingSubgroupOfExtension
    (i : L →ₐ[K] AlgebraicClosure K) (σ : Field.absoluteGaloisGroup K) :
    σ ∈ fixingSubgroupOfExtension K i ↔
      ∀ x : L, (show Gal(AlgebraicClosure K / K) from σ) (i x) = i x :=
  Iff.rfl

theorem fixingSubgroupOfExtension_eq_fieldRange_fixingSubgroup
    (i : L →ₐ[K] AlgebraicClosure K) :
    fixingSubgroupOfExtension K i =
      (AlgHom.fieldRange i).fixingSubgroup := by
  change
    (show Subgroup (Gal(AlgebraicClosure K / K)) from
      fixingSubgroupOfExtension K i) =
      (AlgHom.fieldRange i).fixingSubgroup
  ext σ
  constructor
  · intro hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rcases (AlgHom.mem_fieldRange (f := i)).mp hy with ⟨x, rfl⟩
    exact hσ x
  · intro hσ x
    exact (IntermediateField.mem_fixingSubgroup_iff
      (AlgHom.fieldRange i) σ).1 hσ (i x) ⟨x, rfl⟩

section TwoFiniteExtensions

variable {M : Type w} [Field M] [Algebra K M]

theorem fixingSubgroupOfExtension_le_of_fieldRange_le
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K)
    (h : AlgHom.fieldRange iL ≤ AlgHom.fieldRange iM) :
    fixingSubgroupOfExtension K iM ≤ fixingSubgroupOfExtension K iL := by
  intro σ hσ x
  rcases (AlgHom.mem_fieldRange (f := iM)).mp (h ⟨x, rfl⟩) with ⟨y, hy⟩
  change (show Gal(AlgebraicClosure K / K) from σ) (iL.toRingHom x) =
    iL.toRingHom x
  rw [← hy]
  exact hσ y

theorem fixingSubgroupOfExtension_comp_le
    (i : M →ₐ[K] AlgebraicClosure K) (j : L →ₐ[K] M) :
    fixingSubgroupOfExtension K i ≤
      fixingSubgroupOfExtension K (i.comp j) := by
  intro σ hσ x
  exact hσ (j x)

end TwoFiniteExtensions

def openSubgroupOfFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    OpenSubgroup (Field.absoluteGaloisGroup K) := by
  letI := finiteDimensional_fieldRange (K := K) i
  exact openSubgroupOfFiniteIntermediateField K (AlgHom.fieldRange i)

@[simp]
theorem openSubgroupOfFiniteExtension_toSubgroup [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)) =
      (AlgHom.fieldRange i).fixingSubgroup := by
  let := finiteDimensional_fieldRange (K := K) i
  rfl

@[simp]
theorem mem_openSubgroupOfFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) (σ : Field.absoluteGaloisGroup K) :
    σ ∈ openSubgroupOfFiniteExtension K i ↔
      ∀ x ∈ AlgHom.fieldRange i,
        (show Gal(AlgebraicClosure K / K) from σ) x = x := by
  let := finiteDimensional_fieldRange (K := K) i
  exact mem_openSubgroupOfFiniteIntermediateField K (AlgHom.fieldRange i) σ

theorem mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) (σ : Field.absoluteGaloisGroup K) :
    σ ∈ openSubgroupOfFiniteExtension K i ↔
      ∀ x : L, (show Gal(AlgebraicClosure K / K) from σ) (i x) = i x := by
  rw [mem_openSubgroupOfFiniteExtension]
  constructor
  · intro hσ x
    exact hσ (i x) ⟨x, rfl⟩
  · intro hσ y hy
    rcases (AlgHom.mem_fieldRange (f := i)).mp hy with ⟨x, rfl⟩
    exact hσ x

theorem openSubgroupOfFiniteExtension_toSubgroup_eq_fixingSubgroupOfExtension
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)) =
      fixingSubgroupOfExtension K i := by
  rw [openSubgroupOfFiniteExtension_toSubgroup,
    fixingSubgroupOfExtension_eq_fieldRange_fixingSubgroup]

theorem isOpen_fixingSubgroupOfExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    IsOpen (fixingSubgroupOfExtension K i :
      Set (Field.absoluteGaloisGroup K)) := by
  rw [← openSubgroupOfFiniteExtension_toSubgroup_eq_fixingSubgroupOfExtension]
  exact (openSubgroupOfFiniteExtension K i).isOpen'

def openSubgroupOfNormalClosureFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    OpenSubgroup (Field.absoluteGaloisGroup K) := by
  letI := finiteDimensional_fieldRange (K := K) i
  exact openSubgroupOfNormalClosureFiniteIntermediateField K
    (AlgHom.fieldRange i)

@[simp]
theorem openSubgroupOfNormalClosureFiniteExtension_toSubgroup
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfNormalClosureFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)) =
      (IntermediateField.normalClosure K (AlgHom.fieldRange i)
        (AlgebraicClosure K)).fixingSubgroup := by
  let := finiteDimensional_fieldRange (K := K) i
  rfl

theorem openSubgroupOfNormalClosureFiniteExtension_le
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfNormalClosureFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)) ≤
      openSubgroupOfFiniteExtension K i := by
  let := finiteDimensional_fieldRange (K := K) i
  exact openSubgroupOfNormalClosureFiniteIntermediateField_le K
    (AlgHom.fieldRange i)

theorem openSubgroupOfNormalClosureFiniteExtension_normal
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    ((openSubgroupOfNormalClosureFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K))).Normal := by
  let := finiteDimensional_fieldRange (K := K) i
  exact openSubgroupOfNormalClosureFiniteIntermediateField_normal K
    (AlgHom.fieldRange i)

instance openSubgroupOfNormalClosureFiniteExtension.instNormal
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfNormalClosureFiniteExtension K i).toSubgroup.Normal :=
  openSubgroupOfNormalClosureFiniteExtension_normal K i

def quotientNormalClosureOpenSubgroupEquivGalOfFiniteExtension
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup K ⧸
        (openSubgroupOfNormalClosureFiniteExtension K i :
          Subgroup (Field.absoluteGaloisGroup K)) ≃*
      Gal(IntermediateField.normalClosure K (AlgHom.fieldRange i)
        (AlgebraicClosure K) / K) := by
  letI := finiteDimensional_fieldRange (K := K) i
  exact quotientNormalClosureOpenSubgroupEquivGal K (AlgHom.fieldRange i)

@[simp]
theorem quotientNormalClosureOpenSubgroupEquivGalOfFiniteExtension_mk'
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    quotientNormalClosureOpenSubgroupEquivGalOfFiniteExtension K i
        (QuotientGroup.mk'
          (openSubgroupOfNormalClosureFiniteExtension K i :
            Subgroup (Field.absoluteGaloisGroup K)) σ) =
      AlgEquiv.restrictNormalHom
        (IntermediateField.normalClosure K (AlgHom.fieldRange i)
          (AlgebraicClosure K)) σ := by
  let := finiteDimensional_fieldRange (K := K) i
  exact quotientNormalClosureOpenSubgroupEquivGal_mk' K
    (AlgHom.fieldRange i) σ

noncomputable def normalClosureFiniteExtensionGaloisCard
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) : ℕ := by
  letI := finiteDimensional_fieldRange (K := K) i
  exact Nat.card (Gal(IntermediateField.normalClosure K (AlgHom.fieldRange i)
    (AlgebraicClosure K) / K))

theorem openSubgroupOfNormalClosureFiniteExtension_index_eq_galoisCard
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfNormalClosureFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)).index =
      normalClosureFiniteExtensionGaloisCard K i := by
  let := finiteDimensional_fieldRange (K := K) i
  exact openSubgroupOfNormalClosureFiniteIntermediateField_index_eq_natCard_gal K
    (AlgHom.fieldRange i)

instance openSubgroupOfFiniteExtension.instFiniteIndex [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    ((openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K))).FiniteIndex := by
  let := finiteDimensional_fieldRange (K := K) i
  change ((openSubgroupOfFiniteIntermediateField K (AlgHom.fieldRange i) :
    Subgroup (Gal(AlgebraicClosure K / K)))).FiniteIndex
  infer_instance

instance openSubgroupOfNormalClosureFiniteExtension.instFiniteIndex
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    ((openSubgroupOfNormalClosureFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K))).FiniteIndex := by
  let := finiteDimensional_fieldRange (K := K) i
  change ((openSubgroupOfNormalClosureFiniteIntermediateField K
    (AlgHom.fieldRange i) :
      Subgroup (Gal(AlgebraicClosure K / K)))).FiniteIndex
  infer_instance

theorem openSubgroupOfFiniteExtension_index_eq_finrank
    [FiniteDimensional K L] [IsGalois K (AlgebraicClosure K)]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)).index = Module.finrank K L := by
  rw [openSubgroupOfFiniteExtension_toSubgroup]
  change (AlgHom.fieldRange i).fixingSubgroup.index = Module.finrank K L
  exact (IntermediateField.finrank_eq_fixingSubgroup_index
    (F := K) (AlgebraicClosure K) (AlgHom.fieldRange i)).symm.trans
      (AlgEquiv.ofInjectiveField i).toLinearEquiv.finrank_eq.symm

def conjugateEmbedding
    (i : L →ₐ[K] AlgebraicClosure K) (σ : Field.absoluteGaloisGroup K) :
    L →ₐ[K] AlgebraicClosure K :=
  (show Gal(AlgebraicClosure K / K) from σ).toAlgHom.comp i

@[simp]
theorem conjugateEmbedding_apply
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) (x : L) :
    conjugateEmbedding K i σ x =
      (show Gal(AlgebraicClosure K / K) from σ) (i x) :=
  rfl

theorem fieldRange_conjugateEmbedding
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    AlgHom.fieldRange (conjugateEmbedding K i σ) =
      (AlgHom.fieldRange i).map
        (show Gal(AlgebraicClosure K / K) from σ).toAlgHom :=
  (AlgHom.map_fieldRange i
    (show Gal(AlgebraicClosure K / K) from σ).toAlgHom).symm

theorem mem_openSubgroupOfFiniteExtension_conjugateEmbedding_iff
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ τ : Field.absoluteGaloisGroup K) :
    τ ∈ openSubgroupOfFiniteExtension K (conjugateEmbedding K i σ) ↔
      σ⁻¹ * τ * σ ∈ openSubgroupOfFiniteExtension K i := by
  rw [mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq,
    mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq]
  constructor
  · intro h x
    have hx := h x
    change (show Gal(AlgebraicClosure K / K) from σ⁻¹ * τ * σ) (i x) = i x
    change (show Gal(AlgebraicClosure K / K) from σ).symm
      ((show Gal(AlgebraicClosure K / K) from τ)
        ((show Gal(AlgebraicClosure K / K) from σ) (i x))) = i x
    exact (congrArg
      (fun y => (show Gal(AlgebraicClosure K / K) from σ).symm y) hx).trans
        ((show Gal(AlgebraicClosure K / K) from σ).symm_apply_apply (i x))
  · intro h x
    have hx := h x
    change (show Gal(AlgebraicClosure K / K) from σ).symm
      ((show Gal(AlgebraicClosure K / K) from τ)
        ((show Gal(AlgebraicClosure K / K) from σ) (i x))) = i x at hx
    change (show Gal(AlgebraicClosure K / K) from τ)
        ((show Gal(AlgebraicClosure K / K) from σ) (i x)) =
      (show Gal(AlgebraicClosure K / K) from σ) (i x)
    have hx' := congrArg
      (fun y => (show Gal(AlgebraicClosure K / K) from σ) y) hx
    exact ((show Gal(AlgebraicClosure K / K) from σ).apply_symm_apply
      ((show Gal(AlgebraicClosure K / K) from τ)
        ((show Gal(AlgebraicClosure K / K) from σ) (i x)))).symm.trans hx'

theorem openSubgroupOfFiniteExtension_conjugateEmbedding_eq_map
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    (openSubgroupOfFiniteExtension K (conjugateEmbedding K i σ) :
      Subgroup (Field.absoluteGaloisGroup K)) =
      Subgroup.map (MulAut.conj σ).toMonoidHom
        (openSubgroupOfFiniteExtension K i :
          Subgroup (Field.absoluteGaloisGroup K)) := by
  ext τ
  change τ ∈ openSubgroupOfFiniteExtension K (conjugateEmbedding K i σ) ↔
    τ ∈ Subgroup.map (MulAut.conj σ).toMonoidHom
      (openSubgroupOfFiniteExtension K i :
        Subgroup (Field.absoluteGaloisGroup K))
  rw [mem_openSubgroupOfFiniteExtension_conjugateEmbedding_iff]
  constructor
  · intro hτ
    refine ⟨σ⁻¹ * τ * σ, hτ, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨η, hη, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using
      (mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq K i η).1 hη

section TwoFiniteExtensions

variable {M : Type w} [Field M] [Algebra K M]

theorem openSubgroupOfFiniteExtension_le_of_fieldRange_le
    [FiniteDimensional K L] [FiniteDimensional K M]
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K)
    (h : AlgHom.fieldRange iL ≤ AlgHom.fieldRange iM) :
    (openSubgroupOfFiniteExtension K iM :
      Subgroup (Field.absoluteGaloisGroup K)) ≤
      openSubgroupOfFiniteExtension K iL := by
  rw [openSubgroupOfFiniteExtension_toSubgroup_eq_fixingSubgroupOfExtension,
    openSubgroupOfFiniteExtension_toSubgroup_eq_fixingSubgroupOfExtension]
  exact fixingSubgroupOfExtension_le_of_fieldRange_le K iL iM h

theorem openSubgroupOfFiniteExtension_comp_le
    [FiniteDimensional K L] [FiniteDimensional K M]
    (i : M →ₐ[K] AlgebraicClosure K) (j : L →ₐ[K] M) :
    (openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)) ≤
      openSubgroupOfFiniteExtension K (i.comp j) := by
  rw [openSubgroupOfFiniteExtension_toSubgroup_eq_fixingSubgroupOfExtension,
    openSubgroupOfFiniteExtension_toSubgroup_eq_fixingSubgroupOfExtension]
  exact fixingSubgroupOfExtension_comp_le K i j

def openSubgroupOfFiniteExtensionSup
    [FiniteDimensional K L] [FiniteDimensional K M]
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K) :
    OpenSubgroup (Field.absoluteGaloisGroup K) := by
  letI : FiniteDimensional K (AlgHom.fieldRange iL) :=
    finiteDimensional_fieldRange (K := K) iL
  letI : FiniteDimensional K (AlgHom.fieldRange iM) :=
    finiteDimensional_fieldRange (K := K) iM
  exact
    openSubgroupOfFiniteIntermediateFieldSup K
      (AlgHom.fieldRange iL) (AlgHom.fieldRange iM)

@[simp]
theorem openSubgroupOfFiniteExtensionSup_toSubgroup
    [FiniteDimensional K L] [FiniteDimensional K M]
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfFiniteExtensionSup K iL iM :
      Subgroup (Field.absoluteGaloisGroup K)) =
      (openSubgroupOfFiniteExtension K iL :
        Subgroup (Field.absoluteGaloisGroup K)) ⊓
        openSubgroupOfFiniteExtension K iM := by
  let : FiniteDimensional K (AlgHom.fieldRange iL) :=
    finiteDimensional_fieldRange (K := K) iL
  let : FiniteDimensional K (AlgHom.fieldRange iM) :=
    finiteDimensional_fieldRange (K := K) iM
  change
    (openSubgroupOfFiniteIntermediateFieldSup K
      (AlgHom.fieldRange iL) (AlgHom.fieldRange iM) :
        Subgroup (Gal(AlgebraicClosure K / K))) =
      (openSubgroupOfFiniteIntermediateField K (AlgHom.fieldRange iL) :
        Subgroup (Gal(AlgebraicClosure K / K))) ⊓
        openSubgroupOfFiniteIntermediateField K (AlgHom.fieldRange iM)
  exact openSubgroupOfFiniteIntermediateFieldSup_toSubgroup K
    (AlgHom.fieldRange iL) (AlgHom.fieldRange iM)

theorem mem_openSubgroupOfFiniteExtensionSup
    [FiniteDimensional K L] [FiniteDimensional K M]
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ openSubgroupOfFiniteExtensionSup K iL iM ↔
      σ ∈ openSubgroupOfFiniteExtension K iL ∧
        σ ∈ openSubgroupOfFiniteExtension K iM := by
  let : FiniteDimensional K (AlgHom.fieldRange iL) :=
    finiteDimensional_fieldRange (K := K) iL
  let : FiniteDimensional K (AlgHom.fieldRange iM) :=
    finiteDimensional_fieldRange (K := K) iM
  change
    (show Gal(AlgebraicClosure K / K) from σ) ∈
      (openSubgroupOfFiniteIntermediateFieldSup K
        (AlgHom.fieldRange iL) (AlgHom.fieldRange iM) :
      Subgroup (Gal(AlgebraicClosure K / K))) ↔
      (show Gal(AlgebraicClosure K / K) from σ) ∈
        (openSubgroupOfFiniteIntermediateField K (AlgHom.fieldRange iL) :
        Subgroup (Gal(AlgebraicClosure K / K))) ∧
        (show Gal(AlgebraicClosure K / K) from σ) ∈
          (openSubgroupOfFiniteIntermediateField K (AlgHom.fieldRange iM) :
          Subgroup (Gal(AlgebraicClosure K / K)))
  rw [openSubgroupOfFiniteIntermediateFieldSup_toSubgroup]
  exact Iff.rfl

theorem mem_openSubgroupOfFiniteExtensionSup_iff_forall_apply_eq
    [FiniteDimensional K L] [FiniteDimensional K M]
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ openSubgroupOfFiniteExtensionSup K iL iM ↔
      (∀ x : L, (show Gal(AlgebraicClosure K / K) from σ) (iL x) = iL x) ∧
        ∀ y : M, (show Gal(AlgebraicClosure K / K) from σ) (iM y) = iM y := by
  rw [mem_openSubgroupOfFiniteExtensionSup,
    mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq,
    mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq]

end TwoFiniteExtensions

def openSubgroupOfFiniteExtensionContinuousMulEquiv [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    openSubgroupOfFiniteExtension K i ≃ₜ*
      Gal(AlgebraicClosure K / AlgHom.fieldRange i) := by
  letI := finiteDimensional_fieldRange (K := K) i
  exact
    openSubgroupOfFiniteIntermediateFieldContinuousMulEquiv K
      (AlgHom.fieldRange i)

def ofFiniteExtension (i : L →ₐ[K] AlgebraicClosure K) :
    Gal(AlgebraicClosure K / AlgHom.fieldRange i) →*
      Field.absoluteGaloisGroup K :=
  ofIntermediateField K (AlgHom.fieldRange i)

@[simp]
theorem ofFiniteExtension_apply
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Gal(AlgebraicClosure K / AlgHom.fieldRange i)) :
    ofFiniteExtension K i σ = σ.restrictScalars K :=
  rfl

theorem ofFiniteExtension_injective
    (i : L →ₐ[K] AlgebraicClosure K) :
    Function.Injective (ofFiniteExtension K i) :=
  ofIntermediateField_injective K (AlgHom.fieldRange i)

theorem ofFiniteExtension_continuous [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Continuous (ofFiniteExtension K i) := by
  let := finiteDimensional_fieldRange (K := K) i
  exact ofIntermediateField_continuous K (AlgHom.fieldRange i)

theorem range_ofFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    MonoidHom.range (ofFiniteExtension K i) =
      (openSubgroupOfFiniteExtension K i :
        Subgroup (Field.absoluteGaloisGroup K)) := by
  let := finiteDimensional_fieldRange (K := K) i
  exact range_ofIntermediateField_eq_openSubgroup K (AlgHom.fieldRange i)

theorem range_ofFiniteExtension_finiteIndex [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (MonoidHom.range (ofFiniteExtension K i)).FiniteIndex := by
  rw [range_ofFiniteExtension]
  infer_instance

theorem range_ofFiniteExtension_index_eq_finrank
    [FiniteDimensional K L] [IsGalois K (AlgebraicClosure K)]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (MonoidHom.range (ofFiniteExtension K i)).index = Module.finrank K L := by
  rw [range_ofFiniteExtension]
  exact openSubgroupOfFiniteExtension_index_eq_finrank K i

theorem isOpen_range_ofFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    IsOpen (MonoidHom.range (ofFiniteExtension K i) :
      Set (Field.absoluteGaloisGroup K)) := by
  let := finiteDimensional_fieldRange (K := K) i
  exact isOpen_range_ofIntermediateField K (AlgHom.fieldRange i)

theorem mem_range_ofFiniteExtension_iff
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ MonoidHom.range (ofFiniteExtension K i) ↔
      ∀ x ∈ AlgHom.fieldRange i,
        (show Gal(AlgebraicClosure K / K) from σ) x = x := by
  change
    (show Gal(AlgebraicClosure K / K) from σ) ∈
        MonoidHom.range (ofIntermediateField K (AlgHom.fieldRange i)) ↔
      ∀ x ∈ AlgHom.fieldRange i,
        (show Gal(AlgebraicClosure K / K) from σ) x = x
  rw [mem_range_ofIntermediateField_iff]
  exact IntermediateField.mem_fixingSubgroup_iff (AlgHom.fieldRange i) σ

theorem mem_range_ofFiniteExtension_iff_forall_apply_eq
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ MonoidHom.range (ofFiniteExtension K i) ↔
      ∀ x : L, (show Gal(AlgebraicClosure K / K) from σ) (i x) = i x := by
  rw [range_ofFiniteExtension]
  exact mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq K i σ

instance normal_fieldRangeOfExtension
    (i : L →ₐ[K] AlgebraicClosure K) [Normal K L] :
    Normal K (AlgHom.fieldRange i) :=
  Normal.of_algEquiv (AlgEquiv.ofInjectiveField i)

theorem openSubgroupOfFiniteExtension_normal [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) [Normal K (AlgHom.fieldRange i)] :
    ((openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K))).Normal := by
  let := finiteDimensional_fieldRange (K := K) i
  exact openSubgroupOfFiniteIntermediateField_normal K (AlgHom.fieldRange i)

theorem openSubgroupOfFiniteExtension_normal_of_normal
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    ((openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K))).Normal :=
  openSubgroupOfFiniteExtension_normal K i

instance openSubgroupOfFiniteExtension.instNormal
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfFiniteExtension K i).toSubgroup.Normal :=
  openSubgroupOfFiniteExtension_normal_of_normal K i

instance openSubgroupOfFiniteExtension.instNormal_coe
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    ((openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K))).Normal :=
  openSubgroupOfFiniteExtension_normal_of_normal K i

def quotientEquivGalFieldRangeOfNormalFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) [Normal K (AlgHom.fieldRange i)] :
    Gal(AlgebraicClosure K / K) ⧸ (AlgHom.fieldRange i).fixingSubgroup ≃*
      Gal(AlgHom.fieldRange i / K) :=
  quotientEquivGalOfNormalIntermediateField K (AlgHom.fieldRange i)

@[simp]
theorem quotientEquivGalFieldRangeOfNormalFiniteExtension_mk'
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    [Normal K (AlgHom.fieldRange i)] (σ : Gal(AlgebraicClosure K / K)) :
    quotientEquivGalFieldRangeOfNormalFiniteExtension K i
        (QuotientGroup.mk' (AlgHom.fieldRange i).fixingSubgroup σ) =
      AlgEquiv.restrictNormalHom (AlgHom.fieldRange i) σ :=
  quotientEquivGalOfNormalIntermediateField_mk' K (AlgHom.fieldRange i) σ

def quotientEquivGalOfNormalFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) [Normal K (AlgHom.fieldRange i)] :
    Gal(AlgebraicClosure K / K) ⧸ (AlgHom.fieldRange i).fixingSubgroup ≃*
      Gal(L / K) :=
  (quotientEquivGalFieldRangeOfNormalFiniteExtension K i).trans
    (AlgEquiv.autCongr (AlgEquiv.ofInjectiveField i)).symm

@[simp]
theorem quotientEquivGalOfNormalFiniteExtension_mk'
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    [Normal K (AlgHom.fieldRange i)] (σ : Gal(AlgebraicClosure K / K)) :
    quotientEquivGalOfNormalFiniteExtension K i
        (QuotientGroup.mk' (AlgHom.fieldRange i).fixingSubgroup σ) =
      (AlgEquiv.autCongr (AlgEquiv.ofInjectiveField i)).symm
        ((@AlgEquiv.restrictNormalHom K _ (AlgebraicClosure K) _ _
          (AlgHom.fieldRange i) _ _ _ (fieldRangeIsScalarTower K i) _) σ) := by
  rfl

def quotientOpenSubgroupEquivGalFieldRangeOfNormalFiniteExtension
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup K ⧸
        (openSubgroupOfFiniteExtension K i :
          Subgroup (Field.absoluteGaloisGroup K)) ≃*
      Gal(AlgHom.fieldRange i / K) :=
  quotientEquivGalFieldRangeOfNormalFiniteExtension K i

@[simp]
theorem quotientOpenSubgroupEquivGalFieldRangeOfNormalFiniteExtension_mk'
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    quotientOpenSubgroupEquivGalFieldRangeOfNormalFiniteExtension K i
        (QuotientGroup.mk'
          (openSubgroupOfFiniteExtension K i :
            Subgroup (Field.absoluteGaloisGroup K)) σ) =
      AlgEquiv.restrictNormalHom (AlgHom.fieldRange i) σ :=
  quotientEquivGalFieldRangeOfNormalFiniteExtension_mk' K i σ

def quotientOpenSubgroupEquivGalOfNormalFiniteExtension
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup K ⧸
        (openSubgroupOfFiniteExtension K i :
          Subgroup (Field.absoluteGaloisGroup K)) ≃*
      Gal(L / K) :=
  (quotientOpenSubgroupEquivGalFieldRangeOfNormalFiniteExtension K i).trans
    (AlgEquiv.autCongr (AlgEquiv.ofInjectiveField i)).symm

@[simp]
theorem quotientOpenSubgroupEquivGalOfNormalFiniteExtension_mk'
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    quotientOpenSubgroupEquivGalOfNormalFiniteExtension K i
        (QuotientGroup.mk'
          (openSubgroupOfFiniteExtension K i :
            Subgroup (Field.absoluteGaloisGroup K)) σ) =
      (AlgEquiv.autCongr (AlgEquiv.ofInjectiveField i)).symm
        ((@AlgEquiv.restrictNormalHom K _ (AlgebraicClosure K) _ _
          (AlgHom.fieldRange i) _ _ _ (fieldRangeIsScalarTower K i) _) σ) := by
  rfl

def automorphismsOverFieldRangeEquiv
    (i : L →ₐ[K] AlgebraicClosure K) [Algebra L (AlgebraicClosure K)]
    (hmap : ∀ x, algebraMap L (AlgebraicClosure K) x = i x) :
    (AlgebraicClosure K ≃ₐ[L] AlgebraicClosure K) ≃*
      Gal(AlgebraicClosure K / AlgHom.fieldRange i) where
  toFun σ :=
    { σ.toRingEquiv with
      commutes' := by
        intro y
        obtain ⟨x, hx⟩ := (AlgHom.mem_fieldRange (f := i)).mp y.2
        change σ y.1 = y.1
        rw [← hx]
        change σ (i x) = i x
        rw [← hmap x]
        exact σ.commutes x }
  invFun σ :=
    { σ.toRingEquiv with
      commutes' := by
        intro x
        rw [hmap x]
        exact σ.commutes ⟨i x, ⟨x, rfl⟩⟩ }
  left_inv σ := by
    ext x
    rfl
  right_inv σ := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

private theorem automorphismsOverFieldRangeEquiv_continuous
    (i : L →ₐ[K] AlgebraicClosure K) [Algebra L (AlgebraicClosure K)]
    (hmap : ∀ x, algebraMap L (AlgebraicClosure K) x = i x) :
    Continuous (automorphismsOverFieldRangeEquiv K i hmap :
      (AlgebraicClosure K ≃ₐ[L] AlgebraicClosure K) →
        Gal(AlgebraicClosure K / AlgHom.fieldRange i)) := by
  let : Algebra L (AlgHom.fieldRange i) :=
    (AlgEquiv.ofInjectiveField i).toRingHom.toAlgebra
  have : IsScalarTower L (AlgHom.fieldRange i) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L (AlgebraicClosure K) x = i x
      exact hmap x
  have : Module.Finite L (AlgHom.fieldRange i) := by
    let eLin : L ≃ₗ[L] AlgHom.fieldRange i :=
      { toFun := fun x => algebraMap L (AlgHom.fieldRange i) x
        invFun := fun y => (AlgEquiv.ofInjectiveField i).symm y
        left_inv := by
          intro x
          change (AlgEquiv.ofInjectiveField i).symm
            ((AlgEquiv.ofInjectiveField i) x) = x
          exact (AlgEquiv.ofInjectiveField i).left_inv x
        right_inv := by
          intro y
          change (AlgEquiv.ofInjectiveField i)
            ((AlgEquiv.ofInjectiveField i).symm y) = y
          exact (AlgEquiv.ofInjectiveField i).right_inv y
        map_add' := by
          intro x y
          exact map_add (algebraMap L (AlgHom.fieldRange i)) x y
        map_smul' := by
          intro a x
          change (algebraMap L (AlgHom.fieldRange i)) (a * x) =
            (algebraMap L (AlgHom.fieldRange i)) a *
              (algebraMap L (AlgHom.fieldRange i)) x
          exact map_mul (algebraMap L (AlgHom.fieldRange i)) a x }
    exact Module.Finite.equiv eLin
  let e := automorphismsOverFieldRangeEquiv K i hmap
  refine continuous_of_continuousAt_one e.toMonoidHom ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff (AlgHom.fieldRange i)
      (AlgebraicClosure K) s).1 hs with
    ⟨F, hF, hFs⟩
  let FL : IntermediateField L (AlgebraicClosure K) := F.restrictScalars L
  have : FiniteDimensional (AlgHom.fieldRange i) F := hF
  have : FiniteDimensional L F :=
    FiniteDimensional.trans L (AlgHom.fieldRange i) F
  have : Module.Finite L FL := by
    let eLin : FL ≃ₗ[L] F :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := by
          intro x
          ext
          rfl
        right_inv := by
          intro x
          ext
          rfl
        map_add' := by
          intro x y
          ext
          rfl
        map_smul' := by
          intro a x
          ext
          rfl }
    exact Module.Finite.equiv eLin.symm
  refine (krullTopology_mem_nhds_one_iff L (AlgebraicClosure K)
    (e ⁻¹' s)).2 ?_
  refine ⟨FL, inferInstance, ?_⟩
  intro σ hσ
  apply hFs
  change e σ ∈ F.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  change σ x = x
  have hxFL : x ∈ FL := by
    change x ∈ F
    exact hx
  exact (IntermediateField.mem_fixingSubgroup_iff FL σ).1 hσ x hxFL

private theorem automorphismsOverFieldRangeEquiv_symm_continuous
    (i : L →ₐ[K] AlgebraicClosure K) [Algebra L (AlgebraicClosure K)]
    (hmap : ∀ x, algebraMap L (AlgebraicClosure K) x = i x) :
    Continuous ((automorphismsOverFieldRangeEquiv K i hmap).symm :
      Gal(AlgebraicClosure K / AlgHom.fieldRange i) →
        (AlgebraicClosure K ≃ₐ[L] AlgebraicClosure K)) := by
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [hmap]
      exact (i.commutes x).symm
  let : Algebra L (AlgHom.fieldRange i) :=
    (AlgEquiv.ofInjectiveField i).toRingHom.toAlgebra
  have : IsScalarTower L (AlgHom.fieldRange i) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L (AlgebraicClosure K) x = i x
      exact hmap x
  have : Module.Finite L (AlgHom.fieldRange i) := by
    let eLin : L ≃ₗ[L] AlgHom.fieldRange i :=
      { toFun := fun x => algebraMap L (AlgHom.fieldRange i) x
        invFun := fun y => (AlgEquiv.ofInjectiveField i).symm y
        left_inv := by
          intro x
          change (AlgEquiv.ofInjectiveField i).symm
            ((AlgEquiv.ofInjectiveField i) x) = x
          exact (AlgEquiv.ofInjectiveField i).left_inv x
        right_inv := by
          intro y
          change (AlgEquiv.ofInjectiveField i)
            ((AlgEquiv.ofInjectiveField i).symm y) = y
          exact (AlgEquiv.ofInjectiveField i).right_inv y
        map_add' := by
          intro x y
          exact map_add (algebraMap L (AlgHom.fieldRange i)) x y
        map_smul' := by
          intro a x
          change (algebraMap L (AlgHom.fieldRange i)) (a * x) =
            (algebraMap L (AlgHom.fieldRange i)) a *
              (algebraMap L (AlgHom.fieldRange i)) x
          exact map_mul (algebraMap L (AlgHom.fieldRange i)) a x }
    exact Module.Finite.equiv eLin
  let e := automorphismsOverFieldRangeEquiv K i hmap
  refine continuous_of_continuousAt_one e.symm.toMonoidHom ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff L (AlgebraicClosure K) s).1 hs with
    ⟨F, hF, hFs⟩
  have hFRbase : AlgHom.fieldRange i ≤ F.restrictScalars K := by
    intro y hy
    change y ∈ F
    obtain ⟨x, hx⟩ := (AlgHom.mem_fieldRange (f := i)).mp hy
    rw [← hx, ← hmap x]
    exact F.algebraMap_mem x
  let FR : IntermediateField (AlgHom.fieldRange i) (AlgebraicClosure K) :=
    IntermediateField.extendScalars
      (F := AlgHom.fieldRange i)
      (E := F.restrictScalars K) hFRbase
  have : FiniteDimensional L F := hF
  have : Module.Finite L FR := by
    let eLin : FR ≃ₗ[L] F :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := by
          intro x
          ext
          rfl
        right_inv := by
          intro x
          ext
          rfl
        map_add' := by
          intro x y
          ext
          rfl
        map_smul' := by
          intro a x
          ext
          rfl }
    exact Module.Finite.equiv eLin.symm
  have : FiniteDimensional (AlgHom.fieldRange i) FR :=
    FiniteDimensional.right L (AlgHom.fieldRange i) FR
  refine (krullTopology_mem_nhds_one_iff (AlgHom.fieldRange i)
    (AlgebraicClosure K) (e.symm ⁻¹' s)).2 ?_
  refine ⟨FR, inferInstance, ?_⟩
  intro σ hσ
  apply hFs
  change e.symm σ ∈ F.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  change σ x = x
  have hxFR : x ∈ FR := by
    change x ∈ F.restrictScalars K
    change x ∈ F
    exact hx
  exact (IntermediateField.mem_fixingSubgroup_iff FR σ).1 hσ x hxFR

def equivGalFieldRangeOfFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup L ≃*
      Gal(AlgebraicClosure K / AlgHom.fieldRange i) := by
  letI : Algebra L (AlgebraicClosure K) := i.toRingHom.toAlgebra
  have hmap : ∀ x, algebraMap L (AlgebraicClosure K) x = i x := fun _ => rfl
  haveI : IsScalarTower K L (AlgebraicClosure K) := .of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  haveI : Algebra.IsAlgebraic L (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := L) (A := AlgebraicClosure K)
  haveI : IsAlgClosure L (AlgebraicClosure K) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  let e : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure K)
  exact (AlgEquiv.autCongr e).trans
    (automorphismsOverFieldRangeEquiv K i hmap)

theorem equivGalFieldRangeOfFiniteExtension_continuous
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K) :
    Continuous (equivGalFieldRangeOfFiniteExtension K i :
      Field.absoluteGaloisGroup L →
        Gal(AlgebraicClosure K / AlgHom.fieldRange i)) := by
  let : Algebra L (AlgebraicClosure K) := i.toRingHom.toAlgebra
  have hmap : ∀ x, algebraMap L (AlgebraicClosure K) x = i x := fun _ => rfl
  have : IsScalarTower K L (AlgebraicClosure K) := .of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Algebra.IsAlgebraic L (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := L) (A := AlgebraicClosure K)
  have : IsAlgClosure L (AlgebraicClosure K) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  let e : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure K)
  change Continuous (((AlgEquiv.autCongr e).trans
    (automorphismsOverFieldRangeEquiv K i hmap)) :
      Field.absoluteGaloisGroup L →
        Gal(AlgebraicClosure K / AlgHom.fieldRange i))
  exact (automorphismsOverFieldRangeEquiv_continuous K i hmap).comp
    (algEquiv_autCongr_continuous e)

theorem equivGalFieldRangeOfFiniteExtension_symm_continuous
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K) :
    Continuous ((equivGalFieldRangeOfFiniteExtension K i).symm :
      Gal(AlgebraicClosure K / AlgHom.fieldRange i) →
        Field.absoluteGaloisGroup L) := by
  let : Algebra L (AlgebraicClosure K) := i.toRingHom.toAlgebra
  have hmap : ∀ x, algebraMap L (AlgebraicClosure K) x = i x := fun _ => rfl
  have : IsScalarTower K L (AlgebraicClosure K) := .of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Algebra.IsAlgebraic L (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := L) (A := AlgebraicClosure K)
  have : IsAlgClosure L (AlgebraicClosure K) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  let e : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure K)
  change Continuous ((((AlgEquiv.autCongr e).trans
    (automorphismsOverFieldRangeEquiv K i hmap)).symm) :
      Gal(AlgebraicClosure K / AlgHom.fieldRange i) →
        Field.absoluteGaloisGroup L)
  exact (algEquiv_autCongr_symm_continuous e).comp
    (automorphismsOverFieldRangeEquiv_symm_continuous K i hmap)

def equivGalFieldRangeOfFiniteExtensionContinuousMulEquiv
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup L ≃ₜ*
      Gal(AlgebraicClosure K / AlgHom.fieldRange i) :=
  { toMulEquiv := equivGalFieldRangeOfFiniteExtension K i
    continuous_toFun := equivGalFieldRangeOfFiniteExtension_continuous K i
    continuous_invFun := equivGalFieldRangeOfFiniteExtension_symm_continuous K i }

def equivOpenSubgroupOfFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup L ≃* openSubgroupOfFiniteExtension K i := by
  letI := finiteDimensional_fieldRange (K := K) i
  exact (equivGalFieldRangeOfFiniteExtension K i).trans
    (openSubgroupOfFiniteIntermediateFieldEquiv K (AlgHom.fieldRange i)).symm

def equivOpenSubgroupOfFiniteExtensionContinuousMulEquiv
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup L ≃ₜ* openSubgroupOfFiniteExtension K i :=
  (equivGalFieldRangeOfFiniteExtensionContinuousMulEquiv K i).trans
    (openSubgroupOfFiniteExtensionContinuousMulEquiv K i).symm

def toOpenSubgroupOfFiniteExtension [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup L →* openSubgroupOfFiniteExtension K i :=
  (equivOpenSubgroupOfFiniteExtension K i).toMonoidHom

def toOpenSubgroupOfFiniteExtensionContinuous [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup L →ₜ* openSubgroupOfFiniteExtension K i :=
  (equivOpenSubgroupOfFiniteExtensionContinuousMulEquiv K i :
    Field.absoluteGaloisGroup L →ₜ* openSubgroupOfFiniteExtension K i)

@[simp]
theorem toOpenSubgroupOfFiniteExtension_apply
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup L) :
    toOpenSubgroupOfFiniteExtension K i σ =
      equivOpenSubgroupOfFiniteExtension K i σ :=
  rfl

@[simp]
theorem toOpenSubgroupOfFiniteExtensionContinuous_apply
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup L) :
    toOpenSubgroupOfFiniteExtensionContinuous K i σ =
      equivOpenSubgroupOfFiniteExtension K i σ :=
  rfl

@[simp]
theorem coe_equivOpenSubgroupOfFiniteExtension_apply
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup L) :
    ((equivOpenSubgroupOfFiniteExtension K i σ :
      openSubgroupOfFiniteExtension K i) :
      Field.absoluteGaloisGroup K) =
      ofFiniteExtension K i (equivGalFieldRangeOfFiniteExtension K i σ) := by
  dsimp [equivOpenSubgroupOfFiniteExtension,
    openSubgroupOfFiniteIntermediateFieldEquiv, ofFiniteExtension,
    ofIntermediateField]
  rfl

def ofFiniteExtensionAbsolute [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K :=
  ((openSubgroupOfFiniteExtension K i :
    Subgroup (Field.absoluteGaloisGroup K)).subtype).comp
      (equivOpenSubgroupOfFiniteExtension K i).toMonoidHom

def ofFiniteExtensionAbsoluteContinuous [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K :=
  { toMonoidHom := ofFiniteExtensionAbsolute K i
    continuous_toFun := by
      change Continuous fun σ =>
        ((equivOpenSubgroupOfFiniteExtension K i σ :
          openSubgroupOfFiniteExtension K i) :
          Field.absoluteGaloisGroup K)
      exact
        (continuous_subtype_val.comp
          (equivOpenSubgroupOfFiniteExtensionContinuousMulEquiv K i).continuous_toFun) }

@[simp]
theorem ofFiniteExtensionAbsolute_apply [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) (σ : Field.absoluteGaloisGroup L) :
    ofFiniteExtensionAbsolute K i σ =
      (equivOpenSubgroupOfFiniteExtension K i σ :
        Field.absoluteGaloisGroup K) :=
  rfl

@[simp]
theorem ofFiniteExtensionAbsoluteContinuous_apply [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) (σ : Field.absoluteGaloisGroup L) :
    ofFiniteExtensionAbsoluteContinuous K i σ =
      ofFiniteExtensionAbsolute K i σ :=
  rfl

theorem ofFiniteExtensionAbsolute_continuous [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Continuous (ofFiniteExtensionAbsolute K i) :=
  (ofFiniteExtensionAbsoluteContinuous K i).continuous_toFun

theorem openSubgroupOfFiniteExtension_subtype_isOpenEmbedding
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K) :
    Topology.IsOpenEmbedding (fun σ : openSubgroupOfFiniteExtension K i =>
      (σ : Field.absoluteGaloisGroup K)) :=
  (openSubgroupOfFiniteExtension K i :
    TopologicalSpace.Opens (Field.absoluteGaloisGroup K)).isOpenEmbedding'

theorem ofFiniteExtensionAbsolute_isOpenEmbedding [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Topology.IsOpenEmbedding (ofFiniteExtensionAbsolute K i) := by
  have h :=
    (openSubgroupOfFiniteExtension_subtype_isOpenEmbedding K i).comp
      (equivOpenSubgroupOfFiniteExtensionContinuousMulEquiv K i).toHomeomorph.isOpenEmbedding
  change Topology.IsOpenEmbedding fun σ =>
    ((equivOpenSubgroupOfFiniteExtension K i σ :
      openSubgroupOfFiniteExtension K i) :
      Field.absoluteGaloisGroup K)
  exact h

theorem ofFiniteExtensionAbsolute_eq_ofFiniteExtension
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup L) :
    ofFiniteExtensionAbsolute K i σ =
      ofFiniteExtension K i (equivGalFieldRangeOfFiniteExtension K i σ) := by
  rw [ofFiniteExtensionAbsolute_apply,
    coe_equivOpenSubgroupOfFiniteExtension_apply]

theorem ofFiniteExtensionAbsolute_mem_openSubgroup
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup L) :
    ofFiniteExtensionAbsolute K i σ ∈ openSubgroupOfFiniteExtension K i := by
  rw [ofFiniteExtensionAbsolute_apply]
  exact (equivOpenSubgroupOfFiniteExtension K i σ).property

theorem ofFiniteExtensionAbsolute_injective [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Function.Injective (ofFiniteExtensionAbsolute K i) := by
  intro σ τ hστ
  apply (equivOpenSubgroupOfFiniteExtension K i).injective
  apply Subtype.ext
  exact hστ

theorem range_ofFiniteExtensionAbsolute [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    MonoidHom.range (ofFiniteExtensionAbsolute K i) =
      (openSubgroupOfFiniteExtension K i :
        Subgroup (Field.absoluteGaloisGroup K)) := by
  rw [ofFiniteExtensionAbsolute, MonoidHom.range_comp]
  rw [MonoidHom.range_eq_top_of_surjective _
    (equivOpenSubgroupOfFiniteExtension K i).surjective]
  rw [← (MonoidHom.range_eq_map
    ((openSubgroupOfFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)).subtype))]
  exact Subgroup.range_subtype
    (openSubgroupOfFiniteExtension K i : Subgroup (Field.absoluteGaloisGroup K))

theorem map_top_ofFiniteExtensionAbsolute [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Subgroup.map (ofFiniteExtensionAbsolute K i) ⊤ =
      (openSubgroupOfFiniteExtension K i :
        Subgroup (Field.absoluteGaloisGroup K)) := by
  rw [← MonoidHom.range_eq_map, range_ofFiniteExtensionAbsolute]

theorem openSubgroupOfNormalClosureFiniteExtension_le_range
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfNormalClosureFiniteExtension K i :
      Subgroup (Field.absoluteGaloisGroup K)) ≤
      MonoidHom.range (ofFiniteExtensionAbsolute K i) := by
  rw [range_ofFiniteExtensionAbsolute]
  exact openSubgroupOfNormalClosureFiniteExtension_le K i

theorem range_ofFiniteExtensionAbsolute_finiteIndex [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (MonoidHom.range (ofFiniteExtensionAbsolute K i)).FiniteIndex := by
  rw [range_ofFiniteExtensionAbsolute]
  infer_instance

theorem range_ofFiniteExtensionAbsolute_index_eq_finrank
    [FiniteDimensional K L] [IsGalois K (AlgebraicClosure K)]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (MonoidHom.range (ofFiniteExtensionAbsolute K i)).index =
      Module.finrank K L := by
  rw [range_ofFiniteExtensionAbsolute]
  exact openSubgroupOfFiniteExtension_index_eq_finrank K i

theorem isOpen_range_ofFiniteExtensionAbsolute [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    IsOpen (MonoidHom.range (ofFiniteExtensionAbsolute K i) :
      Set (Field.absoluteGaloisGroup K)) := by
  rw [range_ofFiniteExtensionAbsolute]
  exact (openSubgroupOfFiniteExtension K i).isOpen'

theorem range_ofFiniteExtensionAbsolute_conjugateEmbedding_eq_map
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    MonoidHom.range
        (ofFiniteExtensionAbsolute K (conjugateEmbedding K i σ)) =
      Subgroup.map (MulAut.conj σ).toMonoidHom
        (MonoidHom.range (ofFiniteExtensionAbsolute K i)) := by
  rw [range_ofFiniteExtensionAbsolute, range_ofFiniteExtensionAbsolute,
    openSubgroupOfFiniteExtension_conjugateEmbedding_eq_map]

theorem mem_range_ofFiniteExtensionAbsolute_conjugateEmbedding_iff
    [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ τ : Field.absoluteGaloisGroup K) :
    τ ∈ MonoidHom.range
        (ofFiniteExtensionAbsolute K (conjugateEmbedding K i σ)) ↔
      σ⁻¹ * τ * σ ∈ MonoidHom.range (ofFiniteExtensionAbsolute K i) := by
  rw [range_ofFiniteExtensionAbsolute, range_ofFiniteExtensionAbsolute]
  change τ ∈ openSubgroupOfFiniteExtension K (conjugateEmbedding K i σ) ↔
    σ⁻¹ * τ * σ ∈ openSubgroupOfFiniteExtension K i
  exact mem_openSubgroupOfFiniteExtension_conjugateEmbedding_iff K i σ τ

theorem mem_range_ofFiniteExtensionAbsolute_iff [FiniteDimensional K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ MonoidHom.range (ofFiniteExtensionAbsolute K i) ↔
      ∀ x ∈ AlgHom.fieldRange i,
        (show Gal(AlgebraicClosure K / K) from σ) x = x := by
  rw [range_ofFiniteExtensionAbsolute]
  exact mem_openSubgroupOfFiniteExtension K i σ

theorem range_ofFiniteExtensionAbsolute_eq_fixingSubgroupOfExtension
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K) :
    MonoidHom.range (ofFiniteExtensionAbsolute K i) =
      fixingSubgroupOfExtension K i := by
  rw [range_ofFiniteExtensionAbsolute,
    openSubgroupOfFiniteExtension_toSubgroup_eq_fixingSubgroupOfExtension]

instance range_ofFiniteExtensionAbsolute.instNormal
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    (MonoidHom.range (ofFiniteExtensionAbsolute K i)).Normal := by
  rw [range_ofFiniteExtensionAbsolute]
  infer_instance

def quotientRangeEquivGalFieldRangeOfNormalFiniteExtension
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup K ⧸
        MonoidHom.range (ofFiniteExtensionAbsolute K i) ≃*
      Gal(AlgHom.fieldRange i / K) :=
  (QuotientGroup.quotientMulEquivOfEq
      (range_ofFiniteExtensionAbsolute K i)).trans
    (quotientOpenSubgroupEquivGalFieldRangeOfNormalFiniteExtension K i)

@[simp]
theorem quotientRangeEquivGalFieldRangeOfNormalFiniteExtension_mk'
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    quotientRangeEquivGalFieldRangeOfNormalFiniteExtension K i
        (QuotientGroup.mk'
          (MonoidHom.range (ofFiniteExtensionAbsolute K i)) σ) =
      AlgEquiv.restrictNormalHom (AlgHom.fieldRange i) σ := by
  rw [quotientRangeEquivGalFieldRangeOfNormalFiniteExtension,
    MulEquiv.trans_apply]
  change
    quotientOpenSubgroupEquivGalFieldRangeOfNormalFiniteExtension K i
        (QuotientGroup.mk'
          (openSubgroupOfFiniteExtension K i :
            Subgroup (Field.absoluteGaloisGroup K)) σ) =
      AlgEquiv.restrictNormalHom (AlgHom.fieldRange i) σ
  exact quotientOpenSubgroupEquivGalFieldRangeOfNormalFiniteExtension_mk' K i σ

def quotientRangeEquivGalOfNormalFiniteExtension
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    Field.absoluteGaloisGroup K ⧸
        MonoidHom.range (ofFiniteExtensionAbsolute K i) ≃*
      Gal(L / K) :=
  (quotientRangeEquivGalFieldRangeOfNormalFiniteExtension K i).trans
    (AlgEquiv.autCongr (AlgEquiv.ofInjectiveField i)).symm

@[simp]
theorem quotientRangeEquivGalOfNormalFiniteExtension_mk'
    [FiniteDimensional K L] [Normal K L]
    (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    quotientRangeEquivGalOfNormalFiniteExtension K i
        (QuotientGroup.mk'
          (MonoidHom.range (ofFiniteExtensionAbsolute K i)) σ) =
      (AlgEquiv.autCongr (AlgEquiv.ofInjectiveField i)).symm
        ((@AlgEquiv.restrictNormalHom K _ (AlgebraicClosure K) _ _
          (AlgHom.fieldRange i) _ _ _ (fieldRangeIsScalarTower K i) _) σ) := by
  exact congrArg (AlgEquiv.autCongr (AlgEquiv.ofInjectiveField i)).symm
    (quotientRangeEquivGalFieldRangeOfNormalFiniteExtension_mk' K i σ)

section TwoFiniteExtensions

variable {M : Type w} [Field M] [Algebra K M]

theorem range_ofFiniteExtensionAbsolute_le_of_fieldRange_le
    [FiniteDimensional K L] [FiniteDimensional K M]
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K)
    (h : AlgHom.fieldRange iL ≤ AlgHom.fieldRange iM) :
    MonoidHom.range (ofFiniteExtensionAbsolute K iM) ≤
      MonoidHom.range (ofFiniteExtensionAbsolute K iL) := by
  rw [range_ofFiniteExtensionAbsolute, range_ofFiniteExtensionAbsolute]
  exact openSubgroupOfFiniteExtension_le_of_fieldRange_le K iL iM h

theorem range_ofFiniteExtensionAbsolute_comp_le
    [FiniteDimensional K L] [FiniteDimensional K M]
    (i : M →ₐ[K] AlgebraicClosure K) (j : L →ₐ[K] M) :
    MonoidHom.range (ofFiniteExtensionAbsolute K i) ≤
      MonoidHom.range (ofFiniteExtensionAbsolute K (i.comp j)) := by
  rw [range_ofFiniteExtensionAbsolute, range_ofFiniteExtensionAbsolute]
  exact openSubgroupOfFiniteExtension_comp_le K i j

theorem openSubgroupOfFiniteExtensionSup_eq_range_inf
    [FiniteDimensional K L] [FiniteDimensional K M]
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K) :
    (openSubgroupOfFiniteExtensionSup K iL iM :
      Subgroup (Field.absoluteGaloisGroup K)) =
      MonoidHom.range (ofFiniteExtensionAbsolute K iL) ⊓
        MonoidHom.range (ofFiniteExtensionAbsolute K iM) := by
  rw [openSubgroupOfFiniteExtensionSup_toSubgroup,
    range_ofFiniteExtensionAbsolute, range_ofFiniteExtensionAbsolute]

theorem mem_range_ofFiniteExtensionAbsolute_inf_iff
    [FiniteDimensional K L] [FiniteDimensional K M]
    (iL : L →ₐ[K] AlgebraicClosure K)
    (iM : M →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ MonoidHom.range (ofFiniteExtensionAbsolute K iL) ⊓
        MonoidHom.range (ofFiniteExtensionAbsolute K iM) ↔
      (∀ x : L, (show Gal(AlgebraicClosure K / K) from σ) (iL x) = iL x) ∧
        ∀ y : M, (show Gal(AlgebraicClosure K / K) from σ) (iM y) = iM y := by
  rw [← openSubgroupOfFiniteExtensionSup_eq_range_inf]
  change
    σ ∈ openSubgroupOfFiniteExtensionSup K iL iM ↔
      (∀ x : L, (show Gal(AlgebraicClosure K / K) from σ) (iL x) = iL x) ∧
        ∀ y : M, (show Gal(AlgebraicClosure K / K) from σ) (iM y) = iM y
  exact mem_openSubgroupOfFiniteExtensionSup_iff_forall_apply_eq K iL iM σ

end TwoFiniteExtensions

theorem mem_range_ofFiniteExtensionAbsolute_iff_forall_apply_eq
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ MonoidHom.range (ofFiniteExtensionAbsolute K i) ↔
      ∀ x : L, (show Gal(AlgebraicClosure K / K) from σ) (i x) = i x := by
  rw [range_ofFiniteExtensionAbsolute_eq_fixingSubgroupOfExtension]
  rfl

@[simp]
theorem ofFiniteExtensionAbsolute_apply_embedding
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup L) (x : L) :
    (show Gal(AlgebraicClosure K / K) from
      ofFiniteExtensionAbsolute K i σ) (i x) = i x := by
  exact (mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq K i
    (ofFiniteExtensionAbsolute K i σ)).1
      (ofFiniteExtensionAbsolute_mem_openSubgroup K i σ) x

@[simp]
theorem coe_toOpenSubgroupOfFiniteExtension_apply_embedding
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup L) (x : L) :
    (show Gal(AlgebraicClosure K / K) from
      ((toOpenSubgroupOfFiniteExtension K i σ :
        openSubgroupOfFiniteExtension K i) :
        Field.absoluteGaloisGroup K)) (i x) = i x := by
  simpa [ofFiniteExtensionAbsolute_apply]
    using ofFiniteExtensionAbsolute_apply_embedding K i σ x

theorem exists_ofFiniteExtensionAbsolute_eq_iff_mem_openSubgroup
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    (∃ τ : Field.absoluteGaloisGroup L,
      ofFiniteExtensionAbsolute K i τ = σ) ↔
      σ ∈ openSubgroupOfFiniteExtension K i := by
  rw [← MonoidHom.mem_range, range_ofFiniteExtensionAbsolute]
  rfl

@[simp]
theorem ofFiniteExtensionAbsolute_equivOpenSubgroupOfFiniteExtension_symm
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : openSubgroupOfFiniteExtension K i) :
    ofFiniteExtensionAbsolute K i
        ((equivOpenSubgroupOfFiniteExtension K i).symm σ) =
      (σ : Field.absoluteGaloisGroup K) := by
  rw [ofFiniteExtensionAbsolute_apply]
  simp

section TwoFiniteExtensionsTower

variable {M : Type w} [Field M] [Algebra K M]

def ofFiniteExtensionAbsoluteTower
    [FiniteDimensional K L] [FiniteDimensional K M]
    (i : M →ₐ[K] AlgebraicClosure K) (j : L →ₐ[K] M) :
    Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup L :=
  let hle :
      (openSubgroupOfFiniteExtension K i :
        Subgroup (Field.absoluteGaloisGroup K)) ≤
        openSubgroupOfFiniteExtension K (i.comp j) :=
    openSubgroupOfFiniteExtension_comp_le K i j
  let φ : Field.absoluteGaloisGroup M →*
      openSubgroupOfFiniteExtension K (i.comp j) :=
    { toFun := fun σ =>
        ⟨ofFiniteExtensionAbsolute K i σ,
          hle (ofFiniteExtensionAbsolute_mem_openSubgroup K i σ)⟩
      map_one' := by
        ext
        simp [ofFiniteExtensionAbsolute]
      map_mul' := by
        intro σ τ
        ext
        simp [ofFiniteExtensionAbsolute] }
  ((equivOpenSubgroupOfFiniteExtension K (i.comp j)).symm.toMonoidHom).comp φ

@[simp]
theorem ofFiniteExtensionAbsoluteTower_naturality
    [FiniteDimensional K L] [FiniteDimensional K M]
    (i : M →ₐ[K] AlgebraicClosure K) (j : L →ₐ[K] M)
    (σ : Field.absoluteGaloisGroup M) :
    ofFiniteExtensionAbsolute K (i.comp j)
        (ofFiniteExtensionAbsoluteTower K i j σ) =
      ofFiniteExtensionAbsolute K i σ := by
  let hle :
      (openSubgroupOfFiniteExtension K i :
        Subgroup (Field.absoluteGaloisGroup K)) ≤
        openSubgroupOfFiniteExtension K (i.comp j) :=
    openSubgroupOfFiniteExtension_comp_le K i j
  let s : openSubgroupOfFiniteExtension K (i.comp j) :=
    ⟨ofFiniteExtensionAbsolute K i σ,
      hle (ofFiniteExtensionAbsolute_mem_openSubgroup K i σ)⟩
  unfold ofFiniteExtensionAbsoluteTower
  change
    ofFiniteExtensionAbsolute K (i.comp j)
        ((equivOpenSubgroupOfFiniteExtension K (i.comp j)).symm s) =
      ofFiniteExtensionAbsolute K i σ
  exact ofFiniteExtensionAbsolute_equivOpenSubgroupOfFiniteExtension_symm
    K (i.comp j) s

theorem ofFiniteExtensionAbsoluteTower_injective
    [FiniteDimensional K L] [FiniteDimensional K M]
    (i : M →ₐ[K] AlgebraicClosure K) (j : L →ₐ[K] M) :
    Function.Injective (ofFiniteExtensionAbsoluteTower K i j) := by
  intro σ τ hστ
  apply ofFiniteExtensionAbsolute_injective K i
  rw [← ofFiniteExtensionAbsoluteTower_naturality K i j σ,
    hστ, ofFiniteExtensionAbsoluteTower_naturality K i j τ]

theorem map_top_ofFiniteExtensionAbsoluteTower_eq_comap_range
    [FiniteDimensional K L] [FiniteDimensional K M]
    (i : M →ₐ[K] AlgebraicClosure K) (j : L →ₐ[K] M) :
    Subgroup.map (ofFiniteExtensionAbsoluteTower K i j) ⊤ =
      Subgroup.comap (ofFiniteExtensionAbsolute K (i.comp j))
        (MonoidHom.range (ofFiniteExtensionAbsolute K i)) := by
  ext σ
  constructor
  · rintro ⟨τ, -, rfl⟩
    rw [Subgroup.mem_comap]
    exact ⟨τ, (ofFiniteExtensionAbsoluteTower_naturality K i j τ).symm⟩
  · intro hσ
    rw [Subgroup.mem_comap] at hσ
    rcases hσ with ⟨τ, hτ⟩
    refine ⟨τ, trivial, ?_⟩
    apply ofFiniteExtensionAbsolute_injective K (i.comp j)
    rw [ofFiniteExtensionAbsoluteTower_naturality K i j τ]
    exact hτ

end TwoFiniteExtensionsTower

theorem existsUnique_ofFiniteExtensionAbsolute_eq_of_mem_openSubgroup
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K)
    (hσ : σ ∈ openSubgroupOfFiniteExtension K i) :
    ∃! τ : Field.absoluteGaloisGroup L,
      ofFiniteExtensionAbsolute K i τ = σ := by
  let s : openSubgroupOfFiniteExtension K i := ⟨σ, hσ⟩
  refine ⟨(equivOpenSubgroupOfFiniteExtension K i).symm s, ?_, ?_⟩
  · exact ofFiniteExtensionAbsolute_equivOpenSubgroupOfFiniteExtension_symm K i s
  · intro τ hτ
    exact ofFiniteExtensionAbsolute_injective K i (by
      rw [hτ,
        ofFiniteExtensionAbsolute_equivOpenSubgroupOfFiniteExtension_symm K i s])

theorem existsUnique_ofFiniteExtensionAbsolute_eq_iff_forall_apply_eq
    [FiniteDimensional K L] (i : L →ₐ[K] AlgebraicClosure K)
    (σ : Field.absoluteGaloisGroup K) :
    (∃! τ : Field.absoluteGaloisGroup L,
      ofFiniteExtensionAbsolute K i τ = σ) ↔
      ∀ x : L, (show Gal(AlgebraicClosure K / K) from σ) (i x) = i x := by
  constructor
  · rintro ⟨τ, hτ, _⟩ x
    rw [← hτ]
    exact ofFiniteExtensionAbsolute_apply_embedding K i τ x
  · intro hσ
    exact existsUnique_ofFiniteExtensionAbsolute_eq_of_mem_openSubgroup K i σ
      ((mem_openSubgroupOfFiniteExtension_iff_forall_apply_eq K i σ).2 hσ)

end FiniteExtension

end absoluteGaloisGroup
end Field

namespace DiscreteValuationField
namespace HenselianDVF

variable {K : Type u} [Field K]

theorem mem_absoluteValuationSubring_iff_apply_mem_of_finite_separable_intermediate
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (target : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} E)
    (hA : target.valuation.valuationSubring = (RamificationTheory.ValuationSubring.restrictIntermediateField A E))
    (huniq :
      ValuationTheory.DiscreteValuationField.HenselianDVF.HasUniqueValuationExtension.{u, v, u, w, u}
        F target)
    (sigma : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from sigma) (x : AlgebraicClosure K) ∈ A :=
  RamificationTheory.Field.absoluteGaloisGroup.valuationSubring_mem_preserved_on_finite_separable_intermediate
    (K := K) F A E target hA huniq sigma x

end HenselianDVF
end DiscreteValuationField

end

end RamificationTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.LocalResidueDatum
section
namespace LocalClassFieldTheory

open ClassFormation

open ValuationTheory RamificationTheory LocalFieldTheory

noncomputable section

open scoped Pointwise ValuativeRel
open HilbertRamification.ValuationSubring
open Field.absoluteGaloisGroup

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

local instance localSeparableClosureAlgebra :
    Algebra (SeparableClosure K) (AlgebraicClosure K) :=
  (separableClosure K (AlgebraicClosure K)).val.toRingHom.toAlgebra

local instance localSeparableClosureScalarTower :
    IsScalarTower K (SeparableClosure K) (AlgebraicClosure K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

noncomputable def localAbsoluteValuationSubring :
    ValuationSubring (AlgebraicClosure K) :=
  Classical.choose
    (ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring
      (L := AlgebraicClosure K) (localCompleteDVF K).valuation)

private theorem localAbsoluteValuationSubring_pullback (x : K) :
    algebraMap K (AlgebraicClosure K) x ∈
        localAbsoluteValuationSubring K ↔
      x ∈ (localCompleteDVF K).valuation.valuationSubring := by
  rcases Classical.choose_spec
      (ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring
        (L := AlgebraicClosure K) (localCompleteDVF K).valuation) with
    ⟨_hmap, _hlocal, hpullback⟩
  exact hpullback x

private noncomputable instance localAbsoluteValuationHasExtension :
    (localCompleteDVF K).valuation.HasExtension
      (localAbsoluteValuationSubring K).valuation :=
  ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    (localCompleteDVF K).valuation (localAbsoluteValuationSubring K)
      (localAbsoluteValuationSubring_pullback K)

noncomputable def localSeparableValuationSubring :
    ValuationSubring (SeparableClosure K) :=
  (localAbsoluteValuationSubring K).comap
    (algebraMap (SeparableClosure K) (AlgebraicClosure K))

theorem localSeparableValuationSubring_pullback (x : K) :
    algebraMap K (SeparableClosure K) x ∈
        localSeparableValuationSubring K ↔
      x ∈ (localCompleteDVF K).valuation.valuationSubring := by
  change algebraMap (SeparableClosure K) (AlgebraicClosure K)
      (algebraMap K (SeparableClosure K) x) ∈
        localAbsoluteValuationSubring K ↔ _
  rw [← IsScalarTower.algebraMap_apply K (SeparableClosure K)
    (AlgebraicClosure K)]
  exact localAbsoluteValuationSubring_pullback K x

noncomputable instance localSeparableValuationHasExtension :
    (localCompleteDVF K).valuation.HasExtension
      (localSeparableValuationSubring K).valuation :=
  ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    (localCompleteDVF K).valuation (localSeparableValuationSubring K)
      (localSeparableValuationSubring_pullback K)

theorem localSeparableValuationSubring_eq_of_hasExtension
    (B : ValuationSubring (SeparableClosure K))
    [(localCompleteDVF K).valuation.HasExtension B.valuation] :
    localSeparableValuationSubring K = B := by
  ext z
  let E : IntermediateField K (SeparableClosure K) :=
    IntermediateField.adjoin K ({z} : Set (SeparableClosure K))
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral z)
  let : Algebra.IsSeparable K E := inferInstance
  obtain ⟨target, hExt, _hIntegralClosure, _hFundamental⟩ :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := K) (L := E) (localCompleteDVF K)
  let : (localCompleteDVF K).valuation.HasExtension target.valuation := hExt
  let : IsScalarTower (localCompleteDVF K).valuationSubring
      target.valuationSubring E :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
      (localCompleteDVF K).valuation target.valuation
  let Ares := (localSeparableValuationSubring K).restrictIntermediateField E
  let Bres := B.restrictIntermediateField E
  let : (localCompleteDVF K).valuation.HasExtension Ares.valuation :=
    RamificationTheory.ValuationSubring.restrictIntermediateField_hasExtension
      (localCompleteDVF K).valuation (localSeparableValuationSubring K) E
  let : (localCompleteDVF K).valuation.HasExtension Bres.valuation :=
    RamificationTheory.ValuationSubring.restrictIntermediateField_hasExtension
      (localCompleteDVF K).valuation B E
  have hA : target.valuation.valuationSubring = Ares :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      (localCompleteDVF K) target Ares
  have hB : target.valuation.valuationSubring = Bres :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      (localCompleteDVF K) target Bres
  have hAB : Ares = Bres := hA.symm.trans hB
  let zE : E :=
    ⟨z, IntermediateField.subset_adjoin (F := K)
      (S := ({z} : Set (SeparableClosure K))) (by simp)⟩
  change zE ∈ Ares ↔ zE ∈ Bres
  rw [hAB]

theorem localSeparableDecompositionGroup_eq_top :
    decompositionGroup K (localSeparableValuationSubring K) = ⊤ := by
  apply top_unique
  intro sigma _hsigma
  change sigma • localSeparableValuationSubring K =
    localSeparableValuationSubring K
  let : (localCompleteDVF K).valuation.HasExtension
      (sigma • localSeparableValuationSubring K).valuation :=
    RamificationTheory.ValuationSubring.smul_hasExtension
      (localCompleteDVF K).valuation (localSeparableValuationSubring K) sigma
  exact (localSeparableValuationSubring_eq_of_hasExtension K
    (sigma • localSeparableValuationSubring K)).symm

noncomputable def localBaseValuationSubringEquivDecompositionField :
    (localCompleteDVF K).valuationSubring ≃+*
      decompositionFieldValuationSubring K
        (localSeparableValuationSubring K) := by
  let A := localSeparableValuationSubring K
  let Z := decompositionField K A
  have hZ : Z = ⊥ := by
    change IntermediateField.fixedField (decompositionGroup K A) = ⊥
    rw [localSeparableDecompositionGroup_eq_top K]
    simpa using
      (InfiniteGalois.fixedField_fixingSubgroup
        (⊥ : IntermediateField K (SeparableClosure K)))
  let eKZ : K ≃ₐ[K] Z :=
    (IntermediateField.botEquiv K (SeparableClosure K)).symm.trans
      (IntermediateField.equivOfEq hZ.symm)
  have hto (x : (localCompleteDVF K).valuationSubring) :
      ((eKZ (x : K) : Z) : SeparableClosure K) ∈ A := by
    have he : ((eKZ (x : K) : Z) : SeparableClosure K) =
        algebraMap K (SeparableClosure K) (x : K) := rfl
    rw [he]
    exact (localSeparableValuationSubring_pullback K (x : K)).2 x.property
  let toFun : (localCompleteDVF K).valuationSubring →
      decompositionFieldValuationSubring K A :=
    fun x => ⟨eKZ (x : K), hto x⟩
  have hinv (z : decompositionFieldValuationSubring K A) :
      eKZ.symm (z : Z) ∈ (localCompleteDVF K).valuation.valuationSubring := by
    apply (localSeparableValuationSubring_pullback K (eKZ.symm (z : Z))).1
    have he : algebraMap K (SeparableClosure K) (eKZ.symm (z : Z)) =
        ((z : Z) : SeparableClosure K) := by
      exact congrArg Subtype.val (eKZ.apply_symm_apply (z : Z))
    rw [he]
    exact z.property
  let invFun : decompositionFieldValuationSubring K A →
      (localCompleteDVF K).valuationSubring :=
    fun z => ⟨eKZ.symm (z : Z), hinv z⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        dsimp [toFun, invFun]
        apply Subtype.ext
        change eKZ.symm (eKZ (x : K)) = (x : K)
        exact eKZ.symm_apply_apply (x : K)
      right_inv := fun z => by
        dsimp [toFun, invFun]
        apply Subtype.ext
        change eKZ (eKZ.symm (z : Z)) = (z : Z)
        exact eKZ.apply_symm_apply (z : Z)
      map_add' := fun x y => by
        dsimp [toFun]
        apply Subtype.ext
        exact eKZ.map_add (x : K) (y : K)
      map_mul' := fun x y => by
        dsimp [toFun]
        apply Subtype.ext
        exact eKZ.map_mul (x : K) (y : K) }

noncomputable def localBaseResidueEquivDecompositionResidue :
    (localCompleteDVF K).residueField ≃+*
      decompositionResidueField K (localSeparableValuationSubring K) :=
  (IsLocalRing.ResidueField.mapEquiv
      (localBaseValuationSubringEquivDecompositionField K)).trans
    (decompositionFieldResidueEquiv (K := K)
      (localSeparableValuationSubring K))

theorem localBaseResidueEquivDecompositionResidue_algebraMap
    (x : (localCompleteDVF K).valuationSubring) :
    algebraMap
        (decompositionResidueField K (localSeparableValuationSubring K))
        (selectedResidueField (localSeparableValuationSubring K))
        (localBaseResidueEquivDecompositionResidue K
          (IsLocalRing.residue (localCompleteDVF K).valuationSubring x)) =
      IsLocalRing.residue (localSeparableValuationSubring K)
        (⟨algebraMap K (SeparableClosure K) (x : K),
          (localSeparableValuationSubring_pullback K (x : K)).2
            x.property⟩ : localSeparableValuationSubring K) := by
  rfl

noncomputable instance localDecompositionResidueFinite :
    Finite (decompositionResidueField K
      (localSeparableValuationSubring K)) := by
  have : Finite (localCompleteDVF K).residueField := by
    change Finite 𝓀[K]
    infer_instance
  exact Finite.of_equiv (localCompleteDVF K).residueField
    (localBaseResidueEquivDecompositionResidue K).toEquiv

noncomputable instance localDecompositionResidueFintype :
    Fintype (decompositionResidueField K
      (localSeparableValuationSubring K)) :=
  Fintype.ofFinite _

instance localSelectedResidueIsAlgClosed :
    IsAlgClosed (selectedResidueField
      (localSeparableValuationSubring K)) := by
  let A := localAbsoluteValuationSubring K
  let B := localSeparableValuationSubring K
  let barI := valuationSubringComapResidueMap
    (F := SeparableClosure K) A
  let : Algebra (selectedResidueField B) (selectedResidueField A) :=
    barI.toAlgebra
  let : IsPurelyInseparable (SeparableClosure K) (AlgebraicClosure K) :=
    separableClosure.isPurelyInseparable K (AlgebraicClosure K)
  let : IsPurelyInseparable (selectedResidueField B)
      (selectedResidueField A) :=
    valuationSubring_comap_residueField_isPurelyInseparable
      (F := SeparableClosure K) A
  let : PerfectField (decompositionResidueField K B) := inferInstance
  let : Algebra.IsAlgebraic (decompositionResidueField K B)
      (selectedResidueField B) :=
    (decompositionResidueExtension_normal (K := K) B).toIsAlgebraic
  let : PerfectField (selectedResidueField B) :=
    Algebra.IsAlgebraic.perfectField
      (K := decompositionResidueField K B)
      (L := selectedResidueField B)
  let : Algebra.IsSeparable (selectedResidueField B)
      (selectedResidueField A) := inferInstance
  have hsurjective : Function.Surjective barI :=
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable
      (selectedResidueField B) (selectedResidueField A)
  let e : selectedResidueField B ≃+* selectedResidueField A :=
    RingEquiv.ofBijective barI ⟨barI.injective, hsurjective⟩
  let : IsAlgClosed (selectedResidueField A) :=
    valuationSubring_residueField_isAlgClosed A
  exact IsAlgClosed.of_ringEquiv (selectedResidueField A)
    (selectedResidueField B) e.symm

private noncomputable def localSelectedResidueLift
    (x : selectedResidueField (localSeparableValuationSubring K)) :
    localSeparableValuationSubring K :=
  Classical.choose (IsLocalRing.residue_surjective x)

@[simp]
private theorem localSelectedResidueLift_residue
    (x : selectedResidueField (localSeparableValuationSubring K)) :
    IsLocalRing.residue (localSeparableValuationSubring K)
        (localSelectedResidueLift K x) = x :=
  Classical.choose_spec (IsLocalRing.residue_surjective x)

theorem localSeparableResidueAlgAction_continuous :
    Continuous
      (residueAlgActionOfEqTop K
        (localSeparableValuationSubring K)
        (localSeparableDecompositionGroup_eq_top K)) := by
  classical
  let A := localSeparableValuationSubring K
  let k : Type := decompositionResidueField K A
  let Omega : Type := selectedResidueField A
  let hA := localSeparableDecompositionGroup_eq_top K
  let rho := residueAlgActionOfEqTop K A hA
  refine continuous_of_continuousAt_one rho ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff k Omega s).1 hs with
    ⟨E, hE, hEs⟩
  let : Algebra k E := E.algebra
  let : FiniteDimensional k E := hE
  let : Finite E := Module.finite_of_finite
    (decompositionResidueField K (localSeparableValuationSubring K))
  let : Fintype E := Fintype.ofFinite E
  let lifts : Finset (SeparableClosure K) :=
    Finset.univ.image (fun x : E =>
      ((localSelectedResidueLift K (x : Omega) : A) : SeparableClosure K))
  let F : IntermediateField K (SeparableClosure K) :=
    IntermediateField.adjoin K (lifts : Set (SeparableClosure K))
  let : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin (fun x _hx =>
      Algebra.IsIntegral.isIntegral x)
  refine (krullTopology_mem_nhds_one_iff K (SeparableClosure K)
    (rho ⁻¹' s)).2 ?_
  refine ⟨F, inferInstance, ?_⟩
  intro sigma hsigma
  apply hEs
  change rho sigma ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let y : E := ⟨x, hx⟩
  let a : A := localSelectedResidueLift K (y : Omega)
  have ha_lifts : (a : SeparableClosure K) ∈ lifts := by
    apply Finset.mem_image.mpr
    exact ⟨y, Finset.mem_univ y, rfl⟩
  have haF : (a : SeparableClosure K) ∈ F :=
    IntermediateField.subset_adjoin (F := K)
      (S := (lifts : Set (SeparableClosure K))) ha_lifts
  have hfix : sigma (a : SeparableClosure K) = (a : SeparableClosure K) :=
    (IntermediateField.mem_fixingSubgroup_iff F sigma).mp hsigma
      (a : SeparableClosure K) haF
  change rho sigma (y : Omega) = (y : Omega)
  rw [← localSelectedResidueLift_residue K (y : Omega)]
  change IsLocalRing.residue A
      ((toDecompositionGroupOfEqTop
        K A hA sigma) • a) = IsLocalRing.residue A a
  congr 1
  apply Subtype.ext
  exact hfix

noncomputable def localSeparableResidueAlgAction :
    Gal(SeparableClosure K / K) →ₜ*
      (selectedResidueField (localSeparableValuationSubring K) ≃ₐ[
        decompositionResidueField K (localSeparableValuationSubring K)]
          selectedResidueField (localSeparableValuationSubring K)) where
  toMonoidHom :=
    residueAlgActionOfEqTop K
      (localSeparableValuationSubring K)
      (localSeparableDecompositionGroup_eq_top K)
  continuous_toFun := localSeparableResidueAlgAction_continuous K

theorem localSeparableResidueAlgAction_surjective :
    Function.Surjective (localSeparableResidueAlgAction K) :=
  residueAlgActionOfEqTop_surjective K
    (localSeparableValuationSubring K)
    (localSeparableDecompositionGroup_eq_top K)

noncomputable def localResidueDegree :
    Gal(SeparableClosure K / K) →ₜ* ZHatMul where
  toMonoidHom :=
    (residueAbsoluteDegreeIn
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField (localSeparableValuationSubring K))).toMonoidHom.comp
        (localSeparableResidueAlgAction K).toMonoidHom
  continuous_toFun :=
    (residueAbsoluteDegreeIn
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField
        (localSeparableValuationSubring K))).continuous_toFun.comp
      (localSeparableResidueAlgAction K).continuous_toFun

theorem localResidueDegree_surjective :
    Function.Surjective (localResidueDegree K) := by
  intro z
  obtain ⟨tau, htau⟩ :=
    (residueDatumIn
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField
        (localSeparableValuationSubring K))).degree_surjective z
  obtain ⟨sigma, hsigma⟩ :=
    localSeparableResidueAlgAction_surjective K tau
  refine ⟨sigma, ?_⟩
  change residueAbsoluteDegreeIn
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField (localSeparableValuationSubring K))
        (localSeparableResidueAlgAction K sigma) = z
  rw [hsigma]
  simpa [residueDatumIn] using htau

noncomputable def localResidueDatum :
    DegreeData (Gal(SeparableClosure K / K)) where
  degree := localResidueDegree K
  degree_surjective := localResidueDegree_surjective K

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteSubgroupResidueDegree
section
namespace LocalClassFieldTheory
open CyclicCohomology RamificationTheory ClassFormation

open LocalFieldTheory

noncomputable section

open scoped Pointwise ValuativeRel
open HilbertRamification.ValuationSubring
open Field.absoluteGaloisGroup

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

noncomputable def localAbstractFixedResidueIntermediateField
    (H : ClosedSubgroup (Gal(SeparableClosure K / K))) :
    IntermediateField
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField (localSeparableValuationSubring K)) := by
  let E := abstractFixedField K (SeparableClosure K) H
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Omega := selectedResidueField A
  let kE := decompositionResidueField E A
  exact IntermediateField.adjoin k
    (Set.range (algebraMap kE Omega))

noncomputable local instance localAbstractFixedResidueIntermediateFieldAlgebra
    (H : ClosedSubgroup (Gal(SeparableClosure K / K))) :
    Algebra
      (decompositionResidueField K (localSeparableValuationSubring K))
      (localAbstractFixedResidueIntermediateField K H) :=
  (localAbstractFixedResidueIntermediateField K H).algebra

noncomputable local instance localAbstractFixedResidueIntermediateFieldSMul
    (H : ClosedSubgroup (Gal(SeparableClosure K / K))) :
    SMul
      (decompositionResidueField K (localSeparableValuationSubring K))
      (localAbstractFixedResidueIntermediateField K H) :=
  @Algebra.toSMul _ _ _ _
    (localAbstractFixedResidueIntermediateFieldAlgebra K H)

noncomputable local instance localAbstractFixedResidueIntermediateFieldModule
    (H : ClosedSubgroup (Gal(SeparableClosure K / K))) :
    Module
      (decompositionResidueField K (localSeparableValuationSubring K))
      (localAbstractFixedResidueIntermediateField K H) :=
  @Algebra.toModule _ _ _ _
    (localAbstractFixedResidueIntermediateFieldAlgebra K H)

theorem localAbstractFixedDecompositionGroup_eq_top
    (H : ClosedSubgroup (Gal(SeparableClosure K / K))) :
    decompositionGroup (abstractFixedField K (SeparableClosure K) H)
      (localSeparableValuationSubring K) = ⊤ := by
  let E := abstractFixedField K (SeparableClosure K) H
  let A := localSeparableValuationSubring K
  apply top_unique
  intro tau _htau
  let sigma : Gal(SeparableClosure K / K) := tau.restrictScalars K
  have hsigma : sigma • A = A := by
    change sigma ∈ decompositionGroup K A
    rw [localSeparableDecompositionGroup_eq_top K]
    exact Subgroup.mem_top sigma
  change tau • A = A
  exact hsigma

theorem localAbstractFixedResidueAction_apply
    (H : ClosedSubgroup (Gal(SeparableClosure K / K)))
    (sigma : H.toSubgroup)
    (x : selectedResidueField (localSeparableValuationSubring K)) :
    localSeparableResidueAlgAction K sigma.1 x =
      residueAlgActionOfEqTop
        (abstractFixedField K (SeparableClosure K) H)
        (localSeparableValuationSubring K)
        (localAbstractFixedDecompositionGroup_eq_top K H)
        (abstractSubgroupEquivGaloisGroup K (SeparableClosure K) H sigma) x := by
  let A := localSeparableValuationSubring K
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  change IsLocalRing.residue A
      ((toDecompositionGroupOfEqTop K A
        (localSeparableDecompositionGroup_eq_top K) sigma.1) • a) =
    IsLocalRing.residue A
      ((toDecompositionGroupOfEqTop
        (abstractFixedField K (SeparableClosure K) H) A
        (localAbstractFixedDecompositionGroup_eq_top K H)
        (abstractSubgroupEquivGaloisGroup K (SeparableClosure K) H sigma)) • a)
  congr 1

theorem localAbstractFixedResidueAction_map_eq_fixingSubgroup
    (H : ClosedSubgroup (Gal(SeparableClosure K / K))) :
    H.toSubgroup.map (localSeparableResidueAlgAction K).toMonoidHom =
      (localAbstractFixedResidueIntermediateField K H).fixingSubgroup := by
  let E := abstractFixedField K (SeparableClosure K) H
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Omega := selectedResidueField A
  let kE := decompositionResidueField E A
  let rhoK := localSeparableResidueAlgAction K
  let hE := localAbstractFixedDecompositionGroup_eq_top K H
  let rhoE := residueAlgActionOfEqTop E A hE
  let F := localAbstractFixedResidueIntermediateField K H
  ext tau
  constructor
  · rintro ⟨sigma, hsigma, rfl⟩
    let sigmaH : H.toSubgroup := ⟨sigma, hsigma⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let T : IntermediateField k Omega :=
      by
        refine
          { carrier :=
              {y | rhoK sigma y = y}
            zero_mem' := ?proofZeromem, one_mem' := ?proofOnemem, add_mem' := ?proofAddmem, mul_mem' := ?proofMulmem, algebraMap_mem' := ?proofAlgebramapmem, inv_mem' := ?proofInvmem }
        case proofZeromem =>
          simp
        case proofOnemem =>
          simp
        case proofAddmem =>
          intro y z hy hz
          change rhoK sigma y = y at hy
          change rhoK sigma z = z at hz
          change rhoK sigma (y + z) = y + z
          rw [map_add]
          exact congrArg₂ (fun a b : Omega => a + b) hy hz
        case proofMulmem =>
          intro y z hy hz
          change rhoK sigma y = y at hy
          change rhoK sigma z = z at hz
          change rhoK sigma (y * z) = y * z
          rw [map_mul]
          exact congrArg₂ (fun a b : Omega => a * b) hy hz
        case proofAlgebramapmem =>
          exact fun y => (rhoK sigma).commutes y
        case proofInvmem =>
          intro y hy
          change rhoK sigma y = y at hy
          simp [hy]
    have hrange : Set.range (algebraMap kE Omega) ⊆ T := by
      rintro y ⟨z, rfl⟩
      have hbase : rhoK sigma (algebraMap kE Omega z) =
          algebraMap kE Omega z := by
        rw [localAbstractFixedResidueAction_apply K H sigmaH]
        exact (rhoE (abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H sigmaH)).commutes z
      change rhoK sigma (algebraMap kE Omega z) =
        algebraMap kE Omega z
      exact hbase
    have hFT : F ≤ T := by
      apply IntermediateField.adjoin_le_iff.mpr
      exact hrange
    have hxT : x ∈ T := hFT hx
    change rhoK sigma x = x
    change rhoK sigma x = x at hxT
    exact hxT
  · intro htau
    let tauE : Omega ≃ₐ[kE] Omega :=
      { tau.toRingEquiv with
        commutes' := fun z => by
          have hzF : algebraMap kE Omega z ∈ F := by
            apply IntermediateField.subset_adjoin
            exact ⟨z, rfl⟩
          exact (IntermediateField.mem_fixingSubgroup_iff F tau).mp
            htau (algebraMap kE Omega z) hzF }
    obtain ⟨sigmaE, hsigmaE⟩ :=
      residueAlgActionOfEqTop_surjective E A hE tauE
    let sigmaH : H.toSubgroup :=
      (abstractSubgroupEquivGaloisGroup K (SeparableClosure K) H).symm sigmaE
    refine ⟨sigmaH.1, sigmaH.2, ?_⟩
    apply AlgEquiv.ext
    intro x
    change localSeparableResidueAlgAction K sigmaH.1 x = tau x
    rw [localAbstractFixedResidueAction_apply K H sigmaH]
    have hsigmaH : abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H sigmaH = sigmaE :=
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H).apply_symm_apply sigmaE
    rw [hsigmaH, hsigmaE]
    rfl

theorem localAbstractFixedResidueAction_mem_fixingSubgroup
    (H : ClosedSubgroup (Gal(SeparableClosure K / K)))
    (sigma : H.toSubgroup) :
    localSeparableResidueAlgAction K sigma.1 ∈
      (localAbstractFixedResidueIntermediateField K H).fixingSubgroup := by
  rw [← localAbstractFixedResidueAction_map_eq_fixingSubgroup K H]
  exact ⟨sigma.1, sigma.2, rfl⟩

noncomputable def localAbstractFixedResidueActionOverIntermediateField
    (H : ClosedSubgroup (Gal(SeparableClosure K / K))) :
    H.toSubgroup →*
      (selectedResidueField (localSeparableValuationSubring K) ≃ₐ[
        localAbstractFixedResidueIntermediateField K H]
        selectedResidueField (localSeparableValuationSubring K)) := by
  let F := localAbstractFixedResidueIntermediateField K H
  let rhoH : H.toSubgroup →*
      (selectedResidueField (localSeparableValuationSubring K) ≃ₐ[
        decompositionResidueField K (localSeparableValuationSubring K)]
        selectedResidueField (localSeparableValuationSubring K)) :=
    (localSeparableResidueAlgAction K).toMonoidHom.comp H.toSubgroup.subtype
  let rhoF : H.toSubgroup →* F.fixingSubgroup :=
    rhoH.codRestrict F.fixingSubgroup
      (localAbstractFixedResidueAction_mem_fixingSubgroup K H)
  exact
    (IntermediateField.fixingSubgroupEquiv F).toMonoidHom.comp rhoF

@[simp]
theorem localAbstractFixedResidueActionOverIntermediateField_apply
    (H : ClosedSubgroup (Gal(SeparableClosure K / K)))
    (sigma : H.toSubgroup)
    (x : selectedResidueField (localSeparableValuationSubring K)) :
    localAbstractFixedResidueActionOverIntermediateField K H sigma x =
      localSeparableResidueAlgAction K sigma.1 x := by
  rfl

theorem localAbstractFixedResidueIntermediateField_finiteDimensional
    (H : ClosedSubgroup (Gal(SeparableClosure K / K)))
    [Finite
      ((baseField (Gal(SeparableClosure K / K))).toSubgroup ⧸
        extensionSubgroup
          (baseField (Gal(SeparableClosure K / K))) H
          (le_baseField H))] :
    FiniteDimensional
      (decompositionResidueField K (localSeparableValuationSubring K))
      (localAbstractFixedResidueIntermediateField K H) := by
  let G := Gal(SeparableClosure K / K)
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Omega := selectedResidueField A
  let rho := (localSeparableResidueAlgAction K).toMonoidHom
  let F := localAbstractFixedResidueIntermediateField K H
  let : Finite (G ⧸ H.toSubgroup) :=
    ambientQuotientFiniteOfAbstractFinite
      K (SeparableClosure K) H inferInstance
  have hHindex : H.toSubgroup.index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  have hmapIndex : (H.toSubgroup.map rho).index ≠ 0 := by
    intro hzero
    have hdiv : (H.toSubgroup.map rho).index ∣ H.toSubgroup.index :=
      H.toSubgroup.index_map_dvd (localSeparableResidueAlgAction_surjective K)
    rw [hzero] at hdiv
    exact hHindex (eq_zero_of_zero_dvd hdiv)
  let : Finite
      ((Omega ≃ₐ[k] Omega) ⧸ H.toSubgroup.map rho) :=
    (Subgroup.index_ne_zero_iff_finite (H := H.toSubgroup.map rho)).mp
      hmapIndex
  have himage : H.toSubgroup.map rho = F.fixingSubgroup :=
    localAbstractFixedResidueAction_map_eq_fixingSubgroup K H
  let : Finite ((Omega ≃ₐ[k] Omega) ⧸ F.fixingSubgroup) := by
    rw [← himage]
    infer_instance
  let : Subgroup.FiniteIndex F.fixingSubgroup :=
    F.fixingSubgroup.finiteIndex_of_finite_quotient
  apply (InfiniteGalois.isOpen_iff_finite (K := Omega) F).1
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex
    F.fixingSubgroup (InfiniteGalois.fixingSubgroup_isClosed F)

noncomputable def localAbstractFixedResidueFiniteGaloisIntermediateField
    (H : ClosedSubgroup (Gal(SeparableClosure K / K)))
    [Finite
      ((baseField (Gal(SeparableClosure K / K))).toSubgroup ⧸
        extensionSubgroup
          (baseField (Gal(SeparableClosure K / K))) H
          (le_baseField H))] :
    FiniteGaloisIntermediateField
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField (localSeparableValuationSubring K)) := by
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Omega := selectedResidueField A
  let F := localAbstractFixedResidueIntermediateField K H
  letI : Algebra k F := F.algebra
  letI : FiniteDimensional k F :=
    localAbstractFixedResidueIntermediateField_finiteDimensional K H
  letI : Finite F := Module.finite_of_finite k
  letI : Fintype F := Fintype.ofFinite F
  letI : IsGalois k F := by
    obtain ⟨p, hp⟩ := CharP.exists k
    let : CharP k p := hp
    let : CharP F p :=
      charP_of_injective_algebraMap (R := k) (A := F)
        (algebraMap k F).injective p
    exact IsGalois.of_separable_splitting_field
      (galois_poly_separable p (Fintype.card F)
        (let ⟨n, _, hn⟩ := FiniteField.card F p
        hn.symm ▸ dvd_pow_self p n.ne_zero))
  exact { toIntermediateField := F }

theorem localResidueDatum_residueDegree_eq_selectedResidueFinrank
    (H : FiniteAbstractField (Gal(SeparableClosure K / K))) :
    (H.residueDegree (localResidueDatum K) : ℕ) =
      Module.finrank
        (decompositionResidueField K (localSeparableValuationSubring K))
        (localAbstractFixedResidueIntermediateField K H.field) := by
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Omega := selectedResidueField A
  let rho := (localSeparableResidueAlgAction K).toMonoidHom
  let R := localAbstractFixedResidueIntermediateField K H.field
  let : Algebra k R := R.algebra
  let : FiniteDimensional k R :=
    localAbstractFixedResidueIntermediateField_finiteDimensional K H.field
  let F := localAbstractFixedResidueFiniteGaloisIntermediateField K H.field
  let HR := H.toFiniteResidueAbstractField (localResidueDatum K)
  let : Finite ((localResidueDatum K).residueQuotient H.field) :=
    HR.finiteResidueQuotient
  have himage : H.field.toSubgroup.map rho =
      F.toIntermediateField.fixingSubgroup := by
    change H.field.toSubgroup.map
        (localSeparableResidueAlgAction K).toMonoidHom =
      (localAbstractFixedResidueIntermediateField K H.field).fixingSubgroup
    exact localAbstractFixedResidueAction_map_eq_fixingSubgroup K H.field
  have hindex :
      ((localResidueDatum K).fieldImage HR.field).index =
        Module.finrank k R := by
    rw [(localResidueDatum K).fieldImage_eq_map]
    change
      (H.field.toSubgroup.map
        ((residueAbsoluteDegreeIn k Omega).toMonoidHom.comp rho)).index =
          Module.finrank k R
    exact residueDegreeImage_index_eq_finrank_of_map_eq_fixingSubgroup
      k Omega rho H.field.toSubgroup F himage
  let : ((localResidueDatum K).fieldImage HR.field).IsFiniteRelIndex
      (⊤ : Subgroup ZHatMul) :=
    ⟨by
      rw [Subgroup.relIndex_top_right, hindex]
      let : Module.IsTorsionFree k R :=
        (Module.isTorsionFree_iff_algebraMap_injective (R := k) (A := R)).mpr
          (algebraMap k R).injective
      exact (Module.finrank_pos (R := k) (M := R)).ne'⟩
  apply Nat.cast_injective (R := Cardinal)
  change ((H.residueDegree (localResidueDatum K) : ℕ) : Cardinal) =
    (Module.finrank k R : Cardinal)
  rw [show H.residueDegree (localResidueDatum K) = HR.residueDegree from rfl,
    ← HR.residueDegreeCardinal_eq_coe,
    DegreeData.residueDegreeCardinal,
    relativeIndexCardinal_eq_index_of_finite
      (show (localResidueDatum K).fieldImage HR.field ≤
        (⊤ : Subgroup ZHatMul) from le_top)]
  norm_cast
  simpa only [Subgroup.relIndex_top_right] using hindex

theorem localResidueDatum_normalizedDegree_eq_residueAbsoluteDegreeIn
    (H : FiniteAbstractField (Gal(SeparableClosure K / K)))
    (sigma : H.field.toSubgroup) :
    let F := localAbstractFixedResidueIntermediateField K H.field
    letI : Algebra
        (decompositionResidueField K (localSeparableValuationSubring K))
        F := F.algebra
    letI : Module
        (decompositionResidueField K (localSeparableValuationSubring K))
        F := Algebra.toModule
    letI : FiniteDimensional
        (decompositionResidueField K (localSeparableValuationSubring K))
        F :=
      localAbstractFixedResidueIntermediateField_finiteDimensional K H.field
    letI : Finite F := Module.finite_of_finite
      (decompositionResidueField K (localSeparableValuationSubring K))
    letI : Fintype F := Fintype.ofFinite F
    (localResidueDatum K).normalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K)) sigma =
      residueAbsoluteDegreeIn F
        (selectedResidueField (localSeparableValuationSubring K))
        (localAbstractFixedResidueActionOverIntermediateField
          K H.field sigma) := by
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Omega := selectedResidueField A
  let F := localAbstractFixedResidueIntermediateField K H.field
  let : Algebra k F := F.algebra
  let : FiniteDimensional k F :=
    localAbstractFixedResidueIntermediateField_finiteDimensional K H.field
  let : Finite F := Module.finite_of_finite k
  let : Fintype F := Fintype.ofFinite F
  let HF := H.toFiniteResidueAbstractField (localResidueDatum K)
  let tau : Omega ≃ₐ[F] Omega :=
    localAbstractFixedResidueActionOverIntermediateField K H.field sigma
  have htau :
      tau.restrictScalars k =
        localSeparableResidueAlgAction K sigma.1 := by
    apply AlgEquiv.ext
    intro x
    rfl
  have hbase :=
    residueAbsoluteDegreeIn_restrictScalars k Omega F tau
  rw [htau] at hbase
  have hdegree :
      (HF.residueDegree : ℕ) =
        Module.finrank k F :=
    localResidueDatum_residueDegree_eq_selectedResidueFinrank K H
  apply Multiplicative.ext
  apply zHatMulNat_injective
    HF.residueDegree.property
  change
    (HF.residueDegree : ℕ) •
        ((localResidueDatum K).normalizedDegree HF sigma).toAdd =
      (HF.residueDegree : ℕ) •
        (residueAbsoluteDegreeIn F Omega tau).toAdd
  rw [(localResidueDatum K).residueDegree_nsmul_normalizedDegree HF,
    hdegree]
  change
    (residueAbsoluteDegreeIn k Omega
      (localSeparableResidueAlgAction K sigma.1)).toAdd =
        Module.finrank k F •
          (residueAbsoluteDegreeIn F Omega tau).toAdd
  exact congrArg Multiplicative.toAdd hbase

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.HenselianValuationBase
section
namespace LocalClassFieldTheory
open RamificationTheory KummerTheory

open LocalFieldTheory

open ClassFormation

noncomputable section

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

abbrev henselianGaloisGroup := Gal(SeparableClosure K / K)

abbrev henselianUnitRepresentation : Rep ℤ (henselianGaloisGroup K) :=
  galoisAmbientUnitsRep K (SeparableClosure K)

def baseFieldUnitsEquiv :
    Additive Kˣ ≃+ ambientFixedAddSubgroup (henselianUnitRepresentation K) (baseField (henselianGaloisGroup K)) :=
  (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).trans
    (AddEquiv.addSubgroupCongr
      (congrArg (ambientFixedAddSubgroup (henselianUnitRepresentation K))
        (closedFixingSubgroup_bot_eq_baseField K (SeparableClosure K))))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

@[simp]
theorem baseFieldUnitsEquiv_val (x : Kˣ) :
    ((Additive.toMul
      ((baseFieldUnitsEquiv K (Additive.ofMul x)).1 :
        Additive (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) :
      SeparableClosure K) = algebraMap K (SeparableClosure K) (x : K) := by
  change
    ((Additive.toMul
      ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x)).1 :
        Additive (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) :
      SeparableClosure K) = algebraMap K (SeparableClosure K) (x : K)
  exact baseUnitsEquivGaloisAmbientFixed_val K (SeparableClosure K) x

def localBaseValuation :
    ambientFixedAddSubgroup (henselianUnitRepresentation K) (baseField (henselianGaloisGroup K)) →+ ZHat :=
  (Int.castRingHom ZHat).toAddMonoidHom.comp
    ((LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K).comp
      (baseFieldUnitsEquiv K).symm.toAddMonoidHom)

@[simp]
theorem localBaseValuation_baseFieldUnitsEquiv (x : Additive Kˣ) :
    localBaseValuation K (baseFieldUnitsEquiv K x) =
      Int.castRingHom ZHat
        (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K x) := by
  simp [localBaseValuation]

theorem localBaseValuation_range :
    (localBaseValuation K).range =
      (Int.castRingHom ZHat).toAddMonoidHom.range := by
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    exact ⟨IsNonarchimedeanLocalField.valuationMap K
      ((baseFieldUnitsEquiv K).symm x), rfl⟩
  · rintro z ⟨m, rfl⟩
    obtain ⟨x, hx⟩ :=
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_surjective K m
    refine ⟨baseFieldUnitsEquiv K x, ?_⟩
    rw [localBaseValuation_baseFieldUnitsEquiv, hx]
    rfl

theorem intToProCInteger_mem_localBaseValuation_range (m : ℤ) :
    Int.castRingHom ZHat m ∈
      (localBaseValuation K).range := by
  rw [localBaseValuation_range]
  exact ⟨m, rfl⟩

def localValueGroupReduction (n : ℕ) (hn : 0 < n) :
    (localBaseValuation K).range →+ ZMod n :=
  (zHatReduction n hn).toAddMonoidHom.comp
    (localBaseValuation K).range.subtype

theorem localValueGroupReduction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (localValueGroupReduction K n hn) := by
  intro a
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  let z : (localBaseValuation K).range :=
    ⟨Int.castRingHom ZHat m,
      intToProCInteger_mem_localBaseValuation_range K m⟩
  refine ⟨z, ?_⟩
  exact zHatReduction_int n hn m

theorem localValueGroupReduction_ker (n : ℕ) (hn : 0 < n) :
    (localValueGroupReduction K n hn).ker =
      nsmulWithin (localBaseValuation K).range n := by
  apply le_antisymm
  · intro z hz
    have hzInt : (z : ZHat) ∈
        (Int.castRingHom ZHat).toAddMonoidHom.range := by
      rw [← localBaseValuation_range K]
      exact z.property
    obtain ⟨m, hm⟩ := hzInt
    change Int.castRingHom ZHat m = (z : ZHat) at hm
    have hmod : (m : ZMod n) = 0 := by
      have hz0 : localValueGroupReduction K n hn z = 0 := hz
      change zHatReduction n hn (z : ZHat) = 0 at hz0
      rw [← hm, zHatReduction_int] at hz0
      exact hz0
    have hdiv : (n : ℤ) ∣ m := by
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
    obtain ⟨k, hk⟩ := hdiv
    let w : (localBaseValuation K).range :=
      ⟨Int.castRingHom ZHat k,
        intToProCInteger_mem_localBaseValuation_range K k⟩
    refine ⟨w, ?_⟩
    apply Subtype.ext
    change n • Int.castRingHom ZHat k = (z : ZHat)
    rw [← map_nsmul]
    have hnk : n • k = m := by
      simpa [nsmul_eq_mul] using hk.symm
    rw [hnk, hm]
  · rintro z ⟨w, rfl⟩
    change zHatReduction n hn (n • (w : ZHat)) = 0
    rw [map_nsmul]
    simp [nsmul_eq_mul]

def localValueGroupQuotientEquivZMod (n : ℕ) (hn : 0 < n) :
    ((localBaseValuation K).range ⧸
        nsmulWithin (localBaseValuation K).range n) ≃+ ZMod n :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (localValueGroupReduction_ker K n hn).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (localValueGroupReduction K n hn)
      (localValueGroupReduction_surjective K n hn))

theorem localCanonicalValueQuotientMap_bijective (n : ℕ) (hn : 0 < n) :
    Function.Bijective
      (canonicalValueQuotientMap (localBaseValuation K).range n hn) := by
  constructor
  · intro q₁ q₂
    refine Quotient.inductionOn' q₁ ?_
    intro z₁
    refine Quotient.inductionOn' q₂ ?_
    intro z₂ h
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [← localValueGroupReduction_ker K n hn]
    change localValueGroupReduction K n hn (z₁ - z₂) = 0
    rw [map_sub]
    change localValueGroupReduction K n hn z₁ =
      localValueGroupReduction K n hn z₂ at h
    rw [h, sub_self]
  · intro a
    obtain ⟨z, hz⟩ := localValueGroupReduction_surjective K n hn a
    refine ⟨QuotientAddGroup.mk'
      (nsmulWithin (localBaseValuation K).range n) z, ?_⟩
    exact hz

end
end LocalClassFieldTheory
end

