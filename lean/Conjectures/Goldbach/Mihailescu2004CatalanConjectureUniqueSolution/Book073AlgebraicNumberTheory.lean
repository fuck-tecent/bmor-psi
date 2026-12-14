import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book066LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book067LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book068AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book069LubinTate

-- ClassFieldTheory.AlgebraicNumberTheory.Idele.BaseChange
section
open scoped NumberField TensorProduct RestrictedProduct
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

def infinitePlaceBelow
    (W : InfinitePlace L) : InfinitePlace K :=
  W.comap (algebraMap K L)

omit [NumberField K] in

@[simp]
theorem infinitePlaceBelow_self
    (W : InfinitePlace K) :
    infinitePlaceBelow (K := K) W = W := by
  rw [infinitePlaceBelow,
    Algebra.algebraMap_self, InfinitePlace.comap_id]

section InfinitePlaceTower

variable {M : Type*}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]

omit [NumberField K] [NumberField L] [NumberField M]
    [FiniteDimensional K L] in

@[simp]
theorem infinitePlaceBelow_infinitePlaceBelow
    (W : InfinitePlace L) :
    infinitePlaceBelow (K := K)
        (infinitePlaceBelow (K := M) W) =
      infinitePlaceBelow (K := K) W := by
  rw [infinitePlaceBelow, infinitePlaceBelow, infinitePlaceBelow,
    ← InfinitePlace.comap_comp,
    IsScalarTower.algebraMap_eq K M L]

end InfinitePlaceTower

omit [NumberField K] in

@[simp]
theorem infinitePlaceCompletionMap_self_apply
    (W : InfinitePlace K)
    (x : W.Completion) :
    letI : W.1.LiesOver W.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1)
        (infinitePlaceBelow_self (K := K) W)⟩
    AbsoluteValue.Completion.map W.1 W.1 x = x := by
  let : W.1.LiesOver W.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1)
      (infinitePlaceBelow_self (K := K) W)⟩
  refine InfinitePlace.Completion.induction_on W x ?_ ?_
  · exact isClosed_eq
      (AbsoluteValue.Completion.continuous_map W.1 W.1)
      continuous_id
  · intro y
    change
      AbsoluteValue.Completion.map W.1 W.1 (y : W.Completion) =
        (y : W.Completion)
    rw [NumberField.LiesOver.completionMap_coe
      (v := W) (w := W) y]
    have hy :
        algebraMap (WithAbs W.1) (WithAbs W.1) y = y := by
      apply (WithAbs.equiv W.1).injective
      change
        algebraMap K K (WithAbs.equiv W.1 y) =
          WithAbs.equiv W.1 y
      rw [Algebra.algebraMap_self]
      rfl
    exact
      congrArg
        (fun z : WithAbs W.1 => (z : W.Completion)) hy

theorem infinitePlaceCompletionMap_comp_apply
    {M : Type*}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    (W : InfinitePlace L)
    (x :
      (infinitePlaceBelow
        (K := K) W).Completion) :
    let V :=
      infinitePlaceBelow (K := M) W
    let v :=
      infinitePlaceBelow (K := K) W
    letI : V.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1)
        (infinitePlaceBelow_infinitePlaceBelow
          (K := K) (M := M) (L := L) W)⟩
    letI : W.1.LiesOver V.1 := ⟨rfl⟩
    letI : W.1.LiesOver v.1 := ⟨rfl⟩
    AbsoluteValue.Completion.map V.1 W.1
        (AbsoluteValue.Completion.map v.1 V.1 x) =
      AbsoluteValue.Completion.map v.1 W.1 x := by
  dsimp only
  let V :=
    infinitePlaceBelow (K := M) W
  let v :=
    infinitePlaceBelow (K := K) W
  let : V.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1)
      (infinitePlaceBelow_infinitePlaceBelow
        (K := K) (M := M) (L := L) W)⟩
  let : W.1.LiesOver V.1 := ⟨rfl⟩
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  exact AbsoluteValue.Completion.map_map v.1 V.1 W.1 x

def infinitePlaceAboveToExtension
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    AbsoluteValueExtension w.1 L := by
  refine ⟨W.1.1, ?_⟩
  intro x
  have h :=
    congrArg (fun v : InfinitePlace K => v x) W.2
  exact h

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in

theorem
    infinitePlaceAboveToExtension_surjective_of_isGalois
    [IsGalois K L]
    (w : InfinitePlace K) :
    Function.Surjective
      (infinitePlaceAboveToExtension
        (K := K) (L := L) w) := by
  intro u
  obtain ⟨W₀, hW₀⟩ :=
    InfinitePlace.comap_surjective
      (k := K) (K := L) w
  let W₀' :
      {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = w} :=
    ⟨W₀, hW₀⟩
  let u₀ : AbsoluteValueExtension w.1 L :=
    infinitePlaceAboveToExtension
      (K := K) (L := L) w W₀'
  obtain ⟨σ, hσ⟩ :=
    absoluteValueConjugacy w.1 w.isNontrivial u₀ u
  let Wσ : InfinitePlace L :=
    W₀.comap σ.toRingEquiv.toRingHom
  have hWσ :
      infinitePlaceBelow (K := K) Wσ = w := by
    apply InfinitePlace.ext
    intro x
    change W₀ (σ (algebraMap K L x)) = w x
    rw [σ.commutes]
    exact congrArg (fun v : InfinitePlace K => v x) hW₀
  refine ⟨⟨Wσ, hWσ⟩, ?_⟩
  rw [hσ]
  apply Subtype.ext
  rfl

noncomputable def infinitePlaceAboveEquivExtension
    (w : InfinitePlace K) :
    {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w} ≃
      AbsoluteValueExtension w.1 L := by
  apply Equiv.ofBijective
    (infinitePlaceAboveToExtension
      (K := K) (L := L) w)
  constructor
  · intro W W' h
    have habs : W.1.1 = W'.1.1 :=
      congrArg
        (fun u : AbsoluteValueExtension w.1 L => u.1) h
    apply Subtype.ext
    apply Subtype.ext
    exact habs
  · intro u
    let M := finiteNormalClosure K L
    let e : L →ₐ[K] M :=
      finiteNormalClosureEmbedding K L
    let : Algebra L M :=
      e.toRingHom.toAlgebra
    let : IsScalarTower K L M :=
      IsScalarTower.of_algebraMap_eq'
        e.comp_algebraMap.symm
    let : FiniteDimensional L M :=
      FiniteDimensional.right K L M
    let hu : u.1.IsNontrivial :=
      u.isNontrivial w.isNontrivial
    let uOverL : AbsoluteValueExtension u.1 M :=
      pullbackAbsoluteValueExtension
        u.1 hu IsAlgClosed.lift
    let uM : AbsoluteValueExtension w.1 M :=
      { val := uOverL.1
        property := by
          intro x
          rw [IsScalarTower.algebraMap_apply K L M,
            uOverL.2, u.2] }
    obtain ⟨WM, hWM⟩ :=
      infinitePlaceAboveToExtension_surjective_of_isGalois
        (K := K) (L := M) w uM
    let WL : InfinitePlace L :=
      WM.1.comap (algebraMap L M)
    have hWL :
        infinitePlaceBelow (K := K) WL = w := by
      apply InfinitePlace.ext
      intro x
      change
        WM.1
            (algebraMap L M
              (algebraMap K L x)) =
          w x
      rw [← IsScalarTower.algebraMap_apply K L M]
      exact congrArg (fun v : InfinitePlace K => v x) WM.2
    refine ⟨⟨WL, hWL⟩, ?_⟩
    apply Subtype.ext
    ext x
    have hWMval :
        WM.1.1 = uM.1 :=
      congrArg Subtype.val hWM
    change
      WM.1.1 (algebraMap L M x) = u.1 x
    rw [hWMval]
    exact uOverL.2 x

@[simp]
theorem infinitePlaceAboveEquivExtension_apply_val
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    (infinitePlaceAboveEquivExtension
      (K := K) (L := L) w W).1 = W.1.1 :=
  rfl

noncomputable def infiniteCompletionProductReindexAbove
    (w : InfinitePlace K) :
    (∀ u : AbsoluteValueExtension w.1 L,
      u.1.Completionˣ) ≃*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.1.Completionˣ := by
  let e :=
    Equiv.piCongrLeft'
      (fun u : AbsoluteValueExtension w.1 L =>
        u.1.Completionˣ)
      (infinitePlaceAboveEquivExtension
        (K := K) (L := L) w).symm
  exact
    { e with
      map_mul' := by
        intro x y
        funext W
        rfl }

noncomputable def infiniteCompletionProductEquivAbove
    (w : InfinitePlace K) :
    (∀ u : AbsoluteValueExtension w.1 L,
      u.1.Completionˣ) ≃*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completionˣ :=
  (infiniteCompletionProductReindexAbove
    (K := K) (L := L) w).trans
    (MulEquiv.piCongrRight fun W =>
      Units.mapEquiv
        (InfinitePlace.Completion.equiv W.1).symm.toMulEquiv)

noncomputable def infinitePlaceTensorUnitsEquivAbove
    (w : InfinitePlace K) :
    (w.Completion ⊗[K] L)ˣ ≃*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completionˣ := by
  letI : ∀ u : AbsoluteValueExtension w.1 L,
      Algebra w.1.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra w.1 u.1 u.2
  exact
    (infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) w).trans
      ((localTensorUnitsEquivCompletionProduct
        (K := K) (L := L) w.1 w.isNontrivial).trans
        (infiniteCompletionProductEquivAbove
          (K := K) (L := L) w))

@[simp]
theorem infinitePlaceTensorUnitsEquivAbove_apply
    (w : InfinitePlace K)
    (z : (w.Completion ⊗[K] L)ˣ)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    infinitePlaceTensorUnitsEquivAbove
        (K := K) (L := L) w z W =
      Units.mapEquiv
          (InfinitePlace.Completion.equiv W.1).symm.toMulEquiv
        (localTensorUnitsEquivCompletionProduct
          w.1 w.isNontrivial
          (infinitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) w z)
        (infinitePlaceAboveEquivExtension
          (K := K) (L := L) w W)) :=
  rfl

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in

@[simp]
theorem infinitePlaceLocalTensorUnitsEquiv_infiniteLocalIdeleInclusion_coe
    (w : InfinitePlace K) (x : w.Completionˣ) :
    (infinitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) w
        (infiniteLocalIdeleInclusion
          (K := K) (L := L) w x) :
      LocalClassFieldTheory.LocalTensorAlgebra (L := L) w.1) =
      infinitePlaceCompletionAlgEquiv w
          (x : w.Completion) ⊗ₜ[K] (1 : L) := by
  rfl

theorem infinitePlaceTensorUnitsEquivAbove_localFieldIdeleInclusion
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w})
    (x : Lˣ) :
    infinitePlaceTensorUnitsEquivAbove
        (K := K) (L := L) w
        (infiniteLocalFieldIdeleInclusion
          (K := K) (L := L) w x) W =
      Units.map
        (algebraMap L W.1.Completion)
        x := by
  rw [infinitePlaceTensorUnitsEquivAbove_apply]
  apply Units.ext
  simp only [Units.coe_map]
  change
    (InfinitePlace.Completion.equiv W.1).symm
        (completionTensorDecomposition_left
          w.1 w.isNontrivial
          (1 ⊗ₜ[K] (x : L))
          (infinitePlaceAboveEquivExtension
            (K := K) (L := L) w W)) =
      algebraMap L W.1.Completion (x : L)
  rw [completionTensorDecomposition_left_tmul_apply]
  simp only [map_one, one_mul]
  apply InfinitePlace.Completion.ext
  rfl

noncomputable def infinitePlaceAbovePiMulEquiv :
    (∀ w : InfinitePlace K,
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completionˣ) ≃*
      ∀ W : InfinitePlace L, W.Completionˣ where
  toFun f W :=
    f (infinitePlaceBelow (K := K) W) ⟨W, rfl⟩
  invFun f w W := f W.1
  left_inv f := by
    funext w W
    rcases W with ⟨W, hW⟩
    subst w
    rfl
  right_inv f := by
    funext W
    rfl
  map_mul' f g := by
    funext W
    rfl

noncomputable def relativeInfiniteTensorPiMulEquiv :
    (∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ) ≃*
      ∀ W : InfinitePlace L, W.Completionˣ :=
  (MulEquiv.piCongrRight fun w =>
    infinitePlaceTensorUnitsEquivAbove
      (K := K) (L := L) w).trans
    (infinitePlaceAbovePiMulEquiv
      (K := K) (L := L))

@[simp]
theorem relativeInfiniteTensorPiMulEquiv_apply
    (f : ∀ w : InfinitePlace K, (w.Completion ⊗[K] L)ˣ)
    (W : InfinitePlace L) :
    relativeInfiniteTensorPiMulEquiv (K := K) (L := L) f W =
      infinitePlaceTensorUnitsEquivAbove
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (f (infinitePlaceBelow (K := K) W))
        ⟨W, rfl⟩ := rfl

noncomputable def relativeInfiniteIdeleMulEquiv :
    (∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ) ≃*
      InfiniteIdeleGroup L :=
  (relativeInfiniteTensorPiMulEquiv
    (K := K) (L := L)).trans
    ContinuousMulEquiv.piUnits.symm.toMulEquiv

@[simp]
theorem RelativeFiniteIdeleData.finite_mul
    (a b : RelativeFiniteIdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    (a * b).finite w = a.finite w * b.finite w := by
  change
    (relativeFiniteTensorPiMulEquiv
      (K := K) (L := L)).symm
        (relativeFiniteTensorPiMulEquiv
            (K := K) (L := L) a.finite *
          relativeFiniteTensorPiMulEquiv
            (K := K) (L := L) b.finite) w =
      a.finite w * b.finite w
  rw [← map_mul,
    (relativeFiniteTensorPiMulEquiv
      (K := K) (L := L)).symm_apply_apply]
  rfl

noncomputable def RelativeLocalIdeleData.toFiniteData
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    RelativeFiniteIdeleData (K := K) (L := L) where
  finite := a.finite
  eventually_integral := a.eventually_integral
  eventually_inverse_integral :=
    a.eventually_inverse_integral

@[simp]
theorem RelativeLocalIdeleData.toFiniteData_mul
    (a b : RelativeLocalIdeleData (K := K) (L := L)) :
    (a * b).toFiniteData =
      a.toFiniteData * b.toFiniteData := by
  apply RelativeFiniteIdeleData.ext
  funext w
  rw [RelativeFiniteIdeleData.finite_mul]
  change (a * b).finite w = a.finite w * b.finite w
  exact RelativeLocalIdeleData.finite_mul
    (K := K) (L := L) a b w

noncomputable def relativeLocalIdeleDataSplitMulEquiv :
    RelativeLocalIdeleData (K := K) (L := L) ≃*
      ((∀ w : InfinitePlace K,
          (w.Completion ⊗[K] L)ˣ) ×
        RelativeFiniteIdeleData (K := K) (L := L)) where
  toFun a :=
    ⟨a.infinite, a.toFiniteData⟩
  invFun a :=
    { infinite := a.1
      finite := a.2.finite
      eventually_integral := a.2.eventually_integral
      eventually_inverse_integral :=
        a.2.eventually_inverse_integral }
  left_inv a := by
    apply RelativeLocalIdeleData.ext <;> rfl
  right_inv a := by
    rcases a with ⟨a, b⟩
    rfl
  map_mul' a b := by
    apply Prod.ext
    · funext w
      exact RelativeLocalIdeleData.infinite_mul
        (K := K) (L := L) a b w
    · exact RelativeLocalIdeleData.toFiniteData_mul
        (K := K) (L := L) a b

noncomputable def relativeIdeleBaseChangeMulEquiv :
    RelativeIdeleGroup K L ≃* IdeleGroup L :=
  (relativeIdeleMulEquivLocalData
    (K := K) (L := L)).trans
    ((relativeLocalIdeleDataSplitMulEquiv
      (K := K) (L := L)).trans
      ((relativeInfiniteIdeleMulEquiv
        (K := K) (L := L)).prodCongr
        (relativeFiniteIdeleMulEquiv
          (K := K) (L := L))))

@[simp]
theorem relativeIdeleBaseChangeMulEquiv_infinite
    (z : RelativeIdeleGroup K L) :
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L) z).1 =
      relativeInfiniteIdeleMulEquiv
        (K := K) (L := L)
        (relativeIdeleToLocalData
          (K := K) (L := L) z).infinite :=
  rfl

@[simp]
theorem relativeIdeleBaseChangeMulEquiv_finite
    (z : RelativeIdeleGroup K L) :
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L) z).2 =
      relativeFiniteIdeleToFiniteIdele
        (K := K) (L := L)
        (relativeIdeleToLocalData
          (K := K) (L := L) z).toFiniteData :=
  rfl
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.LocalInduction.Action
section
open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section IntegralInduction

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (hvKna : IsNonarchimedean (vK : K → ℝ))
    (w : AbsoluteValueExtension vK L)

noncomputable abbrev decompositionGroupLocalizedIntegerUnitsAction :
    letI := LocalInductionInternal.extensionCompletionAlgebra vK w
    letI : SMul K w.1.Completion :=
      LocalInductionInternal.extensionCompletionSMul vK w
    letI := LocalInductionInternal.completionAlgebra vK w
    letI : Valued vK.Completion ℝ≥0 :=
      LocalInductionInternal.baseValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      LocalInductionInternal.baseValuativeRel vK hvKna
    letI : Valued (LocalizedCompletion vK w) ℝ≥0 :=
      LocalInductionInternal.localizedValued vK w hvKna
    letI : ValuativeRel (LocalizedCompletion vK w) :=
      LocalInductionInternal.localizedValuativeRel vK w hvKna
    letI : Algebra 𝒪[vK.Completion] (LocalizedCompletion vK w) :=
      LocalInductionInternal.integerAlgebra vK w hvKna
    letI := LocalInductionInternal.valuationHasExtension vK w hvKna
    letI := LocalInductionInternal.isIntegralClosure
      vK w hvK hvKna
    MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      𝒪[LocalizedCompletion vK w]ˣ := by
  letI := LocalInductionInternal.extensionCompletionAlgebra vK w
  letI : SMul K w.1.Completion :=
    LocalInductionInternal.extensionCompletionSMul vK w
  letI := LocalInductionInternal.completionAlgebra vK w
  letI : Valued vK.Completion ℝ≥0 :=
    LocalInductionInternal.baseValued vK hvKna
  letI : ValuativeRel vK.Completion :=
    LocalInductionInternal.baseValuativeRel vK hvKna
  letI : Valued (LocalizedCompletion vK w) ℝ≥0 :=
    LocalInductionInternal.localizedValued vK w hvKna
  letI : ValuativeRel (LocalizedCompletion vK w) :=
    LocalInductionInternal.localizedValuativeRel vK w hvKna
  letI : Algebra 𝒪[vK.Completion] (LocalizedCompletion vK w) :=
    LocalInductionInternal.integerAlgebra vK w hvKna
  letI := LocalInductionInternal.valuationHasExtension vK w hvKna
  letI := LocalInductionInternal.isIntegralClosure
    vK w hvK hvKna
  letI : MulDistribMulAction
      (Gal(LocalizedCompletion vK w / vK.Completion))
      𝒪[LocalizedCompletion vK w]ˣ :=
    galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
      vK.Completion (LocalizedCompletion vK w)
  exact
    MulDistribMulAction.compHom
      𝒪[LocalizedCompletion vK w]ˣ
      (decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w).toMonoidHom

end IntegralInduction
end
end


-- ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.ScalarCompatibility
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

theorem padicChangedUniformizerIntertwiner_endomorphism
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (padicCompletedMultiplicativeScalarEndomorphism p a)
        (padicChangedUniformizerIntertwiner p u) =
      PowerSeries.subst
        (padicChangedUniformizerIntertwiner p u)
        (padicCompletedChangedStandardScalarEndomorphism p u a) := by
  let H := padicChangedUniformizerIntertwiner p u
  let M := padicCompletedMultiplicativeScalarEndomorphism p a
  let S := padicCompletedChangedStandardScalarEndomorphism p u a
  let E := padicCompletedMultiplicativeSeries p
  let Ebar := padicCompletedChangedStandardSeries p u
  let Phi := PowerSeries.map WittVector.frobenius H
  let epsilon : padicCompletedUnramifiedWittRing p :=
    (padicChangedUniformizerLinearCoefficient p u :
      padicCompletedUnramifiedWittRing p)
  let alpha : padicCompletedUnramifiedWittRing p :=
    padicValuationSubringToCompletedUnramifiedWittRing p a
  let A := PowerSeries.subst M H
  let B := PowerSeries.subst H S
  have hHconstant : PowerSeries.constantCoeff H = 0 := by
    simpa only [H] using
      padicChangedUniformizerIntertwiner_constantCoeff p u
  have hHlinear :
      HasLinearTerm H (fun _ : Unit => epsilon) := by
    apply powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
      H epsilon hHconstant
    simpa only [H, epsilon] using
      padicChangedUniformizerIntertwiner_coeff_one p u
  have hMlinear :
      HasLinearTerm M (fun _ : Unit => alpha) := by
    simpa only [M, alpha] using
      padicCompletedMultiplicativeScalarEndomorphism_hasLinearTerm p a
  have hSlinear :
      HasLinearTerm S (fun _ : Unit => alpha) := by
    simpa only [S, alpha] using
      padicCompletedChangedStandardScalarEndomorphism_hasLinearTerm p u a
  have hHsubst : PowerSeries.HasSubst H :=
    hHlinear.hasSubst
  have hMsubst : PowerSeries.HasSubst M :=
    hMlinear.hasSubst
  have hSsubst : PowerSeries.HasSubst S :=
    hSlinear.hasSubst
  have hEsubst : PowerSeries.HasSubst E :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simpa only [E] using
        padicCompletedMultiplicativeSeries_constantCoeff p)
  have hEbarSubst : PowerSeries.HasSubst Ebar :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simpa only [Ebar] using
        padicCompletedChangedStandardSeries_constantCoeff p u)
  have hPhiSubst : PowerSeries.HasSubst Phi :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simpa only [Phi] using
        padicChangedUniformizerFrobenius_constantCoeff_eq_zero
          p H hHconstant)
  have hHfunctional :
      PowerSeries.subst H Ebar =
        PowerSeries.subst E Phi := by
    simpa only [H, Ebar, E, Phi,
      padicCompletedChangedStandardSeries,
      padicCompletedMultiplicativeSeries] using
      padicChangedUniformizerIntertwiner_functionalEquation p u
  have hMcommutes :
      PowerSeries.subst M E =
        PowerSeries.subst E M := by
    simpa only [M, E] using
      padicCompletedMultiplicativeScalarEndomorphism_commutes p a
  have hScommutes :
      PowerSeries.subst S Ebar =
        PowerSeries.subst Ebar S := by
    simpa only [S, Ebar] using
      padicCompletedChangedStandardScalarEndomorphism_commutes p u a
  have hmapA :
      PowerSeries.map WittVector.frobenius A =
        PowerSeries.subst M Phi := by
    simp only [A, Phi]
    change MvPowerSeries.map _ _ = _
    rw [PowerSeries.map_subst hMsubst]
    change
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) = _
    rw [padicCompletedMultiplicativeScalarEndomorphism_frobenius]
  have hmapB :
      PowerSeries.map WittVector.frobenius B =
        PowerSeries.subst Phi S := by
    simp only [B, Phi]
    change MvPowerSeries.map _ _ = _
    rw [PowerSeries.map_subst hHsubst]
    change
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) = _
    rw [padicCompletedChangedStandardScalarEndomorphism_frobenius]
  have hAfunctional :
      PowerSeries.subst A Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius A) := by
    calc
      PowerSeries.subst A Ebar =
          PowerSeries.subst M
            (PowerSeries.subst H Ebar) := by
        simpa only [A] using
          (PowerSeries.subst_comp_subst_apply
            hHsubst hMsubst Ebar).symm
      _ = PowerSeries.subst M
            (PowerSeries.subst E Phi) := by
        rw [hHfunctional]
      _ = PowerSeries.subst
            (PowerSeries.subst M E) Phi :=
        PowerSeries.subst_comp_subst_apply
          hEsubst hMsubst Phi
      _ = PowerSeries.subst
            (PowerSeries.subst E M) Phi := by
        rw [hMcommutes]
      _ = PowerSeries.subst E
            (PowerSeries.subst M Phi) :=
        (PowerSeries.subst_comp_subst_apply
          hMsubst hEsubst Phi).symm
      _ = PowerSeries.subst E
            (PowerSeries.map WittVector.frobenius A) := by
        rw [hmapA]
  have hBfunctional :
      PowerSeries.subst B Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius B) := by
    calc
      PowerSeries.subst B Ebar =
          PowerSeries.subst H
            (PowerSeries.subst S Ebar) := by
        simpa only [B] using
          (PowerSeries.subst_comp_subst_apply
            hSsubst hHsubst Ebar).symm
      _ = PowerSeries.subst H
            (PowerSeries.subst Ebar S) := by
        rw [hScommutes]
      _ = PowerSeries.subst
            (PowerSeries.subst H Ebar) S :=
        PowerSeries.subst_comp_subst_apply
          hEbarSubst hHsubst S
      _ = PowerSeries.subst
            (PowerSeries.subst E Phi) S := by
        rw [hHfunctional]
      _ = PowerSeries.subst E
            (PowerSeries.subst Phi S) :=
        (PowerSeries.subst_comp_subst_apply
          hPhiSubst hEsubst S).symm
      _ = PowerSeries.subst E
            (PowerSeries.map WittVector.frobenius B) := by
        rw [hmapB]
  have hAlinearRaw :=
    hHlinear.subst
      (G := fun _ : Unit => M)
      (M := fun _ : Unit => fun _ : Unit => alpha)
      (fun _ => hMlinear)
  have hAlinear :
      HasLinearTerm A
        (fun _ : Unit => epsilon * alpha) := by
    simpa [A, PowerSeries.subst_def] using hAlinearRaw
  have hBlinearRaw :=
    hSlinear.subst
      (G := fun _ : Unit => H)
      (M := fun _ : Unit => fun _ : Unit => epsilon)
      (fun _ => hHlinear)
  have hBlinear :
      HasLinearTerm B
        (fun _ : Unit => alpha * epsilon) := by
    simpa [B, PowerSeries.subst_def] using hBlinearRaw
  have hlinear :
      PowerSeries.coeff 1 A =
        PowerSeries.coeff 1 B := by
    calc
      PowerSeries.coeff 1 A =
          epsilon * alpha :=
        hAlinear.coeff_single ()
      _ = alpha * epsilon := mul_comm _ _
      _ = PowerSeries.coeff 1 B :=
        (hBlinear.coeff_single ()).symm
  exact
    padicChangedUniformizerIntertwiner_unique p u
      hAlinear.constantCoeff_eq_zero
      hBlinear.constantCoeff_eq_zero
      hlinear hAfunctional hBfunctional

theorem padicChangedUniformizerIntertwiner_frobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.map WittVector.frobenius
        (padicChangedUniformizerIntertwiner p u) =
      PowerSeries.subst
        (padicCompletedMultiplicativeScalarEndomorphism p
          (u : (padicLocalField p).valuationSubring))
        (padicChangedUniformizerIntertwiner p u) := by
  let H := padicChangedUniformizerIntertwiner p u
  let U :=
    padicCompletedMultiplicativeScalarEndomorphism p
      (u : (padicLocalField p).valuationSubring)
  let E := padicCompletedMultiplicativeSeries p
  let Ebar := padicCompletedChangedStandardSeries p u
  let Phi := PowerSeries.map WittVector.frobenius H
  let Phi2 := PowerSeries.map WittVector.frobenius Phi
  let epsilon : padicCompletedUnramifiedWittRing p :=
    (padicChangedUniformizerLinearCoefficient p u :
      padicCompletedUnramifiedWittRing p)
  let alpha : padicCompletedUnramifiedWittRing p :=
    (padicValuationUnitToCompletedUnramifiedWittUnit p u :
      padicCompletedUnramifiedWittRing p)
  let A := PowerSeries.subst U H
  have hHconstant : PowerSeries.constantCoeff H = 0 := by
    simpa only [H] using
      padicChangedUniformizerIntertwiner_constantCoeff p u
  have hHlinear :
      HasLinearTerm H (fun _ : Unit => epsilon) := by
    apply powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
      H epsilon hHconstant
    simpa only [H, epsilon] using
      padicChangedUniformizerIntertwiner_coeff_one p u
  have hUlinear :
      HasLinearTerm U (fun _ : Unit => alpha) := by
    have h :=
      padicCompletedMultiplicativeScalarEndomorphism_hasLinearTerm p
        (u : (padicLocalField p).valuationSubring)
    change HasLinearTerm U
      (fun _ : Unit =>
        padicValuationSubringToCompletedUnramifiedWittRing p
          (u : (padicLocalField p).valuationSubring))
    simpa only [U] using h
  have hHsubst : PowerSeries.HasSubst H :=
    hHlinear.hasSubst
  have hUsubst : PowerSeries.HasSubst U :=
    hUlinear.hasSubst
  have hEsubst : PowerSeries.HasSubst E :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simpa only [E] using
        padicCompletedMultiplicativeSeries_constantCoeff p)
  have hHfunctional :
      PowerSeries.subst H Ebar =
        PowerSeries.subst E Phi := by
    simpa only [H, Ebar, E, Phi,
      padicCompletedChangedStandardSeries,
      padicCompletedMultiplicativeSeries] using
      padicChangedUniformizerIntertwiner_functionalEquation p u
  have hUcommutes :
      PowerSeries.subst U E =
        PowerSeries.subst E U := by
    simpa only [U, E] using
      padicCompletedMultiplicativeScalarEndomorphism_commutes p
        (u : (padicLocalField p).valuationSubring)
  have hmapA :
      PowerSeries.map WittVector.frobenius A =
        PowerSeries.subst U Phi := by
    simp only [A, Phi]
    change MvPowerSeries.map _ _ = _
    rw [PowerSeries.map_subst hUsubst]
    change
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) = _
    rw [padicCompletedMultiplicativeScalarEndomorphism_frobenius]
  have hPhiFunctional :
      PowerSeries.subst Phi Ebar =
        PowerSeries.subst E Phi2 := by
    have h :=
      congrArg (PowerSeries.map WittVector.frobenius) hHfunctional
    change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
    rw [PowerSeries.map_subst hHsubst,
      PowerSeries.map_subst hEsubst] at h
    change
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) =
        PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
    rw [
      padicCompletedChangedStandardSeries_frobenius,
      padicCompletedMultiplicativeSeries_frobenius] at h
    simpa only [Phi, Phi2] using h
  have hAfunctional :
      PowerSeries.subst A Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius A) := by
    calc
      PowerSeries.subst A Ebar =
          PowerSeries.subst U
            (PowerSeries.subst H Ebar) := by
        simpa only [A] using
          (PowerSeries.subst_comp_subst_apply
            hHsubst hUsubst Ebar).symm
      _ = PowerSeries.subst U
            (PowerSeries.subst E Phi) := by
        rw [hHfunctional]
      _ = PowerSeries.subst
            (PowerSeries.subst U E) Phi :=
        PowerSeries.subst_comp_subst_apply
          hEsubst hUsubst Phi
      _ = PowerSeries.subst
            (PowerSeries.subst E U) Phi := by
        rw [hUcommutes]
      _ = PowerSeries.subst E
            (PowerSeries.subst U Phi) :=
        (PowerSeries.subst_comp_subst_apply
          hUsubst hEsubst Phi).symm
      _ = PowerSeries.subst E
            (PowerSeries.map WittVector.frobenius A) := by
        rw [hmapA]
  have hAlinearRaw :=
    hHlinear.subst
      (G := fun _ : Unit => U)
      (M := fun _ : Unit => fun _ : Unit => alpha)
      (fun _ => hUlinear)
  have hAlinear :
      HasLinearTerm A
        (fun _ : Unit => epsilon * alpha) := by
    simpa [A, PowerSeries.subst_def] using hAlinearRaw
  have hPhiConstant : PowerSeries.constantCoeff Phi = 0 := by
    simpa only [Phi] using
      padicChangedUniformizerFrobenius_constantCoeff_eq_zero
        p H hHconstant
  have hPhiLinear :
      PowerSeries.coeff 1 Phi = epsilon * alpha := by
    change
      WittVector.frobenius
          (PowerSeries.coeff 1 H) =
        epsilon * alpha
    rw [show PowerSeries.coeff 1 H = epsilon by
      simpa only [H, epsilon] using
        padicChangedUniformizerIntertwiner_coeff_one p u]
    simpa only [epsilon, alpha] using
      padicChangedUniformizerLinearCoefficient_frobenius p u
  have hPhiFunctional' :
      PowerSeries.subst Phi Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius Phi) := by
    simpa only [Phi2] using hPhiFunctional
  have hAfunctional' :
      PowerSeries.subst A Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius A) :=
    hAfunctional
  exact
    padicChangedUniformizerIntertwiner_unique p u
      hPhiConstant
      hAlinear.constantCoeff_eq_zero
      (hPhiLinear.trans (hAlinear.coeff_single ()).symm)
      hPhiFunctional' hAfunctional'

end LubinTate

end
end


-- GaloisCohomology.Kummer.Concrete.RadicalExtension
section
noncomputable section

namespace KummerTheory

section RadicalExtension

open Polynomial

variable {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]

def unitNthPowersSubgroup (K : Type*) [Field K] (n : ℕ+) : Subgroup Kˣ :=
  (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range

@[simp] theorem mem_unitNthPowersSubgroup_iff
    (n : ℕ+) {a : Kˣ} :
    a ∈ unitNthPowersSubgroup K n ↔ ∃ b : Kˣ, b ^ (n : ℕ) = a :=
  Iff.rfl

def KummerSubgroup (K : Type*) [Field K] (n : ℕ+) :=
  {Delta : Subgroup Kˣ // unitNthPowersSubgroup K n ≤ Delta}

def kummerRootSet (n : ℕ+) (Delta : Subgroup Kˣ) : Set Omega :=
  {beta | ∃ a : Delta,
    beta ^ (n : ℕ) = algebraMap K Omega (a.1 : K)}

def kummerRadicalExtension (n : ℕ+) (Delta : Subgroup Kˣ) :
    IntermediateField K Omega :=
  IntermediateField.adjoin K (kummerRootSet (K := K) (Omega := Omega) n Delta)

theorem exists_kummerRootSet
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) (Delta : Subgroup Kˣ) (a : Delta) :
    ∃ beta : Omega,
      beta ∈ kummerRootSet (K := K) (Omega := Omega) n Delta ∧
        beta ^ (n : ℕ) = algebraMap K Omega (a.1 : K) := by
  let aOmega : Omega := algebraMap K Omega (a.1 : K)
  have haOmega : aOmega ≠ 0 :=
    (map_ne_zero (algebraMap K Omega)).2 a.1.ne_zero
  have hnOmega : ((n : ℕ) : Omega) ≠ 0 := by
    rw [← map_natCast (algebraMap K Omega)]
    exact (map_ne_zero (algebraMap K Omega)).2 hn
  let : IsSepClosed Omega := IsSepClosure.sep_closed K
  obtain ⟨beta, hbeta⟩ := IsSepClosed.exists_root
    (X ^ (n : ℕ) - C aOmega)
    (by rw [degree_X_pow_sub_C n.pos]; exact_mod_cast n.ne_zero)
    (separable_X_pow_sub_C aOmega hnOmega haOmega)
  have hpow : beta ^ (n : ℕ) = aOmega := by
    apply sub_eq_zero.mp
    simpa [IsRoot.def, aOmega] using hbeta
  exact ⟨beta, ⟨a, hpow⟩, hpow⟩

theorem le_finiteKummerRadicalSubgroup_kummerRadicalExtension
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) (Delta : Subgroup Kˣ) :
    Delta ≤ finiteKummerRadicalSubgroup
      (K := K) (L := kummerRadicalExtension (K := K) (Omega := Omega) n Delta) n := by
  intro a ha
  let aDelta : Delta := ⟨a, ha⟩
  obtain ⟨beta, hbeta, hpow⟩ :=
    exists_kummerRootSet (K := K) (Omega := Omega) n hn Delta aDelta
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta
  let betaE : E :=
    ⟨beta, IntermediateField.subset_adjoin K
      (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩
  have hbetaE : betaE ≠ 0 := by
    intro hzero
    have hbeta_zero : beta = 0 := congrArg Subtype.val hzero
    have hmap_zero : algebraMap K Omega (a : K) = 0 := by
      rw [← hpow, hbeta_zero, zero_pow n.ne_zero]
    exact ((map_ne_zero (algebraMap K Omega)).2 a.ne_zero) hmap_zero
  refine ⟨Units.mk0 betaE hbetaE, ?_⟩
  apply Units.ext
  apply Subtype.ext
  exact hpow

theorem unitNthPowersSubgroup_le_constructedRadical
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) (Delta : KummerSubgroup K n) :
    unitNthPowersSubgroup K n ≤ finiteKummerRadicalSubgroup
      (K := K)
      (L := kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1) n :=
  Delta.2.trans
    (le_finiteKummerRadicalSubgroup_kummerRadicalExtension n hn Delta.1)

theorem kummerRootSet_ne_zero
    (n : ℕ+) (Delta : Subgroup Kˣ) {beta : Omega}
    (hbeta : beta ∈ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    beta ≠ 0 := by
  obtain ⟨a, ha⟩ := hbeta
  intro hzero
  have : algebraMap K Omega (a.1 : K) = 0 := by
    rw [← ha, hzero, zero_pow n.ne_zero]
  exact ((map_ne_zero (algebraMap K Omega)).2 a.1.ne_zero) this

theorem kummerRootSet_mapsTo
    (n : ℕ+) (Delta : Subgroup Kˣ) (sigma : Gal(Omega/K)) :
    Set.MapsTo sigma
      (kummerRootSet (K := K) (Omega := Omega) n Delta)
      (kummerRootSet (K := K) (Omega := Omega) n Delta) := by
  rintro beta ⟨a, hbeta⟩
  refine ⟨a, ?_⟩
  calc
    sigma beta ^ (n : ℕ) = sigma (beta ^ (n : ℕ)) :=
      (map_pow sigma beta (n : ℕ)).symm
    _ = sigma (algebraMap K Omega (a.1 : K)) := congrArg sigma hbeta
    _ = algebraMap K Omega (a.1 : K) := sigma.commutes (a.1 : K)

theorem kummerRootSet_image
    (n : ℕ+) (Delta : Subgroup Kˣ) (sigma : Gal(Omega/K)) :
    sigma '' kummerRootSet (K := K) (Omega := Omega) n Delta =
      kummerRootSet (K := K) (Omega := Omega) n Delta := by
  apply Set.Subset.antisymm
  · rintro _ ⟨beta, hbeta, rfl⟩
    exact kummerRootSet_mapsTo n Delta sigma hbeta
  · intro beta hbeta
    refine ⟨sigma.symm beta, kummerRootSet_mapsTo n Delta sigma.symm hbeta, ?_⟩
    exact sigma.apply_symm_apply beta

theorem kummerRadicalExtension_map
    (n : ℕ+) (Delta : Subgroup Kˣ) (sigma : Gal(Omega/K)) :
    (kummerRadicalExtension (K := K) (Omega := Omega) n Delta).map sigma =
      kummerRadicalExtension (K := K) (Omega := Omega) n Delta := by
  rw [kummerRadicalExtension, IntermediateField.adjoin_map]
  congr 1
  exact kummerRootSet_image n Delta sigma

theorem kummerRadicalExtension_normal
    [IsSepClosure K Omega]
    (n : ℕ+) (Delta : Subgroup Kˣ) :
    Normal K (kummerRadicalExtension (K := K) (Omega := Omega) n Delta) := by
  rw [IntermediateField.normal_iff_forall_map_eq']
  exact kummerRadicalExtension_map n Delta

theorem kummerRadicalExtension_isGalois
    [IsSepClosure K Omega]
    (n : ℕ+) (Delta : Subgroup Kˣ) :
    IsGalois K (kummerRadicalExtension (K := K) (Omega := Omega) n Delta) := by
  rw [isGalois_iff]
  exact ⟨inferInstance, kummerRadicalExtension_normal n Delta⟩

set_option synthInstance.maxHeartbeats 300000 in
theorem kummerRadicalExtension_generator_commute
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ)
    (sigma tau : Gal(kummerRadicalExtension (K := K) (Omega := Omega) n Delta/K))
    {beta : Omega}
    (hbeta : beta ∈ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    (sigma * tau)
        ⟨beta, IntermediateField.subset_adjoin K
          (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩ =
      (tau * sigma)
        ⟨beta, IntermediateField.subset_adjoin K
          (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩ := by
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta
  let betaE : E :=
    ⟨beta, IntermediateField.subset_adjoin K
      (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩
  let betaUnit : Eˣ := Units.mk0 betaE (by
    intro hzero
    apply kummerRootSet_ne_zero n Delta hbeta
    exact congrArg Subtype.val hzero)
  obtain ⟨a, ha⟩ := hbeta
  have hpow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K E).toMonoidHom a.1 := by
    apply Units.ext
    apply Subtype.ext
    exact ha
  have hpow_fixed : ∀ rho : Gal(E/K),
      rho • (betaUnit ^ (n : ℕ)) = betaUnit ^ (n : ℕ) := by
    intro rho
    rw [hpow]
    exact RadicalDatum.smul_algebraMap_unit (K := K) (L := E) rho a.1
  let hbase : NthRootsOfUnityInBase (K := K) (L := E) n :=
    nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := E) n hmu
  have hquot_pow (rho : Gal(E/K)) :
      rootQuotient (K := K) (L := E) betaUnit rho ^ (n : ℕ) = 1 :=
    rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := E) hpow_fixed rho
  have hquot_fixed (rho eta : Gal(E/K)) :
      eta • rootQuotient (K := K) (L := E) betaUnit rho =
        rootQuotient (K := K) (L := E) betaUnit rho :=
    nthRootsOfUnity_fixed (K := K) (L := E) n hbase eta _ (hquot_pow rho)
  have hquot_commute :
      rootQuotient (K := K) (L := E) betaUnit (sigma * tau) =
        rootQuotient (K := K) (L := E) betaUnit (tau * sigma) := by
    rw [rootQuotient_mul, rootQuotient_mul,
      hquot_fixed tau sigma, hquot_fixed sigma tau, mul_comm]
  have hunit_commute : (sigma * tau) • betaUnit = (tau * sigma) • betaUnit := by
    rw [← rootQuotient_mul_right (K := K) (L := E) betaUnit (sigma * tau),
      ← rootQuotient_mul_right (K := K) (L := E) betaUnit (tau * sigma),
      hquot_commute]
  exact congrArg Units.val hunit_commute

theorem kummerRadicalExtension_isMulCommutative
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ) :
    IsMulCommutative Gal(kummerRadicalExtension (K := K) (Omega := Omega) n Delta/K) := by
  refine ⟨⟨fun sigma tau => ?_⟩⟩
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext K
  intro beta hbeta
  exact kummerRadicalExtension_generator_commute n hmu Delta sigma tau hbeta

set_option synthInstance.maxHeartbeats 300000 in
theorem kummerRadicalExtension_generator_pow_eq_one
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ)
    (sigma : Gal(kummerRadicalExtension (K := K) (Omega := Omega) n Delta/K))
    {beta : Omega}
    (hbeta : beta ∈ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    (sigma ^ (n : ℕ))
        ⟨beta, IntermediateField.subset_adjoin K
          (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩ =
      ⟨beta, IntermediateField.subset_adjoin K
        (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩ := by
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta
  let betaE : E :=
    ⟨beta, IntermediateField.subset_adjoin K
      (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩
  let betaUnit : Eˣ := Units.mk0 betaE (by
    intro hzero
    apply kummerRootSet_ne_zero n Delta hbeta
    exact congrArg Subtype.val hzero)
  obtain ⟨a, ha⟩ := hbeta
  have hpow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K E).toMonoidHom a.1 := by
    apply Units.ext
    apply Subtype.ext
    exact ha
  have hpow_fixed : ∀ rho : Gal(E/K),
      rho • (betaUnit ^ (n : ℕ)) = betaUnit ^ (n : ℕ) := by
    intro rho
    rw [hpow]
    exact RadicalDatum.smul_algebraMap_unit (K := K) (L := E) rho a.1
  let hbase : NthRootsOfUnityInBase (K := K) (L := E) n :=
    nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := E) n hmu
  let q : Eˣ := rootQuotient (K := K) (L := E) betaUnit sigma
  have hq_pow : q ^ (n : ℕ) = 1 :=
    rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := E) hpow_fixed sigma
  have hq_fixed (rho : Gal(E/K)) : rho • q = q :=
    nthRootsOfUnity_fixed (K := K) (L := E) n hbase rho q hq_pow
  have hquot_pow : ∀ m : ℕ,
      rootQuotient (K := K) (L := E) betaUnit (sigma ^ m) = q ^ m := by
    intro m
    induction m with
    | zero => simp [q]
    | succ m ih =>
        rw [pow_succ, rootQuotient_mul, hq_fixed, ih]
        exact (pow_succ' q m).symm
  have hquot_one :
      rootQuotient (K := K) (L := E) betaUnit (sigma ^ (n : ℕ)) = 1 := by
    rw [hquot_pow, hq_pow]
  have hunit_fixed : (sigma ^ (n : ℕ)) • betaUnit = betaUnit :=
    (rootQuotient_eq_one_iff (K := K) (L := E) betaUnit
      (sigma ^ (n : ℕ))).1 hquot_one
  exact congrArg Units.val hunit_fixed

theorem kummerRadicalExtension_galois_pow_eq_one
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ)
    (sigma : Gal(kummerRadicalExtension (K := K) (Omega := Omega) n Delta/K)) :
    sigma ^ (n : ℕ) = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext K
  intro beta hbeta
  exact kummerRadicalExtension_generator_pow_eq_one n hmu Delta sigma hbeta

theorem kummerRadicalExtension_isAbelianGalois
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ) :
    IsAbelianGalois K
      (kummerRadicalExtension (K := K) (Omega := Omega) n Delta) where
  toIsGalois := kummerRadicalExtension_isGalois n Delta
  toIsMulCommutative := kummerRadicalExtension_isMulCommutative n hmu Delta

end RadicalExtension

end KummerTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.LocalInduction.Equiv
section
open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section IntegralInduction

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (hvKna : IsNonarchimedean (vK : K → ℝ))
    (w : AbsoluteValueExtension vK L)

noncomputable def completionProductIntegerUnitsEquivInducedModule :
    letI := LocalInductionInternal.extensionCompletionAlgebra vK w
    letI : SMul K w.1.Completion :=
      LocalInductionInternal.extensionCompletionSMul vK w
    letI := LocalInductionInternal.completionAlgebra vK w
    letI : Valued vK.Completion ℝ≥0 :=
      LocalInductionInternal.baseValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      LocalInductionInternal.baseValuativeRel vK hvKna
    letI : Valued (LocalizedCompletion vK w) ℝ≥0 :=
      LocalInductionInternal.localizedValued vK w hvKna
    letI : ValuativeRel (LocalizedCompletion vK w) :=
      LocalInductionInternal.localizedValuativeRel vK w hvKna
    letI := LocalInductionInternal.valuationHasExtension vK w hvKna
    letI := LocalInductionInternal.isIntegralClosure
      vK w hvK hvKna
    letI := decompositionGroupLocalizedIntegerUnitsAction
      (vK := vK) (hvK := hvK) (hvKna := hvKna) (w := w)
    (∀ w' : AbsoluteValueExtension vK L,
      (absoluteValueCompletionIntegers w'.1
        (absoluteValueExtension_isNonarchimedean
          vK hvKna w'))ˣ) ≃*
      CyclicCohomology.InducedModule
        (B := 𝒪[LocalizedCompletion vK w]ˣ)
        (absoluteValueDecompositionGroup K w.1) := by
  letI := LocalInductionInternal.extensionCompletionAlgebra vK w
  letI : SMul K w.1.Completion :=
    LocalInductionInternal.extensionCompletionSMul vK w
  letI := LocalInductionInternal.completionAlgebra vK w
  letI : Valued vK.Completion ℝ≥0 :=
    LocalInductionInternal.baseValued vK hvKna
  letI : ValuativeRel vK.Completion :=
    LocalInductionInternal.baseValuativeRel vK hvKna
  letI : Valued (LocalizedCompletion vK w) ℝ≥0 :=
    LocalInductionInternal.localizedValued vK w hvKna
  letI : ValuativeRel (LocalizedCompletion vK w) :=
    LocalInductionInternal.localizedValuativeRel vK w hvKna
  letI := LocalInductionInternal.valuationHasExtension vK w hvKna
  letI := LocalInductionInternal.isIntegralClosure
    vK w hvK hvKna
  letI := decompositionGroupLocalizedIntegerUnitsAction
    (vK := vK) (hvK := hvK) (hvKna := hvKna) (w := w)
  let reindex :=
    Equiv.piCongrLeft'
      (fun w' : AbsoluteValueExtension vK L =>
        (absoluteValueCompletionIntegers w'.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w'))ˣ)
      (rightCosetExtensionEquiv vK hvK w).symm
  let reindexMul :
      (∀ w' : AbsoluteValueExtension vK L,
        (absoluteValueCompletionIntegers w'.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w'))ˣ) ≃*
        (∀ q : InducedRightCosets
            (absoluteValueDecompositionGroup K w.1),
          (absoluteValueCompletionIntegers
            (rightCosetExtensionEquiv vK hvK w q).1
            (absoluteValueExtension_isNonarchimedean
              vK hvKna
              (rightCosetExtensionEquiv vK hvK w q)))ˣ) :=
    { reindex with
      map_mul' := by
        intro x y
        funext q
        rfl }
  exact
    reindexMul.trans
      ((MulEquiv.piCongrRight fun q :
          InducedRightCosets (absoluteValueDecompositionGroup K w.1) =>
        Units.mapEquiv
          (rightCosetCompletionIntegersRingEquivLocalized
            vK hvK w hvKna q).toMulEquiv).trans
        (inducedRightCosetCoordinates
          (absoluteValueDecompositionGroup K w.1)).symm)

end IntegralInduction
end
end


-- GaloisCohomology.Kummer.Concrete.FiniteSupport
section
noncomputable section

namespace KummerTheory

variable {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]

theorem exists_finset_kummerRootSet_of_mem_kummerRadicalExtension
    (n : ℕ+) (Delta : Subgroup Kˣ) {beta : Omega}
    (hbeta : beta ∈ kummerRadicalExtension (K := K) (Omega := Omega) n Delta) :
    ∃ T : Finset Omega,
      (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta ∧
      beta ∈ IntermediateField.adjoin K (T : Set Omega) := by
  exact IntermediateField.exists_finset_of_mem_adjoin hbeta

def chosenFiniteSupportCoefficient
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) : Delta :=
  Classical.choose (hT beta.property)

theorem chosenFiniteSupportCoefficient_pow
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) :
    (beta.1 : Omega) ^ (n : ℕ) =
      algebraMap K Omega ((chosenFiniteSupportCoefficient n Delta T hT beta).1 : K) :=
  Classical.choose_spec (hT beta.property)

def chosenFiniteSupportCoefficientSet
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    Finset Kˣ := by
  classical
  exact Finset.univ.image fun beta : T => (chosenFiniteSupportCoefficient n Delta T hT beta).1

def chosenFiniteSupportCoefficientSubgroup
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    Subgroup Kˣ :=
  Subgroup.closure
    (chosenFiniteSupportCoefficientSet (K := K) (Omega := Omega) n Delta T hT : Set Kˣ)

theorem chosenFiniteSupportCoefficient_mem_set
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) :
    (chosenFiniteSupportCoefficient n Delta T hT beta).1 ∈
      chosenFiniteSupportCoefficientSet (K := K) (Omega := Omega) n Delta T hT := by
  classical
  rw [chosenFiniteSupportCoefficientSet]
  apply Finset.mem_image.2
  exact ⟨beta, Finset.mem_univ beta, rfl⟩

theorem chosenFiniteSupportCoefficientSubgroup_le
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT ≤ Delta := by
  classical
  rw [chosenFiniteSupportCoefficientSubgroup, Subgroup.closure_le]
  intro a ha
  change a ∈ chosenFiniteSupportCoefficientSet (K := K) (Omega := Omega) n Delta T hT at ha
  rw [chosenFiniteSupportCoefficientSet] at ha
  obtain ⟨beta, _, rfl⟩ := Finset.mem_image.1 ha
  exact (chosenFiniteSupportCoefficient n Delta T hT beta).property

theorem chosenFiniteSupportCoefficient_mem_subgroup
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) :
    (chosenFiniteSupportCoefficient n Delta T hT beta).1 ∈
      chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT := by
  apply Subgroup.subset_closure
  exact chosenFiniteSupportCoefficient_mem_set n Delta T hT beta

theorem finiteSupportRoot_pow_from_coefficientSubgroup
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) :
    ∃ a : chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT,
      (beta.1 : Omega) ^ (n : ℕ) = algebraMap K Omega (a.1 : K) := by
  let a : chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT :=
    ⟨(chosenFiniteSupportCoefficient n Delta T hT beta).1,
      chosenFiniteSupportCoefficient_mem_subgroup n Delta T hT beta⟩
  refine ⟨a, ?_⟩
  exact chosenFiniteSupportCoefficient_pow n Delta T hT beta

theorem exists_finiteKummerSupport
    (n : ℕ+) (Delta : Subgroup Kˣ) {beta : Omega}
    (hbeta : beta ∈ kummerRadicalExtension (K := K) (Omega := Omega) n Delta) :
    ∃ (T : Finset Omega)
      (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta),
      beta ∈ IntermediateField.adjoin K (T : Set Omega) ∧
      chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT ≤ Delta ∧
      ∀ root : T,
        ∃ a : chosenFiniteSupportCoefficientSubgroup
            (K := K) (Omega := Omega) n Delta T hT,
          (root.1 : Omega) ^ (n : ℕ) = algebraMap K Omega (a.1 : K) := by
  obtain ⟨T, hT, hbetaT⟩ :=
    exists_finset_kummerRootSet_of_mem_kummerRadicalExtension n Delta hbeta
  refine ⟨T, hT, hbetaT, chosenFiniteSupportCoefficientSubgroup_le n Delta T hT, ?_⟩
  exact finiteSupportRoot_pow_from_coefficientSubgroup n Delta T hT

def admissibleFiniteSupportSubgroup
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    KummerSubgroup K n :=
  ⟨unitNthPowersSubgroup K n ⊔
      chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta.1 T hT,
    le_sup_left⟩

theorem admissibleFiniteSupportSubgroup_le
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 ≤ Delta.1 := by
  apply sup_le Delta.2
  exact chosenFiniteSupportCoefficientSubgroup_le n Delta.1 T hT

def finiteSupportNthPowersSubgroup
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    Subgroup (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 :=
  (unitNthPowersSubgroup K n).comap
    (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1.subtype

def FiniteSupportKummerQuotient
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :=
  (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 ⧸
    finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT

instance finiteSupportKummerQuotient_commGroupInstance
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    CommGroup (FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT) := by
  change CommGroup
    ((admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1 ⧸
      finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT)
  infer_instance

def finiteSupportKummerQuotientMulEquiv
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    FiniteSupportKummerQuotient (K := K) (Omega := Omega) n Delta T hT ≃*
      ((admissibleFiniteSupportSubgroup
          (K := K) (Omega := Omega) n Delta T hT).1 ⧸
        finiteSupportNthPowersSubgroup
          (K := K) (Omega := Omega) n Delta T hT) :=
  MulEquiv.refl _

def finiteSupportKummerQuotientMk
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    (admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1 →*
      FiniteSupportKummerQuotient
        (K := K) (Omega := Omega) n Delta T hT :=
  QuotientGroup.mk'
    (finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT)

@[simp]
theorem finiteSupportKummerQuotientMk_eq_one_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (a : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1) :
    finiteSupportKummerQuotientMk
        (K := K) (Omega := Omega) n Delta T hT a = 1 ↔
      a ∈ finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT := by
  change
    (QuotientGroup.mk'
      (finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT)) a = 1 ↔ _
  exact QuotientGroup.eq_one_iff a

@[simp]
theorem finiteSupportKummerQuotientMk_eq_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (a b : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1) :
    finiteSupportKummerQuotientMk
        (K := K) (Omega := Omega) n Delta T hT a =
      finiteSupportKummerQuotientMk
        (K := K) (Omega := Omega) n Delta T hT b ↔
      a / b ∈ finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT := by
  change
    (QuotientGroup.mk'
      (finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT)) a =
      (QuotientGroup.mk'
        (finiteSupportNthPowersSubgroup
          (K := K) (Omega := Omega) n Delta T hT)) b ↔ _
  exact QuotientGroup.eq_iff_div_mem

theorem finiteSupportKummerQuotientMk_surjective
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    Function.Surjective
      (finiteSupportKummerQuotientMk
        (K := K) (Omega := Omega) n Delta T hT) := by
  change Function.Surjective
    (QuotientGroup.mk'
      (finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT))
  exact QuotientGroup.mk'_surjective _

theorem finiteSupportKummerQuotient_inductionOn
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    {motive : FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT → Prop}
    (q : FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT)
    (mk : ∀ a, motive (finiteSupportKummerQuotientMk
      (K := K) (Omega := Omega) n Delta T hT a)) :
    motive q := by
  exact QuotientGroup.induction_on' q mk

def finiteSupportKummerQuotientLift {M : Type*} [Group M]
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (f : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 →* M)
    (hf : finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT ≤ MonoidHom.ker f) :
    FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT →* M :=
  (QuotientGroup.lift
    (finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT) f hf).comp
    (finiteSupportKummerQuotientMulEquiv
      (K := K) (Omega := Omega) n Delta T hT).toMonoidHom

@[simp]
theorem finiteSupportKummerQuotientLift_mk {M : Type*} [Group M]
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (f : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 →* M)
    (hf : finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT ≤ MonoidHom.ker f)
    (a : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1) :
    finiteSupportKummerQuotientLift
        (K := K) (Omega := Omega) n Delta T hT f hf
        (finiteSupportKummerQuotientMk
          (K := K) (Omega := Omega) n Delta T hT a) = f a :=
  rfl

theorem finiteSupportRoot_pow_from_admissibleSubgroup
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (root : T) :
    ∃ a : (admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1,
      (root.1 : Omega) ^ (n : ℕ) = algebraMap K Omega (a.1 : K) := by
  let coefficient := chosenFiniteSupportCoefficient n Delta.1 T hT root
  let a : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 :=
    ⟨coefficient.1, Subgroup.mem_sup_right
      (chosenFiniteSupportCoefficient_mem_subgroup n Delta.1 T hT root)⟩
  exact ⟨a, chosenFiniteSupportCoefficient_pow n Delta.1 T hT root⟩

def chosenFiniteSupportCoefficientToQuotient
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta.1 T hT →*
      FiniteSupportKummerQuotient (K := K) (Omega := Omega) n Delta T hT :=
  (finiteSupportKummerQuotientMk
    (K := K) (Omega := Omega) n Delta T hT).comp
    (Subgroup.inclusion le_sup_right)

theorem chosenFiniteSupportCoefficientToQuotient_surjective
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    Function.Surjective
      (chosenFiniteSupportCoefficientToQuotient
        (K := K) (Omega := Omega) n Delta T hT) := by
  intro q
  obtain ⟨x, rfl⟩ := finiteSupportKummerQuotientMk_surjective
    (K := K) (Omega := Omega) n Delta T hT q
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.1 x.property
  let zH : chosenFiniteSupportCoefficientSubgroup
      (K := K) (Omega := Omega) n Delta.1 T hT := ⟨z, hz⟩
  refine ⟨zH, ?_⟩
  change finiteSupportKummerQuotientMk
      (K := K) (Omega := Omega) n Delta T hT
        ⟨z, Subgroup.mem_sup_right hz⟩ =
    finiteSupportKummerQuotientMk
      (K := K) (Omega := Omega) n Delta T hT x
  symm
  apply (finiteSupportKummerQuotientMk_eq_iff
    (K := K) (Omega := Omega) n Delta T hT _ _).2
  change (x.1 / z) ∈ unitNthPowersSubgroup K n
  rw [← hyz]
  simpa using hy

theorem finiteSupportKummerQuotient_pow_eq_one
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (q : FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT) :
    q ^ (n : ℕ) = 1 := by
  refine finiteSupportKummerQuotient_inductionOn
    (K := K) (Omega := Omega)
    (motive := fun q => q ^ (n : ℕ) = 1)
    n Delta T hT q ?_
  intro x
  rw [← map_pow]
  apply (finiteSupportKummerQuotientMk_eq_one_iff
    (K := K) (Omega := Omega) n Delta T hT (x ^ (n : ℕ))).2
  change (x.1 ^ (n : ℕ)) ∈ unitNthPowersSubgroup K n
  exact ⟨x.1, rfl⟩

theorem finiteSupportKummerQuotient_finite
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    Finite (FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT) := by
  let H := chosenFiniteSupportCoefficientSubgroup
    (K := K) (Omega := Omega) n Delta.1 T hT
  let Q := FiniteSupportKummerQuotient
    (K := K) (Omega := Omega) n Delta T hT
  let : Group.FG H := by
    dsimp only [H, chosenFiniteSupportCoefficientSubgroup]
    exact Subgroup.isMulFG_iff_finite.mpr ⟨_, Finset.finite_toSet _, rfl⟩
  let : Group.FG Q :=
    Group.fg_of_surjective
      (chosenFiniteSupportCoefficientToQuotient_surjective
        (K := K) (Omega := Omega) n Delta T hT)
  apply CommGroup.finite_of_fg_isMulTorsion
  intro q
  apply isOfFinOrder_iff_pow_eq_one.2
  exact ⟨(n : ℕ), n.pos,
    finiteSupportKummerQuotient_pow_eq_one n Delta T hT q⟩

theorem exists_admissibleFiniteKummerSupport
    (n : ℕ+) (Delta : KummerSubgroup K n) {beta : Omega}
    (hbeta : beta ∈
      kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1) :
    ∃ (T : Finset Omega)
      (hT : (T : Set Omega) ⊆
        kummerRootSet (K := K) (Omega := Omega) n Delta.1),
      beta ∈ IntermediateField.adjoin K (T : Set Omega) ∧
      (admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1 ≤ Delta.1 ∧
      (∀ root : T,
        ∃ a : (admissibleFiniteSupportSubgroup
            (K := K) (Omega := Omega) n Delta T hT).1,
          (root.1 : Omega) ^ (n : ℕ) = algebraMap K Omega (a.1 : K)) ∧
      Finite (FiniteSupportKummerQuotient
        (K := K) (Omega := Omega) n Delta T hT) := by
  obtain ⟨T, hT, hbetaT⟩ :=
    exists_finset_kummerRootSet_of_mem_kummerRadicalExtension n Delta.1 hbeta
  refine ⟨T, hT, hbetaT,
    admissibleFiniteSupportSubgroup_le n Delta T hT, ?_,
    finiteSupportKummerQuotient_finite n Delta T hT⟩
  exact finiteSupportRoot_pow_from_admissibleSubgroup n Delta T hT

end KummerTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.LocalInduction.Inclusion
section
open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section IntegralInduction

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (hvKna : IsNonarchimedean (vK : K → ℝ))
    (w : AbsoluteValueExtension vK L)

noncomputable def inducedIntegerUnitsToLocalPlaceBlock :
    letI := LocalInductionInternal.extensionCompletionAlgebra vK w
    letI : SMul K w.1.Completion :=
      LocalInductionInternal.extensionCompletionSMul vK w
    letI := LocalInductionInternal.completionAlgebra vK w
    letI : Valued vK.Completion ℝ≥0 :=
      LocalInductionInternal.baseValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      LocalInductionInternal.baseValuativeRel vK hvKna
    letI : Valued (LocalizedCompletion vK w) ℝ≥0 :=
      LocalInductionInternal.localizedValued vK w hvKna
    letI : ValuativeRel (LocalizedCompletion vK w) :=
      LocalInductionInternal.localizedValuativeRel vK w hvKna
    letI : Algebra 𝒪[vK.Completion] (LocalizedCompletion vK w) :=
      LocalInductionInternal.integerAlgebra vK w hvKna
    letI := LocalInductionInternal.valuationHasExtension vK w hvKna
    letI := LocalInductionInternal.isIntegralClosure
      vK w hvK hvKna
    letI := decompositionGroupLocalizedIntegerUnitsAction
      (vK := vK) (hvK := hvK) (hvKna := hvKna) (w := w)
    CyclicCohomology.InducedModule
          (B := 𝒪[LocalizedCompletion vK w]ˣ)
          (absoluteValueDecompositionGroup K w.1) →*
      LocalPlaceBlock vK hvK w := by
  letI := LocalInductionInternal.extensionCompletionAlgebra vK w
  letI : SMul K w.1.Completion :=
    LocalInductionInternal.extensionCompletionSMul vK w
  letI := LocalInductionInternal.completionAlgebra vK w
  letI : Valued vK.Completion ℝ≥0 :=
    LocalInductionInternal.baseValued vK hvKna
  letI : ValuativeRel vK.Completion :=
    LocalInductionInternal.baseValuativeRel vK hvKna
  letI : Valued (LocalizedCompletion vK w) ℝ≥0 :=
    LocalInductionInternal.localizedValued vK w hvKna
  letI : ValuativeRel (LocalizedCompletion vK w) :=
    LocalInductionInternal.localizedValuativeRel vK w hvKna
  letI : Algebra 𝒪[vK.Completion] (LocalizedCompletion vK w) :=
    LocalInductionInternal.integerAlgebra vK w hvKna
  letI := LocalInductionInternal.valuationHasExtension vK w hvKna
  letI := LocalInductionInternal.isIntegralClosure
    vK w hvK hvKna
  letI := decompositionGroupLocalizedIntegerUnitsAction
    (vK := vK) (hvK := hvK) (hvKna := hvKna) (w := w)
  letI := decompositionGroupLocalUnitsAction vK hvK w
  refine
    { toFun := fun f =>
        ⟨fun g =>
            LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              (LocalizedCompletion vK w) (f.1 g),
          by
            intro h g
            change
              LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                    (LocalizedCompletion vK w) (f.1 (h.1 * g)) =
                h •
                  LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                    (LocalizedCompletion vK w) (f.1 g)
            rw [f.2 h g]
            let : MulDistribMulAction
                (Gal(LocalizedCompletion vK w / vK.Completion))
                𝒪[LocalizedCompletion vK w]ˣ :=
              galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
                vK.Completion (LocalizedCompletion vK w)
            let : MulDistribMulAction
                (Gal(LocalizedCompletion vK w / vK.Completion))
                (LocalizedCompletion vK w)ˣ :=
              galoisGroupFieldUnitsMulDistribMulAction
                vK.Completion (LocalizedCompletion vK w)
            exact
              integerUnitsToFieldUnits_galoisGroup_equivariant
                vK.Completion (LocalizedCompletion vK w)
                (decompositionGroupEquivAlgebraicLocalizationAut
                  vK hvK w h)
                (f.1 g)⟩
      map_one' := by
        apply Subtype.ext
        funext g
        rfl
      map_mul' := fun f₁ f₂ ↦ by
        apply Subtype.ext
        funext g
        rfl }

omit [NumberField K] [NumberField L] in

theorem inducedIntegerUnitsToLocalPlaceBlock_injective :
    letI := LocalInductionInternal.extensionCompletionAlgebra vK w
    letI : SMul K w.1.Completion :=
      LocalInductionInternal.extensionCompletionSMul vK w
    letI := LocalInductionInternal.completionAlgebra vK w
    letI : Valued vK.Completion ℝ≥0 :=
      LocalInductionInternal.baseValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      LocalInductionInternal.baseValuativeRel vK hvKna
    letI : Valued (LocalizedCompletion vK w) ℝ≥0 :=
      LocalInductionInternal.localizedValued vK w hvKna
    letI : ValuativeRel (LocalizedCompletion vK w) :=
      LocalInductionInternal.localizedValuativeRel vK w hvKna
    letI : Algebra 𝒪[vK.Completion] (LocalizedCompletion vK w) :=
      LocalInductionInternal.integerAlgebra vK w hvKna
    letI := LocalInductionInternal.valuationHasExtension vK w hvKna
    letI := LocalInductionInternal.isIntegralClosure
      vK w hvK hvKna
    letI := decompositionGroupLocalizedIntegerUnitsAction
      (vK := vK) (hvK := hvK) (hvKna := hvKna) (w := w)
    Function.Injective
      (inducedIntegerUnitsToLocalPlaceBlock
        (K := K) (L := L) vK hvK hvKna w) := by
  let := LocalInductionInternal.extensionCompletionAlgebra vK w
  let : SMul K w.1.Completion :=
    LocalInductionInternal.extensionCompletionSMul vK w
  let := LocalInductionInternal.completionAlgebra vK w
  let : Valued vK.Completion ℝ≥0 :=
    LocalInductionInternal.baseValued vK hvKna
  let : ValuativeRel vK.Completion :=
    LocalInductionInternal.baseValuativeRel vK hvKna
  let : Valued (LocalizedCompletion vK w) ℝ≥0 :=
    LocalInductionInternal.localizedValued vK w hvKna
  let : ValuativeRel (LocalizedCompletion vK w) :=
    LocalInductionInternal.localizedValuativeRel vK w hvKna
  let : Algebra 𝒪[vK.Completion] (LocalizedCompletion vK w) :=
    LocalInductionInternal.integerAlgebra vK w hvKna
  let := LocalInductionInternal.valuationHasExtension vK w hvKna
  let := LocalInductionInternal.isIntegralClosure
    vK w hvK hvKna
  let := decompositionGroupLocalizedIntegerUnitsAction
    (vK := vK) (hvK := hvK) (hvKna := hvKna) (w := w)
  intro f₁ f₂ h
  apply Subtype.ext
  funext g
  apply
    LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_injective
      (LocalizedCompletion vK w)
  exact congrArg
    (fun z : LocalPlaceBlock vK hvK w => z.1 g) h

end IntegralInduction
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ArchimedeanNormQuotient
section
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

noncomputable section

namespace LocalClassFieldTheory

universe u v w z

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open NumberField
open scoped Classical NumberField.LiesOver

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

def infinitePlaceAbsoluteValueExtension
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    AbsoluteValueExtension v.1 L :=
  ⟨w.1, fun x =>
    congrArg
      (fun q : InfinitePlace K => q.1 x) hw⟩

def absoluteCompletionRingEquivReal
    (v : InfinitePlace K) (hv : v.IsReal) :
    v.1.Completion ≃+* ℝ :=
  (InfinitePlace.Completion.equiv v).symm.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)

def absoluteCompletionRingEquivComplex
    (v : InfinitePlace K) (hv : v.IsComplex) :
    v.1.Completion ≃+* ℂ :=
  (InfinitePlace.Completion.equiv v).symm.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)

omit [NumberField K] [NumberField L] [FiniteDimensional K L]
    [IsGalois K L] in

theorem absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer
    (w : InfinitePlace L) :
    absoluteValueDecompositionGroup K w.1 =
      MulAction.stabilizer (L ≃ₐ[K] L) w := by
  ext σ
  constructor
  · intro hσ
    have hσi :
        σ⁻¹ ∈ absoluteValueDecompositionGroup K w.1 :=
      (absoluteValueDecompositionGroup K w.1).inv_mem hσ
    rw [mem_absoluteValueDecompositionGroup_iff_equivalent,
      LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv] at hσi
    rw [MulAction.mem_stabilizer_iff]
    apply
      (InfinitePlace.eq_iff_isEquiv
        (w := σ • w) (v := w)).2
    exact hσi
  · intro hσ
    rw [MulAction.mem_stabilizer_iff] at hσ
    have hσi :
        σ⁻¹ ∈ absoluteValueDecompositionGroup K w.1 := by
      rw [mem_absoluteValueDecompositionGroup_iff_equivalent,
        LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv]
      exact
        (InfinitePlace.eq_iff_isEquiv
          (w := σ • w) (v := w)).1 hσ
    simpa using
      (absoluteValueDecompositionGroup K w.1).inv_mem hσi

theorem normUnits_map_ringEquiv
    {K : Type u} {L : Type v} {K' : Type w} {L' : Type z}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L))
    (x : Lˣ) :
    Units.mapEquiv eK.toMulEquiv (normUnits K L x) =
      normUnits K' L'
        (Units.mapEquiv eL.toMulEquiv x) := by
  apply Units.ext
  change
    eK (Algebra.norm K (x : L)) =
      Algebra.norm K' (eL (x : L))
  rw [Algebra.norm_eq_of_equiv_equiv eK eL he]
  exact eK.apply_symm_apply _

theorem ringEquiv_compat_symm
    {K : Type u} {L : Type v} {K' : Type w} {L' : Type z}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    RingHom.comp (algebraMap K L) eK.symm =
      RingHom.comp eL.symm (algebraMap K' L') := by
  ext x
  apply eL.injective
  have hx := DFunLike.congr_fun he (eK.symm x)
  simpa using hx.symm

def normQuotientMapOfRingEquiv
    {K L K' L' : Type}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    NormQuotient K L →* NormQuotient K' L' :=
  normQuotientLift
    ((normClass K' L').comp
      (Units.mapEquiv eK.toMulEquiv).toMonoidHom)
    (by
      rintro x ⟨y, rfl⟩
      rw [MonoidHom.mem_ker]
      change
        normClass K' L'
          (Units.mapEquiv eK.toMulEquiv
            (normUnits K L y)) = 1
      rw [normUnits_map_ringEquiv eK eL he]
      exact mk_normUnits_eq_one K' L'
        (Units.mapEquiv eL.toMulEquiv y))

@[simp]
theorem normQuotientMapOfRingEquiv_normClass
    {K L K' L' : Type}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L))
    (x : Kˣ) :
    normQuotientMapOfRingEquiv eK eL he
        (normClass K L x) =
      normClass K' L'
        (Units.mapEquiv eK.toMulEquiv x) :=
  normQuotientLift_normClass _ _ x

def normQuotientEquivOfRingEquiv
    {K L K' L' : Type}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    NormQuotient K L ≃* NormQuotient K' L' where
  toFun := normQuotientMapOfRingEquiv eK eL he
  invFun :=
    normQuotientMapOfRingEquiv eK.symm eL.symm
      (ringEquiv_compat_symm eK eL he)
  left_inv q := by
    refine NormQuotient.inductionOn
      (motive := fun q =>
        normQuotientMapOfRingEquiv eK.symm eL.symm
            (ringEquiv_compat_symm eK eL he)
            (normQuotientMapOfRingEquiv eK eL he q) =
          q)
      q ?_
    intro x
    rw [normQuotientMapOfRingEquiv_normClass,
      normQuotientMapOfRingEquiv_normClass]
    congr 1
    exact (Units.mapEquiv eK.toMulEquiv).symm_apply_apply x
  right_inv q := by
    refine NormQuotient.inductionOn
      (motive := fun q =>
        normQuotientMapOfRingEquiv eK eL he
            (normQuotientMapOfRingEquiv eK.symm eL.symm
              (ringEquiv_compat_symm eK eL he) q) =
          q)
      q ?_
    intro x
    rw [normQuotientMapOfRingEquiv_normClass,
      normQuotientMapOfRingEquiv_normClass]
    congr 1
    exact (Units.mapEquiv eK.toMulEquiv).apply_symm_apply x
  map_mul' := fun x y =>
    map_mul (normQuotientMapOfRingEquiv eK eL he) x y

theorem herbrandH0_card_eq_one_of_group_card_eq_one
    {G A : Type*}
    [Group G] [Fintype G]
    [CommGroup A] [MulDistribMulAction G A]
    (hG : Nat.card G = 1) :
    Nat.card (HerbrandH0 G A) = 1 := by
  let : Subsingleton G :=
    (Nat.card_eq_one_iff_unique.mp hG).1
  let : Subsingleton (HerbrandH0 G A) :=
    herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
      (G := G) (A := A) (by
        intro a ha
        refine ⟨a, ?_⟩
        rw [tateNormHom_apply]
        unfold tateNorm
        classical
        have huniv : (Finset.univ : Finset G) = {1} := by
          ext g
          simp [Subsingleton.elim g 1]
        rw [huniv]
        simp)
  exact Nat.card_unique

def infiniteCompletionNormQuotientEquivRealComplex
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hv : v.IsReal) (hwc : w.IsComplex) :
    letI : w.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
    NormQuotient v.Completion w.Completion ≃*
      NormQuotient ℝ ℂ := by
  letI : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  letI :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding w)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      w hv
  exact
    normQuotientEquivOfRingEquiv
      (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
      (by ext; simp)

def localizedCompletionNormQuotientEquivAbsoluteCompletions
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.1
    letI : SMul K u.1.Completion := hL.toSMul
    letI : Algebra v.1.Completion u.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 u.1 u.2
    letI : Algebra v.1.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 w.1
        (infinitePlaceAbsoluteValueExtension v w hw).2
    NormQuotient v.1.Completion
        (LocalizedCompletion v.1 u) ≃*
      NormQuotient v.1.Completion w.1.Completion := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  letI hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  letI : SMul K u.1.Completion := hL.toSMul
  letI : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  letI : Algebra v.1.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 w.1
      (infinitePlaceAbsoluteValueExtension v w hw).2
  let eLAlg :
      LocalizedCompletion v.1 u ≃ₐ[v.1.Completion]
        w.1.Completion :=
    localizedCompletionEquivCompletion
      v.1 v.isNontrivial u
  let eL : LocalizedCompletion v.1 u ≃+* w.1.Completion :=
    eLAlg.toRingEquiv
  exact
    normQuotientEquivOfRingEquiv
      (RingEquiv.refl v.1.Completion) eL
      (by
        ext x
        exact eLAlg.commutes x)

def absoluteCompletionNormQuotientEquivRealComplex
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hv : v.IsReal) (hwc : w.IsComplex) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.1
    letI : SMul K u.1.Completion := hL.toSMul
    letI : Algebra v.1.Completion u.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 u.1 u.2
    letI : Algebra v.1.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 w.1
        (infinitePlaceAbsoluteValueExtension v w hw).2
    NormQuotient v.1.Completion w.1.Completion ≃*
      NormQuotient ℝ ℂ := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  letI hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  letI : SMul K u.1.Completion := hL.toSMul
  letI : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  letI : Algebra v.1.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 w.1
      (infinitePlaceAbsoluteValueExtension v w hw).2
  letI : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  have hEmbedding :
      w.embedding.comp (algebraMap K L) =
        v.embedding :=
    (InfinitePlace.LiesOver.embedding_liesOver_of_isReal
      w hv).over
  have hCompletionEmbedding : ∀ x : v.1.Completion,
      InfinitePlace.Completion.extensionEmbedding w
        (AbsoluteValue.completionMap v.1 w.1
          (infinitePlaceAbsoluteValueExtension v w hw).2 x) =
        InfinitePlace.Completion.extensionEmbedding v x := by
    intro x
    refine AbsoluteValue.Completion.induction_on x ?_ ?_
    · exact isClosed_eq
        ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
          (AbsoluteValue.completionMap_isometry v.1 w.1
            (infinitePlaceAbsoluteValueExtension v w hw).2).continuous)
        (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous
    · intro y
      have hy : (y : v.1.Completion) = algebraMap K v.1.Completion (WithAbs.equiv v.1 y) := by
        rw [AbsoluteValue.Completion.algebraMap_def]
        rfl
      rw [InfinitePlace.Completion.extensionEmbedding_coe v y, hy,
        AbsoluteValue.completionMap_coe v.1 w.1 (infinitePlaceAbsoluteValueExtension v w hw).2
          (WithAbs.equiv v.1 y),
        AbsoluteValue.toCompletion_apply w.1 (algebraMap K L (WithAbs.equiv v.1 y))]
      change InfinitePlace.Completion.extensionEmbedding w
        (((WithAbs.equiv w.1).symm (algebraMap K L (WithAbs.equiv v.1 y)) : WithAbs w.1) : w.1.Completion) =
          v.embedding (WithAbs.equiv v.1 y)
      rw [InfinitePlace.Completion.extensionEmbedding_coe, RingEquiv.apply_symm_apply]
      exact DFunLike.congr_fun hEmbedding (WithAbs.equiv v.1 y)
  exact
    normQuotientEquivOfRingEquiv
      (absoluteCompletionRingEquivReal v hv)
      (absoluteCompletionRingEquivComplex w hwc)
      (by
        ext x
        exact
          (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv
            ((InfinitePlace.Completion.equiv v).symm x)).trans
            (hCompletionEmbedding x).symm)

def realUnitsSign : ℝˣ →* ℤˣ :=
  Units.map
    ((SignType.castHom (α := ℤ)).comp
      (signHom (α := ℝ)))

@[simp]
theorem realUnitsSign_coe (x : ℝˣ) :
    ((realUnitsSign x : ℤˣ) : ℤ) =
      (SignType.sign (x : ℝ) : ℤ) :=
  rfl

theorem realUnitsSign_surjective :
    Function.Surjective realUnitsSign := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, by simp [realUnitsSign]⟩
  · exact ⟨-1, by
      apply Units.ext
      simp [realUnitsSign]⟩

@[simp]
theorem mem_realUnitsSign_ker_iff (x : ℝˣ) :
    x ∈ realUnitsSign.ker ↔ 0 < (x : ℝ) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have hxv := congrArg Units.val hx
    have hs : SignType.sign (x : ℝ) = 1 := by
      cases hsign : SignType.sign (x : ℝ) <;>
        simp [realUnitsSign_coe, hsign] at hxv ⊢
    exact sign_eq_one_iff.mp hs
  · intro hx
    apply Units.ext
    simp [realUnitsSign, sign_pos hx]

theorem realUnitsSign_continuous :
    Continuous realUnitsSign := by
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def, map_one]
  intro V hV
  have hposOpen :
      IsOpen {x : ℝˣ | 0 < (x : ℝ)} :=
    (isOpen_Ioi (a := (0:ℝ))).preimage
      (show Continuous (fun x : ℝˣ => (x : ℝ)) from Units.continuous_val)
  have hposOne :
      (1 : ℝˣ) ∈ {x : ℝˣ | 0 < (x : ℝ)} := by
    norm_num
  apply Filter.mem_of_superset (hposOpen.mem_nhds hposOne)
  intro x hx
  have hsign : realUnitsSign x = 1 :=
    MonoidHom.mem_ker.mp
      ((mem_realUnitsSign_ker_iff x).2 hx)
  change realUnitsSign x ∈ V
  rw [hsign]
  exact mem_of_mem_nhds hV

theorem realUnitsSign_ker_eq_complexNormSubgroup :
    realUnitsSign.ker = localNormSubgroup ℝ ℂ := by
  ext x
  rw [mem_realUnitsSign_ker_iff]
  change 0 < (x : ℝ) ↔
    ∃ u : ℂˣ, normUnits ℝ ℂ u = x
  constructor
  · intro hx
    let z : ℂ :=
      (Real.sqrt (x : ℝ) : ℝ)
    have hz : z ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr
        (ne_of_gt (Real.sqrt_pos.2 hx))
    let u : ℂˣ := Units.mk0 z hz
    refine ⟨u, ?_⟩
    apply Units.ext
    change Algebra.norm ℝ (u : ℂ) = (x : ℝ)
    rw [Algebra.norm_complex_apply]
    simpa [u, z, Complex.normSq_ofReal] using
      Real.mul_self_sqrt hx.le
  · rintro ⟨u, rfl⟩
    change 0 < Algebra.norm ℝ (u : ℂ)
    rw [Algebra.norm_complex_apply, Complex.normSq_pos]
    exact Units.ne_zero u

def realComplexNormQuotientEquivSign :
    NormQuotient ℝ ℂ ≃* ℤˣ :=
  normQuotientEquivOfSurjective
    realUnitsSign
    realUnitsSign_surjective
    realUnitsSign_ker_eq_complexNormSubgroup

noncomputable instance realComplexNormQuotientFinite :
    Finite (NormQuotient ℝ ℂ) :=
  Finite.of_equiv ℤˣ
    realComplexNormQuotientEquivSign.symm.toEquiv

theorem realComplexNormQuotient_card_eq_two :
    Nat.card (NormQuotient ℝ ℂ) = 2 := by
  rw [Nat.card_congr realComplexNormQuotientEquivSign.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

omit [NumberField L] in
omit [NumberField L] in

theorem infinitePlaceLocalHerbrandH0_card_eq_localDegree
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.1
    letI : SMul K u.1.Completion := hL.toSMul
    letI : Algebra v.1.Completion u.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 u.1 u.2
    letI := localizedCompletionGlobalAlgebra v.1 u
    letI := localizedCompletionIsScalarTower v.1 u
    letI : FiniteDimensional v.1.Completion
        (LocalizedCompletion v.1 u) :=
      localizedCompletionModuleFinite v.1 v.isNontrivial u
    letI : IsGalois v.1.Completion
        (LocalizedCompletion v.1 u) :=
      HilbertRamification.algebraicLocalization_isGalois v.1 u
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.1 v.isNontrivial u
    Nat.card
        (HerbrandH0
          (absoluteValueDecompositionGroup K w.1)
          (LocalizedCompletion v.1 u)ˣ) =
      if w.IsUnramified K then 1 else 2 := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion := hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let := localizedCompletionGlobalAlgebra v.1 u
  let := localizedCompletionIsScalarTower v.1 u
  let : FiniteDimensional v.1.Completion
      (LocalizedCompletion v.1 u) :=
    localizedCompletionModuleFinite v.1 v.isNontrivial u
  let : IsGalois v.1.Completion
      (LocalizedCompletion v.1 u) :=
    HilbertRamification.algebraicLocalization_isGalois v.1 u
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion v.1 u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.1 v.isNontrivial u
  by_cases hUnramified : w.IsUnramified K
  · rw [ite_eq_left hUnramified]
    apply herbrandH0_card_eq_one_of_group_card_eq_one
    rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
      InfinitePlace.card_stabilizer, ite_eq_left hUnramified]
  · rw [ite_eq_right hUnramified]
    have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eH0 :=
      localHerbrandH0EquivNormQuotient
        v.1 v.isNontrivial u
    let eCompletion :=
      localizedCompletionNormQuotientEquivAbsoluteCompletions
        v w hw
    let eRealComplex :=
      absoluteCompletionNormQuotientEquivRealComplex
        v w hw hvReal hwComplex
    calc
      Nat.card
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.1)
            (LocalizedCompletion v.1 u)ˣ) =
          Nat.card (NormQuotient ℝ ℂ) :=
        Nat.card_congr
          (eH0.trans
            (eCompletion.trans eRealComplex)).toEquiv
      _ = 2 := realComplexNormQuotient_card_eq_two

omit [NumberField L] in

theorem infinitePlaceLocalClassAxiom_cards
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.1
    letI : SMul K u.1.Completion := hL.toSMul
    letI : Algebra v.1.Completion u.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 u.1 u.2
    letI := localizedCompletionGlobalAlgebra v.1 u
    letI := localizedCompletionIsScalarTower v.1 u
    letI : FiniteDimensional v.1.Completion
        (LocalizedCompletion v.1 u) :=
      localizedCompletionModuleFinite v.1 v.isNontrivial u
    letI : IsGalois v.1.Completion
        (LocalizedCompletion v.1 u) :=
      HilbertRamification.algebraicLocalization_isGalois v.1 u
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.1 v.isNontrivial u
    Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K w.1)
          (LocalizedCompletion v.1 u)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K w.1)
            σ hgen)) = 1 ∧
      Nat.card
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.1)
            (LocalizedCompletion v.1 u)ˣ) =
        if w.IsUnramified K then 1 else 2 := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion := hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let := localizedCompletionGlobalAlgebra v.1 u
  let := localizedCompletionIsScalarTower v.1 u
  let : FiniteDimensional v.1.Completion
      (LocalizedCompletion v.1 u) :=
    localizedCompletionModuleFinite v.1 v.isNontrivial u
  let : IsGalois v.1.Completion
      (LocalizedCompletion v.1 u) :=
    HilbertRamification.algebraicLocalization_isGalois v.1 u
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion v.1 u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.1 v.isNontrivial u
  exact
    ⟨localHerbrandHMinusOne_card_eq_one_of_absoluteValue
        v.1 v.isNontrivial u σ hgen,
      infinitePlaceLocalHerbrandH0_card_eq_localDegree
        v w hw⟩

omit [NumberField L] in

theorem infinitePlaceLocalHerbrandH0Finite
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.1 v.isNontrivial u
    Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ) := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion := hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let := localizedCompletionGlobalAlgebra v.1 u
  let := localizedCompletionIsScalarTower v.1 u
  let : FiniteDimensional v.1.Completion
      (LocalizedCompletion v.1 u) :=
    localizedCompletionModuleFinite v.1 v.isNontrivial u
  let : IsGalois v.1.Completion
      (LocalizedCompletion v.1 u) :=
    HilbertRamification.algebraicLocalization_isGalois v.1 u
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion v.1 u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.1 v.isNontrivial u
  change
    Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ)
  by_cases hUnramified : w.IsUnramified K
  · have hGroup :
        Nat.card (absoluteValueDecompositionGroup K w.1) = 1 := by
      rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
        InfinitePlace.card_stabilizer, ite_eq_left hUnramified]
    let : Subsingleton (absoluteValueDecompositionGroup K w.1) :=
      (Nat.card_eq_one_iff_unique.mp hGroup).1
    let :
        Subsingleton
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.1)
            (LocalizedCompletion v.1 u)ˣ) :=
      herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
        (G := absoluteValueDecompositionGroup K w.1)
        (A := (LocalizedCompletion v.1 u)ˣ) (by
          intro a ha
          refine ⟨a, ?_⟩
          rw [tateNormHom_apply]
          unfold tateNorm
          classical
          have huniv :
              (Finset.univ :
                Finset (absoluteValueDecompositionGroup K w.1)) =
                {1} := by
            ext g
            simp [Subsingleton.elim g 1]
          rw [huniv]
          simp)
    exact
      Finite.of_injective
        (fun _ :
          HerbrandH0
            (absoluteValueDecompositionGroup K w.1)
            (LocalizedCompletion v.1 u)ˣ => false)
        (fun x y _ => Subsingleton.elim x y)
  · have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eH0 :=
      localHerbrandH0EquivNormQuotient
        v.1 v.isNontrivial u
    let eCompletion :=
      localizedCompletionNormQuotientEquivAbsoluteCompletions
        v w hw
    let eRealComplex :=
      absoluteCompletionNormQuotientEquivRealComplex
        v w hw hvReal hwComplex
    exact
      Finite.of_equiv
        (NormQuotient ℝ ℂ)
        (eH0.trans
          (eCompletion.trans eRealComplex)).symm.toEquiv

omit [NumberField K] [NumberField L] in

theorem infinitePlaceLocalHerbrandHMinusOneFinite
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.1 v.isNontrivial u
    Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.1)
          σ hgen)) := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion := hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let := localizedCompletionGlobalAlgebra v.1 u
  let := localizedCompletionIsScalarTower v.1 u
  let : FiniteDimensional v.1.Completion
      (LocalizedCompletion v.1 u) :=
    localizedCompletionModuleFinite v.1 v.isNontrivial u
  let : IsGalois v.1.Completion
      (LocalizedCompletion v.1 u) :=
    HilbertRamification.algebraicLocalization_isGalois v.1 u
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion v.1 u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.1 v.isNontrivial u
  change
    Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.1)
          σ hgen))
  let :
      Subsingleton
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K w.1)
          (LocalizedCompletion v.1 u)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K w.1)
            σ hgen)) :=
    localHerbrandHMinusOne_subsingleton
      v.1 v.isNontrivial u σ hgen
  exact
    Finite.of_injective
      (fun _ => false)
      (fun x y _ => Subsingleton.elim x y)

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Adele.FinitePlaceTensorBlock
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open LocalClassFieldTheory

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in

theorem finitePlaceLocalTensorAlgEquiv_conjugation
    (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z :
      LocalTensorAlgebra (L := L)
        (HeightOneSpectrum.adicAbv K v)) :
    finitePlaceLocalTensorAlgEquiv
        (K := K) (L := L) v
        (localTensorConjugation
          (K := K) (L := L)
          (HeightOneSpectrum.adicAbv K v) σ z) =
      scalarTensorConjugation
        (K := K) (L := L)
        (A := v.adicCompletion K) σ
        (finitePlaceLocalTensorAlgEquiv
          (K := K) (L := L) v z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp [hx, hy]

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in

theorem finitePlaceLocalTensorUnitsEquiv_smul
    (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z :
      (LocalTensorAlgebra (L := L)
        (HeightOneSpectrum.adicAbv K v))ˣ) :
    letI :=
      localTensorUnitsAction
        (K := K) (L := L)
        (HeightOneSpectrum.adicAbv K v)
    letI :=
      scalarTensorUnitsAction
        (K := K) (L := L)
        (A := v.adicCompletion K)
    finitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) v (σ • z) =
      σ • finitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) v z := by
  let :=
    localTensorUnitsAction
      (K := K) (L := L)
      (HeightOneSpectrum.adicAbv K v)
  let :=
    scalarTensorUnitsAction
      (K := K) (L := L)
      (A := v.adicCompletion K)
  apply Units.ext
  exact finitePlaceLocalTensorAlgEquiv_conjugation
    (K := K) (L := L) v σ
      (z :
        LocalTensorAlgebra (L := L)
          (HeightOneSpectrum.adicAbv K v))

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in

theorem finitePlaceLocalTensorUnitsEquiv_symm_smul
    (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    letI :=
      localTensorUnitsAction
        (K := K) (L := L)
        (HeightOneSpectrum.adicAbv K v)
    letI :=
      scalarTensorUnitsAction
        (K := K) (L := L)
        (A := v.adicCompletion K)
    (finitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) v).symm (σ • z) =
      σ •
        (finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v).symm z := by
  let :=
    localTensorUnitsAction
      (K := K) (L := L)
      (HeightOneSpectrum.adicAbv K v)
  let :=
    scalarTensorUnitsAction
      (K := K) (L := L)
      (A := v.adicCompletion K)
  apply
    (finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v).injective
  rw [MulEquiv.apply_symm_apply,
    finitePlaceLocalTensorUnitsEquiv_smul,
    MulEquiv.apply_symm_apply]

noncomputable def finitePlaceTensorUnitsEquivLocalPlaceBlock
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    letI :=
      decompositionGroupLocalUnitsAction
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v) w
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI :=
      AbsoluteValue.completionAlgebra
        (HeightOneSpectrum.adicAbv K v) w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v) L,
      Algebra
        (HeightOneSpectrum.adicAbv K v).Completion
        w'.1.Completion :=
      fun w' =>
        AbsoluteValue.completionAlgebra
          (HeightOneSpectrum.adicAbv K v)
          w'.1 w'.2
    (v.adicCompletion K ⊗[K] L)ˣ ≃*
      LocalPlaceBlock
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v) w :=
  (finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v).symm.trans
    (localTensorUnitsEquivLocalPlaceBlock
      (HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v) w)

section Equivariance

variable
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L)

local instance finitePlaceDecompositionGroupAction :
    MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (AlgebraicNumberTheory.Valuations.LocalizedCompletion
        (HeightOneSpectrum.adicAbv K v) w)ˣ :=
  decompositionGroupLocalUnitsAction
    (HeightOneSpectrum.adicAbv K v)
    (RayClass.adicAbv_isNontrivial v) w

local instance finitePlaceExtensionCompletionAlgebra :
    Algebra K w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := K) w.1

local instance finitePlaceExtensionCompletionSMul :
    SMul K w.1.Completion :=
  (finitePlaceExtensionCompletionAlgebra v w).toSMul

local instance finitePlaceLocalizedCompletionAlgebra :
    Algebra
      (HeightOneSpectrum.adicAbv K v).Completion
      w.1.Completion :=
  AbsoluteValue.completionAlgebra
    (HeightOneSpectrum.adicAbv K v) w.1 w.2

local instance finitePlaceAllCompletionAlgebra
    (w' : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    Algebra
      (HeightOneSpectrum.adicAbv K v).Completion
      w'.1.Completion :=
  AbsoluteValue.completionAlgebra
    (HeightOneSpectrum.adicAbv K v) w'.1 w'.2

local instance finitePlaceScalarTensorUnitsAction :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (v.adicCompletion K ⊗[K] L)ˣ :=
  scalarTensorUnitsAction
    (K := K) (L := L) (A := v.adicCompletion K)

local instance finitePlaceLocalTensorUnitsAction :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (LocalTensorAlgebra (L := L)
        (HeightOneSpectrum.adicAbv K v))ˣ :=
  localTensorUnitsAction
    (K := K) (L := L)
    (HeightOneSpectrum.adicAbv K v)

omit [NumberField L] in

theorem finitePlaceTensorUnitsEquivLocalPlaceBlock_smul
    (σ : L ≃ₐ[K] L)
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    finitePlaceTensorUnitsEquivLocalPlaceBlock
        (K := K) (L := L) v w (σ • z) =
      σ •
        finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) v w z := by
  have hsource :
      (finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v).symm (σ • z) =
        σ •
          (finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v).symm z :=
    finitePlaceLocalTensorUnitsEquiv_symm_smul
      (K := K) (L := L) v σ z
  calc
    finitePlaceTensorUnitsEquivLocalPlaceBlock
        (K := K) (L := L) v w (σ • z) =
      localTensorUnitsEquivLocalPlaceBlock
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v) w
        (σ •
          (finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v).symm z) :=
      congrArg
        (localTensorUnitsEquivLocalPlaceBlock
          (HeightOneSpectrum.adicAbv K v)
          (RayClass.adicAbv_isNontrivial v) w)
        hsource
    _ =
      σ •
        finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) v w z :=
      localTensorUnitsEquivLocalPlaceBlock_smul
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v) w σ
        ((finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v).symm z)

end Equivariance
end
end


-- GaloisCohomology.GroupTheory.Finite
section
noncomputable section

universe uG

section PrimePower

variable {G : Type uG} [Group G] [Finite G]

theorem exists_index_prime_supergroup_of_card_prime_power
    {p v : ℕ}
    (hp : p.Prime)
    (hv : 0 < v)
    (hGcard : Nat.card G = p ^ v)
    (D : Subgroup G)
    (hD : D ≠ ⊤) :
    ∃ P : Subgroup G, D ≤ P ∧ P.index = p := by
  let : Fact p.Prime := ⟨hp⟩
  have hGp : IsPGroup p G :=
    IsPGroup.of_card hGcard
  have hDp : IsPGroup p D :=
    hGp.to_subgroup D
  obtain ⟨m, hDcard⟩ :=
    IsPGroup.exists_card_eq hDp
  have hmv : m < v := by
    have hmle : m ≤ v := by
      apply
        (Nat.pow_le_pow_iff_right hp.one_lt).mp
      rw [← hDcard, ← hGcard]
      exact D.card_le_card_group
    have hmne : m ≠ v := by
      intro hmv
      apply hD
      apply
        (Subgroup.card_eq_iff_eq_top D).mp
      rw [hDcard, hmv, hGcard]
    exact lt_of_le_of_ne hmle hmne
  have hmPred : m ≤ v - 1 :=
    Nat.le_sub_one_of_lt hmv
  have hpowDvd :
      p ^ (v - 1) ∣ Nat.card G := by
    rw [hGcard]
    exact
      pow_dvd_pow p (Nat.sub_le v 1)
  obtain ⟨P, hPcard, hDP⟩ :=
    Sylow.exists_subgroup_card_pow_prime_ge
      p hpowDvd D hDcard hmPred
  refine ⟨P, hDP, ?_⟩
  have hmul :
      p ^ (v - 1) * P.index = p ^ v := by
    simpa [hPcard, hGcard] using
      P.card_mul_index
  have hvPred : v - 1 + 1 = v :=
    Nat.sub_add_cancel hv
  rw [← hvPred, pow_succ] at hmul
  exact
    Nat.mul_left_cancel (pow_pos hp.pos _) hmul

theorem cyclic_exists_normal_index_prime_supergroup
    [IsCyclic G]
    {p v : ℕ}
    (hp : p.Prime)
    (hv : 0 < v)
    (hGcard : Nat.card G = p ^ v)
    (D : Subgroup G)
    (hD : D ≠ ⊤) :
    ∃ P : Subgroup G,
      D ≤ P ∧
      P.index = p ∧
      P.Normal ∧
      Nat.card (G ⧸ P) = p := by
  obtain ⟨P, hDP, hPindex⟩ :=
    exists_index_prime_supergroup_of_card_prime_power
      hp hv hGcard D hD
  have hPnormal : P.Normal :=
    inferInstance
  refine
    ⟨P, hDP, hPindex, hPnormal, ?_⟩
  rw [← P.index_eq_card]
  exact hPindex

omit [Finite G] in

theorem subgroup_le_index_prime_subgroup_of_ne_top_cyclic_prime_power
    [IsCyclic G]
    {p exponent : ℕ}
    (hp : p.Prime)
    (hcard : Nat.card G = p ^ exponent)
    (P D : Subgroup G)
    (hPindex : P.index = p)
    (hD : D ≠ ⊤) :
    D ≤ P := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hgtop : Subgroup.zpowers g = ⊤ :=
    (Subgroup.eq_top_iff' (Subgroup.zpowers g)).2 hg
  obtain ⟨n, hn⟩ :=
    (Subgroup.le_zpowers_iff g D).1 (by
      rw [hgtop]
      exact le_top)
  have hgorder : orderOf g = p ^ exponent :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard
  have hngcd : n.gcd (orderOf g) ≠ 1 := by
    intro hngcd
    apply hD
    rw [hn]
    apply top_unique
    rw [← hgtop, Subgroup.zpowers_le]
    exact mem_zpowers_pow_iff.mpr hngcd
  have hpdiv : p ∣ n := by
    by_contra hpnot
    apply hngcd
    rw [hgorder]
    exact
      (((hp.coprime_iff_not_dvd).2 hpnot).symm.pow_right
        exponent).gcd_eq_one
  obtain ⟨k, rfl⟩ := hpdiv
  rw [hn]
  apply (Subgroup.zpowers_le).2
  have hpow := P.pow_index_mem (g ^ k)
  rw [hPindex] at hpow
  have heq : (g ^ k) ^ p = g ^ (p * k) := by
    simp only [← pow_mul, Nat.mul_comm]
  rw [← heq]
  exact hpow

end PrimePower

section PrimeOrder

variable (G : Type uG) [Group G] [Finite G] [Nontrivial G]

theorem exists_element_of_prime_order :
    ∃ (p : ℕ) (g : G),
      p.Prime ∧ orderOf g = p := by
  obtain ⟨p, hp, hpDvd⟩ :=
    Nat.exists_prime_and_dvd
      (ne_of_gt (Finite.one_lt_card :
        1 < Nat.card G))
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ :=
    exists_prime_orderOf_dvd_card'
      (G := G) p hpDvd
  exact ⟨p, g, hp, hg⟩

theorem exists_cyclic_subgroup_of_prime_card :
    ∃ (p : ℕ) (P : Subgroup G),
      p.Prime ∧ Nat.card P = p ∧ IsCyclic P := by
  obtain ⟨p, g, hp, hg⟩ :=
    exists_element_of_prime_order G
  refine
    ⟨p, Subgroup.zpowers g, hp, ?_, inferInstance⟩
  rw [Nat.card_zpowers, hg]

end PrimeOrder

section DoubleCosets

variable {G : Type uG} [Group G]

def doubleCosetRightProjection
    (H D : Subgroup G) :
    DoubleCoset.Quotient
        (H : Set G) (⊥ : Subgroup G) →
      DoubleCoset.Quotient (H : Set G) D :=
  Quotient.map' id fun a b hab ↦ by
    rw [DoubleCoset.rel_iff] at hab ⊢
    obtain ⟨h, hh, k, hk, hab⟩ := hab
    have hkOne : k = 1 :=
      Subgroup.mem_bot.mp hk
    subst k
    exact
      ⟨h, hh, 1, D.one_mem, by simpa using hab⟩

@[simp]
theorem doubleCosetRightProjection_mk
    (H D : Subgroup G)
    (g : G) :
    doubleCosetRightProjection H D
        (DoubleCoset.mk H (⊥ : Subgroup G) g) =
      DoubleCoset.mk H D g :=
  Quotient.map'_mk'' _ _ _

theorem doubleCosetRightProjection_surjective
    (H D : Subgroup G) :
    Function.Surjective
      (doubleCosetRightProjection H D) := by
  intro q
  refine
    ⟨DoubleCoset.mk H (⊥ : Subgroup G) q.out, ?_⟩
  rw [doubleCosetRightProjection_mk]
  exact DoubleCoset.out_eq' q

theorem rightSubgroup_le_normalCore_of_doubleCoset_projection_injective
    (H D : Subgroup G)
    (hinj : Function.Injective
      (doubleCosetRightProjection H D)) :
    D ≤ H.normalCore := by
  intro d hd g
  have hdouble :
      DoubleCoset.mk H D g =
        DoubleCoset.mk H D (g * d) := by
    rw [DoubleCoset.eq]
    exact
      ⟨1, H.one_mem, d, hd, by simp⟩
  have hleft :
      DoubleCoset.mk H (⊥ : Subgroup G) g =
        DoubleCoset.mk H (⊥ : Subgroup G)
          (g * d) := by
    apply hinj
    simpa only
      [doubleCosetRightProjection_mk]
      using hdouble
  rw [DoubleCoset.eq] at hleft
  obtain ⟨h, hh, k, hk, heq⟩ := hleft
  have hkOne : k = 1 :=
    Subgroup.mem_bot.mp hk
  subst k
  simp only [mul_one] at heq
  have hconj : g * d * g⁻¹ = h := by
    calc
      g * d * g⁻¹ =
          (g * d) * g⁻¹ := rfl
      _ = (h * g) * g⁻¹ := by
        rw [heq]
      _ = h := by simp
  rw [hconj]
  exact hh

theorem rightSubgroup_le_normalCore_of_doubleCoset_card_eq
    [Finite G]
    (H D : Subgroup G)
    (hcard :
      Nat.card
          (DoubleCoset.Quotient (H : Set G) D) =
        Nat.card
          (DoubleCoset.Quotient (H : Set G)
            (⊥ : Subgroup G))) :
    D ≤ H.normalCore := by
  let :
      Finite
        (DoubleCoset.Quotient (H : Set G)
          (⊥ : Subgroup G)) :=
    Finite.of_surjective
      (DoubleCoset.mk H (⊥ : Subgroup G))
      (by
        intro q
        exact
          ⟨q.out,
            DoubleCoset.out_eq' q⟩)
  have hbij :
      Function.Bijective
        (doubleCosetRightProjection H D) :=
    Function.Surjective.bijective_of_nat_card_le
      (doubleCosetRightProjection_surjective H D)
      hcard.symm.le
  exact
    rightSubgroup_le_normalCore_of_doubleCoset_projection_injective
      H D hbij.injective

theorem doubleCoset_card_eq_leftCoset_iff_of_normalCore_eq_bot
    [Finite G]
    (H D : Subgroup G)
    (hcore : H.normalCore = ⊥) :
    Nat.card
          (DoubleCoset.Quotient (H : Set G) D) =
        Nat.card
          (DoubleCoset.Quotient (H : Set G)
            (⊥ : Subgroup G)) ↔
      D = ⊥ := by
  constructor
  · intro hcard
    apply le_bot_iff.mp
    rw [← hcore]
    exact
      rightSubgroup_le_normalCore_of_doubleCoset_card_eq
        H D hcard
  · rintro rfl
    rfl

end DoubleCosets
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlace
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def finitePlaceDecompositionGroup
    (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup (L ≃ₐ[K] L) :=
  absoluteValueDecompositionGroup K
    (chosenFinitePlaceExtension (L := L) v).1

def FinitePlaceSplitsCompletely
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  finitePlaceDecompositionGroup
    (K := K) (L := L) v = ⊥

omit [FiniteDimensional K L] in

@[simp]
theorem mem_finitePlaceDecompositionGroup_iff
    (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L) :
    σ ∈ finitePlaceDecompositionGroup
        (K := K) (L := L) v ↔
      absoluteValueExtensionConjugate
          (NumberField.HeightOneSpectrum.adicAbv K v)
          (chosenFinitePlaceExtension (L := L) v) σ =
        chosenFinitePlaceExtension (L := L) v := by
  exact
    mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v)
      (chosenFinitePlaceExtension (L := L) v) σ

noncomputable def finitePlaceLocalDegree
    (v : HeightOneSpectrum (𝓞 K)) : ℕ := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    Module.finrank vK.Completion
      (LocalizedCompletion vK w)

theorem finitePlaceDecompositionGroup_card_eq_localDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card
        (finitePlaceDecompositionGroup
          (K := K) (L := L) v) =
      finitePlaceLocalDegree
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    localizedCompletionGlobalAlgebra vK w
  let :=
    localizedCompletionIsScalarTower vK w
  let E :=
    LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion E :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  calc
    Nat.card
        (finitePlaceDecompositionGroup
          (K := K) (L := L) v) =
        Nat.card
          (E ≃ₐ[vK.Completion] E) :=
      Nat.card_congr
        (decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK w).toEquiv
    _ = Module.finrank vK.Completion E :=
      IsGalois.card_aut_eq_finrank
        vK.Completion E
    _ = finitePlaceLocalDegree
        (K := K) (L := L) v := rfl

omit [FiniteDimensional K L] in

theorem finitePlaceSplitsCompletely_iff_card_eq_one
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      Nat.card
          (finitePlaceDecompositionGroup
            (K := K) (L := L) v) = 1 := by
  unfold FinitePlaceSplitsCompletely
  exact
    (finitePlaceDecompositionGroup
      (K := K) (L := L) v).eq_bot_iff_card

theorem finitePlaceSplitsCompletely_iff_localDegree_eq_one
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      finitePlaceLocalDegree
          (K := K) (L := L) v = 1 := by
  rw [finitePlaceSplitsCompletely_iff_card_eq_one,
    finitePlaceDecompositionGroup_card_eq_localDegree]

omit [FiniteDimensional K L] in

theorem finitePlace_not_splitsCompletely_iff_exists_nontrivial_stabilizer
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      ∃ σ : L ≃ₐ[K] L,
        absoluteValueExtensionConjugate
            (NumberField.HeightOneSpectrum.adicAbv K v)
            (chosenFinitePlaceExtension (L := L) v) σ =
          chosenFinitePlaceExtension (L := L) v ∧
        σ ≠ 1 := by
  constructor
  · intro hsplit
    have hne :
        finitePlaceDecompositionGroup
            (K := K) (L := L) v ≠ ⊥ :=
      hsplit
    obtain ⟨σ, hσ⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp hne
    refine
      ⟨σ.1,
        (mem_finitePlaceDecompositionGroup_iff
          (K := K) (L := L) v σ.1).mp σ.2,
        ?_⟩
    intro hσOne
    apply hσ
    apply Subtype.ext
    exact hσOne
  · rintro ⟨σ, hσ, hσOne⟩ hsplit
    have hmem :
        σ ∈ finitePlaceDecompositionGroup
          (K := K) (L := L) v :=
      (mem_finitePlaceDecompositionGroup_iff
        (K := K) (L := L) v σ).mpr hσ
    have hbot : σ ∈
        (⊥ : Subgroup (L ≃ₐ[K] L)) := by
      rw [← hsplit]
      exact hmem
    exact hσOne (Subgroup.mem_bot.mp hbot)

theorem finitePlace_not_splitsCompletely_iff_one_lt_card
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      1 < Nat.card
          (finitePlaceDecompositionGroup
            (K := K) (L := L) v) := by
  unfold FinitePlaceSplitsCompletely
  exact
    (finitePlaceDecompositionGroup
      (K := K) (L := L) v).one_lt_card_iff_ne_bot.symm

theorem finitePlace_not_splitsCompletely_iff_one_lt_localDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      1 < finitePlaceLocalDegree
          (K := K) (L := L) v := by
  rw [finitePlace_not_splitsCompletely_iff_one_lt_card,
    finitePlaceDecompositionGroup_card_eq_localDegree]

theorem finitePlace_not_splitsCompletely_of_decompositionGroup_eq_top
    (hdegree : 1 < Module.finrank K L)
    (v : HeightOneSpectrum (𝓞 K))
    (hfull :
      finitePlaceDecompositionGroup
          (K := K) (L := L) v = ⊤) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  intro hsplit
  have htopbot :
      (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ := by
    rw [← hfull]
    exact hsplit
  have hcard : Nat.card (L ≃ₐ[K] L) = 1 := by
    have h :=
      congrArg
        (fun H : Subgroup (L ≃ₐ[K] L) => Nat.card H)
        htopbot
    simpa using h
  rw [IsGalois.card_aut_eq_finrank] at hcard
  omega

section IntermediateField

variable {M : Type}
    [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]

omit [NumberField K] [FiniteDimensional K L] [IsGalois K L] in

theorem absoluteValueDecompositionGroup_eq_bot_over_intermediate
    (w : AbsoluteValue L ℝ)
    (hsplit :
      absoluteValueDecompositionGroup K w = ⊥) :
    absoluteValueDecompositionGroup M w = ⊥ := by
  apply
    ((absoluteValueDecompositionGroup M w).map_eq_bot_iff_of_injective
      (decompositionGroupRestriction_restrictAutomorphismScalars_injective
        (K := K) (M := M) (L := L))).mp
  rw [decompositionGroupRestriction_absoluteValueDecompositionGroup_range_eq_inf
      (K := K) (M := M) w]
  simp [hsplit]

end IntermediateField

section Quotient

noncomputable def finitePlaceDecompositionGroupInQuotient
    (v : HeightOneSpectrum (𝓞 K))
    (P : Subgroup (L ≃ₐ[K] L))
    [P.Normal] :
    Subgroup ((L ≃ₐ[K] L) ⧸ P) :=
  (finitePlaceDecompositionGroup
    (K := K) (L := L) v).map
      (QuotientGroup.mk' P)

omit [FiniteDimensional K L] in

theorem finitePlaceDecompositionGroupInQuotient_eq_bot_iff
    (v : HeightOneSpectrum (𝓞 K))
    (P : Subgroup (L ≃ₐ[K] L))
    [P.Normal] :
    finitePlaceDecompositionGroupInQuotient
        (K := K) (L := L) v P = ⊥ ↔
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≤ P := by
  rw [finitePlaceDecompositionGroupInQuotient,
    Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']

theorem finitePlace_exists_index_prime_quotient_of_decompositionGroup_ne_top
    [IsCyclic (L ≃ₐ[K] L)]
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hproper :
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≠ ⊤) :
    ∃ P : Subgroup (L ≃ₐ[K] L),
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≤ P ∧
      P.index = p ∧
      P.Normal ∧
      Nat.card ((L ≃ₐ[K] L) ⧸ P) = p ∧
      finitePlaceDecompositionGroupInQuotient
          (K := K) (L := L) v P = ⊥ := by
  obtain
      ⟨P, hDP, hPindex, hPnormal, hPquotient⟩ :=
    cyclic_exists_normal_index_prime_supergroup
      hp hexponent hcard
      (finitePlaceDecompositionGroup
        (K := K) (L := L) v)
      hproper
  refine
    ⟨P, hDP, hPindex, hPnormal,
      hPquotient, ?_⟩
  exact
    (finitePlaceDecompositionGroupInQuotient_eq_bot_iff
      (K := K) (L := L) v P).mpr hDP

end Quotient
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.TensorProduct
section
open scoped TensorProduct

noncomputable section

universe u

variable
    (K M L : Type u)
    [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L]
    [hKM : FiniteDimensional K M]
    [hKL : FiniteDimensional K L]

theorem tensorProduct_isField_of_finrank_coprime
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    IsField (M ⊗[K] L) := by
  let Ω := AlgebraicClosure K
  let iM : M →ₐ[K] Ω := IsAlgClosed.lift
  let iL : L →ₐ[K] Ω := IsAlgClosed.lift
  let eM : M ≃ₐ[K] iM.fieldRange :=
    AlgEquiv.ofInjectiveField iM
  let eL : L ≃ₐ[K] iL.fieldRange :=
    AlgEquiv.ofInjectiveField iL
  have hdegrees :
      (Module.finrank K iM.fieldRange).Coprime
        (Module.finrank K iL.fieldRange) := by
    rw [← eM.toLinearEquiv.finrank_eq,
      ← eL.toLinearEquiv.finrank_eq]
    exact hcoprime
  have hdisjoint :
      iM.fieldRange.LinearDisjoint iL.fieldRange :=
    IntermediateField.LinearDisjoint.of_finrank_coprime
      hdegrees
  exact
    IntermediateField.LinearDisjoint.isField_of_isAlgebraic'
      hdisjoint
      (Or.inl (Algebra.IsAlgebraic.of_finite K M))

section TensorAutomorphisms

variable [hGalois : IsGalois K L]

def tensorBaseChangeAut
    (σ : L ≃ₐ[K] L) :
    (M ⊗[K] L) ≃ₐ[M] (M ⊗[K] L) :=
  { (Algebra.TensorProduct.congr
      (AlgEquiv.refl : M ≃ₐ[K] M) σ).toRingEquiv with
    commutes' := by
      intro m
      simp [Algebra.TensorProduct.algebraMap_apply] }

omit hKM hKL hGalois in
@[simp]
theorem tensorBaseChangeAut_tmul
    (σ : L ≃ₐ[K] L)
    (m : M) (x : L) :
    tensorBaseChangeAut K M L σ (m ⊗ₜ[K] x) =
      m ⊗ₜ[K] σ x := by
  simp [tensorBaseChangeAut]

omit hKM hKL hGalois in

theorem tensorBaseChangeAut_injective :
    Function.Injective (tensorBaseChangeAut K M L) := by
  intro σ τ hστ
  apply AlgEquiv.ext
  intro x
  have hx :=
    DFunLike.congr_fun hστ
      ((1 : M) ⊗ₜ[K] x)
  have htensor :
      (1 : M) ⊗ₜ[K] σ x =
        (1 : M) ⊗ₜ[K] τ x := by
    simpa using hx
  exact
    (Algebra.TensorProduct.includeRight
      (R := K) (A := M) (B := L)).injective
      htensor

theorem tensorProduct_isGalois_of_finrank_coprime
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    letI : Field (M ⊗[K] L) :=
      (tensorProduct_isField_of_finrank_coprime
        K M L hcoprime).toField
    IsGalois M (M ⊗[K] L) := by
  let N := M ⊗[K] L
  let : Field N :=
    (tensorProduct_isField_of_finrank_coprime
      K M L hcoprime).toField
  have hfinite : FiniteDimensional M N := by
    exact Module.Finite.of_restrictScalars_finite K M N
  let : FiniteDimensional M N := hfinite
  have hlow :
      Nat.card (L ≃ₐ[K] L) ≤
        Nat.card (N ≃ₐ[M] N) :=
    Nat.card_le_card_of_injective
      (tensorBaseChangeAut K M L)
      (tensorBaseChangeAut_injective K M L)
  have hdim :
      Module.finrank M N = Module.finrank K L := by
    exact Module.finrank_baseChange
  have hlow' :
      Module.finrank M N ≤
        Nat.card (N ≃ₐ[M] N) := by
    rw [hdim, ← IsGalois.card_aut_eq_finrank K L]
    exact hlow
  have hupp :
      Nat.card (N ≃ₐ[M] N) ≤
        Module.finrank M N := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  exact
    IsGalois.of_card_aut_eq_finrank M N
      (Nat.le_antisymm hupp hlow')

end TensorAutomorphisms
end
end

