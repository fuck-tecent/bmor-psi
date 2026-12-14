import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book070LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book071LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book072LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book073AlgebraicNumberTheory

-- ClassFieldTheory.AlgebraicNumberTheory.AdeleBaseChange
section
open scoped NumberField NumberField.LiesOver TensorProduct RestrictedProduct
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

noncomputable def finitePlaceTensorRingEquivAboveAdic
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletion K ⊗[K] L) ≃+*
      ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w},
        W.1.adicCompletion L := by
  let vK := HeightOneSpectrum.adicAbv K w
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  letI : ∀ u : AbsoluteValueExtension vK L,
      Algebra vK.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra vK u.1 u.2
  let e₁ :
      (w.adicCompletion K ⊗[K] L) ≃+*
        (∀ u : AbsoluteValueExtension vK L,
          u.1.Completion) :=
    (relativeFinitePlaceLocalTensorAlgEquiv
      (K := K) (L := L) w).symm.toRingEquiv.trans
      (completionTensorDecomposition_left
        (K := K) (L := L) vK hvK).toRingEquiv
  let e₂ :
      (∀ u : AbsoluteValueExtension vK L,
          u.1.Completion) ≃+*
        (∀ u : AbsoluteValueExtension vK L,
          (finitePlaceExtensionCentre
            (K := K) (L := L) w u).adicCompletion L) :=
    RingEquiv.piCongrRight fun u =>
      finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w u
  let e₃ :
      (∀ u : AbsoluteValueExtension vK L,
          (finitePlaceExtensionCentre
            (K := K) (L := L) w u).adicCompletion L) ≃+*
        (∀ W : {W : HeightOneSpectrum (𝓞 L) //
            finitePlaceBelow (K := K) W = w},
          W.1.adicCompletion L) :=
    RingEquiv.piCongrLeft
      (fun W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w} =>
        W.1.adicCompletion L)
      (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w)
  exact e₁.trans (e₂.trans e₃)

@[simp]
theorem finitePlaceTensorRingEquivAboveAdic_apply_extension
    (w : HeightOneSpectrum (𝓞 K))
    (x : w.adicCompletion K ⊗[K] L)
    (u : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w x
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w u) =
      finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) w u
        (finitePlaceLocalTensorDecompositionComponent
          (K := K) (L := L) w u x) := by
  let P :=
    fun W : {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = w} =>
      W.1.adicCompletion L
  let e := finitePlaceExtensionEquivAbove (K := K) (L := L) w
  let f : ∀ a, P (e a) := fun a =>
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w a
      (finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w a x)
  exact Equiv.piCongrLeft_apply_apply P e f u

theorem finitePlaceTensorRingEquivAboveAdic_tmul
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (a : w.adicCompletion K)
    (x : L) :
    finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w
        (a ⊗ₜ[K] x) W =
      finitePlaceAdicCompletionMap K L w W a *
        algebraMap L (W.1.adicCompletion L) x := by
  obtain ⟨u, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [finitePlaceTensorRingEquivAboveAdic_apply_extension,
    finitePlaceLocalTensorDecompositionComponent_tmul, map_mul]
  change
    finitePlaceExtensionAdicCompletionMap K L w u a *
        finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) w u
          (AbsoluteValue.toCompletion u.1 x) =
      _
  rw [
    finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap,
    finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
  rfl

noncomputable def infiniteCompletionRingProductReindexAbove
    (w : InfinitePlace K) :
    (∀ u : AbsoluteValueExtension w.1 L,
      u.1.Completion) ≃+*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.1.Completion := by
  let e :=
    Equiv.piCongrLeft'
      (fun u : AbsoluteValueExtension w.1 L =>
        u.1.Completion)
      (infinitePlaceAboveEquivExtension
        (K := K) (L := L) w).symm
  exact
    { e with
      map_add' := by
        intro x y
        funext W
        rfl
      map_mul' := by
        intro x y
        funext W
        rfl }

noncomputable def infinitePlaceTensorRingEquivAbove
    (w : InfinitePlace K) :
    (w.Completion ⊗[K] L) ≃+*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completion := by
  letI : ∀ u : AbsoluteValueExtension w.1 L,
      Algebra w.1.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra w.1 u.1 u.2
  exact
    (infinitePlaceLocalTensorAlgEquiv
      (K := K) (L := L) w).toRingEquiv.trans
    ((completionTensorDecomposition_left
        (K := K) (L := L) w.1
        w.isNontrivial).toRingEquiv.trans
      ((infiniteCompletionRingProductReindexAbove
          (K := K) (L := L) w).trans
        (RingEquiv.piCongrRight fun W =>
          (InfinitePlace.Completion.equiv W.1).symm)))

@[simp]
theorem infinitePlaceTensorRingEquivAbove_apply
    (w : InfinitePlace K)
    (z : w.Completion ⊗[K] L)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w z W =
      (InfinitePlace.Completion.equiv W.1).symm
        (completionTensorDecomposition_left
          w.1 w.isNontrivial
          (infinitePlaceLocalTensorAlgEquiv
            (K := K) (L := L) w z)
          (infinitePlaceAboveEquivExtension
            (K := K) (L := L) w W)) :=
  rfl

theorem completionMap_agrees_with_liesOver {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ) [w.LiesOver v]
    (h : AbsoluteValue.Extends v w) (r : v.Completion) :
    AbsoluteValue.completionMap v w h r = AbsoluteValue.Completion.map v w r := by
  apply congrFun (a := r) (f := ⇑(AbsoluteValue.completionMap v w h)) (g := ⇑(AbsoluteValue.Completion.map v w))
  apply AbsoluteValue.Completion.ext
    (AbsoluteValue.completionMap_isometry v w h).continuous (AbsoluteValue.Completion.continuous_map v w)
  intro x
  change AbsoluteValue.completionMap v w h (x : v.Completion) = AbsoluteValue.Completion.map v w _
  rw [AbsoluteValue.Completion.map_coe]
  have hbase : (x : v.Completion) = algebraMap K v.Completion x.ofAbs := by
    rw [AbsoluteValue.Completion.algebraMap_def]
    rfl
  rw [hbase, AbsoluteValue.completionMap_coe, AbsoluteValue.toCompletion_apply]
  rfl

theorem infinitePlaceTensorRingEquivAbove_tmul
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w})
    (a : w.Completion)
    (x : L) :
    letI : W.1.1.LiesOver w.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w
        (a ⊗ₜ[K] x) W =
      AbsoluteValue.Completion.map w.1 W.1.1 a *
        algebraMap L W.1.Completion x := by
  letI : W.1.1.LiesOver w.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let u : AbsoluteValueExtension w.1 L :=
    ⟨W.1.1, fun x => congrArg (fun q : InfinitePlace K => q.1 x) W.2⟩
  letI : Algebra w.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra w.1 u.1 u.2
  rw [infinitePlaceTensorRingEquivAbove_apply]
  change
    (InfinitePlace.Completion.equiv W.1).symm
        (completionTensorDecomposition_left
          w.1 w.isNontrivial
          ((infinitePlaceCompletionAlgEquiv w a) ⊗ₜ[K] x)
          (infinitePlaceAboveToExtension
            (K := K) (L := L) w W)) =
      AbsoluteValue.Completion.map w.1 W.1.1 a *
        algebraMap L W.1.Completion x
  dsimp only [infinitePlaceAboveToExtension]
  rw [completionTensorDecomposition_left_tmul_apply, map_mul]
  congr 1
  have hcomp := infinitePlaceCompletionAlgEquiv_algebraMap
    (K := K) (L := L) w W.1 W.2
  have hcomp' := (RingHom.ext_iff.mp hcomp) a
  simp only [RingHom.comp_apply] at hcomp'
  change
    algebraMap w.1.Completion u.1.Completion
        (infinitePlaceCompletionAlgEquiv w a) =
      (infinitePlaceCompletionAlgEquiv W.1).toRingEquiv
        (algebraMap w.Completion W.1.Completion a) at hcomp'
  change
    (infinitePlaceCompletionAlgEquiv W.1).toRingEquiv.symm
        (algebraMap w.1.Completion u.1.Completion
          (infinitePlaceCompletionAlgEquiv w a)) =
      AbsoluteValue.Completion.map w.1 W.1.1 a
  rw [hcomp']
  simp only [RingEquiv.symm_apply_apply, RingHom.algebraMap_toAlgebra]
  exact completionMap_agrees_with_liesOver w.1 W.1.1 u.2 a

noncomputable def finitePlaceAbovePiRingEquiv :
    (∀ w : HeightOneSpectrum (𝓞 K),
      ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w},
        W.1.adicCompletion L) ≃+*
      ∀ W : HeightOneSpectrum (𝓞 L),
        W.adicCompletion L where
  toFun f W :=
    f (finitePlaceBelow (K := K) W) ⟨W, rfl⟩
  invFun f w W := f W.1
  left_inv f := by
    funext w W
    rcases W with ⟨W, hW⟩
    subst w
    rfl
  right_inv f := by
    funext W
    rfl
  map_add' f g := by
    funext W
    rfl
  map_mul' f g := by
    funext W
    rfl

noncomputable def relativeFiniteTensorPiRingEquiv :
    (∀ w : HeightOneSpectrum (𝓞 K),
      w.adicCompletion K ⊗[K] L) ≃+*
      ∀ W : HeightOneSpectrum (𝓞 L),
        W.adicCompletion L :=
  (RingEquiv.piCongrRight fun w =>
      finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w).trans
    (finitePlaceAbovePiRingEquiv (K := K) (L := L))

@[simp]
theorem relativeFiniteTensorPiRingEquiv_apply
    (x : ∀ w : HeightOneSpectrum (𝓞 K),
      w.adicCompletion K ⊗[K] L)
    (W : HeightOneSpectrum (𝓞 L)) :
    relativeFiniteTensorPiRingEquiv
        (K := K) (L := L) x W =
      finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        (x (finitePlaceBelow (K := K) W)) ⟨W, rfl⟩ :=
  rfl

@[simp]
theorem relativeFiniteTensorPiRingEquiv_symm_apply
    (y : ∀ W : HeightOneSpectrum (𝓞 L),
      W.adicCompletion L)
    (w : HeightOneSpectrum (𝓞 K)) :
    (relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)).symm y w =
      (finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w).symm
        (fun W => y W.1) :=
  rfl

noncomputable def infinitePlaceAbovePiRingEquiv :
    (∀ w : InfinitePlace K,
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completion) ≃+*
      ∀ W : InfinitePlace L, W.Completion where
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
  map_add' f g := by
    funext W
    rfl
  map_mul' f g := by
    funext W
    rfl

noncomputable def relativeInfiniteTensorPiRingEquiv :
    (∀ w : InfinitePlace K,
      w.Completion ⊗[K] L) ≃+*
      ∀ W : InfinitePlace L, W.Completion :=
  (RingEquiv.piCongrRight fun w =>
      infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w).trans
    (infinitePlaceAbovePiRingEquiv (K := K) (L := L))

@[simp]
theorem relativeInfiniteTensorPiRingEquiv_apply
    (x : ∀ w : InfinitePlace K,
      w.Completion ⊗[K] L)
    (W : InfinitePlace L) :
    relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L) x W =
      infinitePlaceTensorRingEquivAbove
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (x (infinitePlaceBelow (K := K) W)) ⟨W, rfl⟩ :=
  rfl

@[simp]
theorem relativeInfiniteTensorPiRingEquiv_symm_apply
    (y : ∀ W : InfinitePlace L, W.Completion)
    (w : InfinitePlace K) :
    (relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L)).symm y w =
      (infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w).symm
        (fun W => y W.1) :=
  rfl

theorem relativeLocalTensorDecompositionIntegralAt_iff_aboveAdicRing
    (w : HeightOneSpectrum (𝓞 K))
    (x : w.adicCompletion K ⊗[K] L) :
    RelativeLocalTensorDecompositionIntegralAt
        (K := K) (L := L) w x ↔
      ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w},
        finitePlaceTensorRingEquivAboveAdic
            (K := K) (L := L) w x W ∈
          W.1.adicCompletionIntegers L := by
  constructor
  · intro hx W
    let u :=
      (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w).symm W
    have hW :
        finitePlaceExtensionEquivAbove
            (K := K) (L := L) w u = W :=
      (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w).apply_symm_apply W
    rw [← hW,
      finitePlaceTensorRingEquivAboveAdic_apply_extension]
    exact
      (finitePlaceExtensionAdicCompletionRingEquiv_mem_integers_iff
        (K := K) (L := L) w u _).2 (hx u)
  · intro hx u
    have h :=
      hx (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w u)
    rw [finitePlaceTensorRingEquivAboveAdic_apply_extension] at h
    exact
      (finitePlaceExtensionAdicCompletionRingEquiv_mem_integers_iff
        (K := K) (L := L) w u _).1 h

omit [NumberField L] in

theorem relativeAdele_finiteComponent_basisIntegral_of_notMem
    (z : RelativeAdeleRing K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ relativeAdeleCoefficientSupport
      (K := K) (L := L) z) :
    RelativeBasisIntegralAt
      (K := K) (L := L) w
      (relativeAdeleFiniteComponent
        (K := K) (L := L) w z) := by
  let c :
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        w.adicCompletionIntegers K :=
    fun i =>
      ⟨(relativeAdeleCoefficient
          (K := K) (L := L) z i).2 w, by
        by_contra hi
        apply hw
        exact
          (mem_relativeAdeleCoefficientSupport_iff
            (K := K) (L := L) z w).2 ⟨i, hi⟩⟩
  refine ⟨c, ?_⟩
  simpa only [c, Subtype.coe_mk] using
    relativeAdeleFiniteComponent_eq_sum_tmul_coefficients
      (K := K) (L := L) z w

theorem relativeAdele_eventually_aboveAdicIntegral
    (z : RelativeAdeleRing K L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w},
        finitePlaceTensorRingEquivAboveAdic
            (K := K) (L := L) w
            (relativeAdeleFiniteComponent
              (K := K) (L := L) w z) W ∈
          W.1.adicCompletionIntegers L := by
  classical
  filter_upwards [
    (relativeAdeleCoefficientSupport
      (K := K) (L := L) z).eventually_cofinite_notMem,
    (integralTensorComparisonBadPlaces
      (K := K) (L := L)).eventually_cofinite_notMem] with w hs hbad
  apply
    (relativeLocalTensorDecompositionIntegralAt_iff_aboveAdicRing
      (K := K) (L := L) w _).1
  apply
    (relativeBasisIntegralAt_iff_localTensorDecompositionIntegral_of_notMem
      (K := K) (L := L) w hbad).1
  exact relativeAdele_finiteComponent_basisIntegral_of_notMem
    (K := K) (L := L) z w hs

noncomputable def relativeAdeleToAdele
    (z : RelativeAdeleRing K L) :
    NumberField.AdeleRing (𝓞 L) L :=
  ⟨relativeInfiniteTensorPiRingEquiv
      (K := K) (L := L)
      (fun w =>
        relativeAdeleInfiniteComponent
          (K := K) (L := L) w z),
    ⟨relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)
        (fun w =>
          relativeAdeleFiniteComponent
            (K := K) (L := L) w z),
      (eventually_finitePlace_iff_eventually_all_above
        (K := K) (L := L)
        (fun W =>
          relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w z) W ∈
            W.adicCompletionIntegers L)).2 <| by
        filter_upwards [
          relativeAdele_eventually_aboveAdicIntegral
            (K := K) (L := L) z] with w hw
        intro W
        rcases W with ⟨W, hW⟩
        subst w
        exact hw ⟨W, rfl⟩⟩⟩

@[simp]
theorem relativeAdeleToAdele_infinite
    (z : RelativeAdeleRing K L)
    (W : InfinitePlace L) :
    (relativeAdeleToAdele
      (K := K) (L := L) z).1 W =
      infinitePlaceTensorRingEquivAbove
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (relativeAdeleInfiniteComponent
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W) z) ⟨W, rfl⟩ :=
  rfl

@[simp]
theorem relativeAdeleToAdele_finite
    (z : RelativeAdeleRing K L)
    (W : HeightOneSpectrum (𝓞 L)) :
    (relativeAdeleToAdele
      (K := K) (L := L) z).2 W =
      finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        (relativeAdeleFiniteComponent
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W) z) ⟨W, rfl⟩ :=
  rfl

noncomputable def finiteAdeleRelativeTensorFamily
    (y : IsDedekindDomain.FiniteAdeleRing (𝓞 L) L) :
    ∀ w : HeightOneSpectrum (𝓞 K),
      w.adicCompletion K ⊗[K] L :=
  (relativeFiniteTensorPiRingEquiv
    (K := K) (L := L)).symm (fun W => y W)

theorem finiteAdeleRelativeTensorFamily_eventually_basisIntegral
    (y : IsDedekindDomain.FiniteAdeleRing (𝓞 L) L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      RelativeBasisIntegralAt
        (K := K) (L := L) w
        (finiteAdeleRelativeTensorFamily
          (K := K) (L := L) y w) := by
  have habove :
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        ∀ W : {W : HeightOneSpectrum (𝓞 L) //
            finitePlaceBelow (K := K) W = w},
          y W.1 ∈ W.1.adicCompletionIntegers L :=
    (eventually_finitePlace_iff_eventually_all_above
      (K := K) (L := L)
      (fun W => y W ∈ W.adicCompletionIntegers L)).1 y.2
  filter_upwards [
    habove,
    (integralTensorComparisonBadPlaces
      (K := K) (L := L)).eventually_cofinite_notMem] with w hw hbad
  apply
    (relativeBasisIntegralAt_iff_localTensorDecompositionIntegral_of_notMem
      (K := K) (L := L) w hbad).2
  apply
    (relativeLocalTensorDecompositionIntegralAt_iff_aboveAdicRing
      (K := K) (L := L) w _).2
  intro W
  have hcomponent :=
    congrFun
      ((finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w).apply_symm_apply
          (fun W => y W.1)) W
  rw [finiteAdeleRelativeTensorFamily,
    relativeFiniteTensorPiRingEquiv_symm_apply,
    hcomponent]
  exact hw W

noncomputable def adeleToRelativeLocalAdeleData
    (y : NumberField.AdeleRing (𝓞 L) L) :
    RelativeLocalAdeleData (K := K) (L := L) where
  infinite :=
    (relativeInfiniteTensorPiRingEquiv
      (K := K) (L := L)).symm (fun W => y.1 W)
  finite :=
    finiteAdeleRelativeTensorFamily
      (K := K) (L := L) y.2
  eventually_integral i :=
    (finiteAdeleRelativeTensorFamily_eventually_basisIntegral
      (K := K) (L := L) y.2).mono fun w hw =>
        relativeBasisIntegralAt_repr_mem
          (K := K) (L := L) w _ hw i

noncomputable def adeleToRelativeAdele
    (y : NumberField.AdeleRing (𝓞 L) L) :
    RelativeAdeleRing K L :=
  relativeAdeleOfLocalData
    (K := K) (L := L)
    (adeleToRelativeLocalAdeleData
      (K := K) (L := L) y)

@[simp]
theorem adeleToRelativeAdele_infiniteComponent
    (y : NumberField.AdeleRing (𝓞 L) L)
    (w : InfinitePlace K) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (adeleToRelativeAdele
          (K := K) (L := L) y) =
      (relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L)).symm
        (fun W => y.1 W) w := by
  rw [adeleToRelativeAdele,
    relativeAdeleOfLocalData_infiniteComponent]
  rfl

@[simp]
theorem adeleToRelativeAdele_finiteComponent
    (y : NumberField.AdeleRing (𝓞 L) L)
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (adeleToRelativeAdele
          (K := K) (L := L) y) =
      (relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)).symm
        (fun W => y.2 W) w := by
  rw [adeleToRelativeAdele,
    relativeAdeleOfLocalData_finiteComponent]
  rfl

set_option synthInstance.maxHeartbeats 300000 in
noncomputable def relativeAdeleBaseChangeRingEquiv :
    RelativeAdeleRing K L ≃+*
      NumberField.AdeleRing (𝓞 L) L where
  toFun :=
    relativeAdeleToAdele (K := K) (L := L)
  invFun :=
    adeleToRelativeAdele (K := K) (L := L)
  left_inv z := by
    apply relativeAdele_ext_of_components
    · intro w
      rw [adeleToRelativeAdele_infiniteComponent]
      change
        (relativeInfiniteTensorPiRingEquiv
          (K := K) (L := L)).symm
            (relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w z)) w =
          relativeAdeleInfiniteComponent
            (K := K) (L := L) w z
      rw [(relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L)).symm_apply_apply]
    · intro w
      rw [adeleToRelativeAdele_finiteComponent]
      change
        (relativeFiniteTensorPiRingEquiv
          (K := K) (L := L)).symm
            (relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w z)) w =
          relativeAdeleFiniteComponent
            (K := K) (L := L) w z
      rw [(relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)).symm_apply_apply]
  right_inv y := by
    apply Prod.ext
    · funext W
      rw [relativeAdeleToAdele_infinite,
        adeleToRelativeAdele_infiniteComponent]
      change
        relativeInfiniteTensorPiRingEquiv
            (K := K) (L := L)
            ((relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)).symm
              (fun W => y.1 W)) W =
          y.1 W
      rw [(relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L)).apply_symm_apply]
    · apply DFunLike.coe_injective
      funext W
      change
        relativeFiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleFiniteComponent
                (K := K) (L := L) w
                (adeleToRelativeAdele
                  (K := K) (L := L) y)) W =
          y.2 W
      rw [show
        (fun w =>
          relativeAdeleFiniteComponent
            (K := K) (L := L) w
            (adeleToRelativeAdele
              (K := K) (L := L) y)) =
          (relativeFiniteTensorPiRingEquiv
            (K := K) (L := L)).symm
            (fun W => y.2 W) by
          funext w
          exact adeleToRelativeAdele_finiteComponent
            (K := K) (L := L) y w]
      rw [(relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)).apply_symm_apply]
  map_add' x y := by
    apply Prod.ext
    · funext W
      change
        relativeInfiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleInfiniteComponent
                (K := K) (L := L) w (x + y)) W =
          relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w x) W +
            relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w y) W
      rw [show
        (fun w =>
          relativeAdeleInfiniteComponent
            (K := K) (L := L) w (x + y)) =
          (fun w =>
            relativeAdeleInfiniteComponent
              (K := K) (L := L) w x) +
          (fun w =>
            relativeAdeleInfiniteComponent
              (K := K) (L := L) w y) by
          funext w
          exact map_add _ _ _,
        map_add]
      rfl
    · apply Subtype.ext
      funext W
      change
        relativeFiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleFiniteComponent
                (K := K) (L := L) w (x + y)) W =
          relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w x) W +
            relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w y) W
      rw [show
        (fun w =>
          relativeAdeleFiniteComponent
            (K := K) (L := L) w (x + y)) =
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w x) +
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w y) by
          funext w
          exact map_add _ _ _,
        map_add]
      rfl
  map_mul' x y := by
    apply Prod.ext
    · funext W
      change
        relativeInfiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleInfiniteComponent
                (K := K) (L := L) w (x * y)) W =
          relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w x) W *
            relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w y) W
      rw [show
        (fun w =>
          relativeAdeleInfiniteComponent
            (K := K) (L := L) w (x * y)) =
          (fun w =>
            relativeAdeleInfiniteComponent
              (K := K) (L := L) w x) *
          (fun w =>
            relativeAdeleInfiniteComponent
              (K := K) (L := L) w y) by
          funext w
          exact map_mul _ _ _,
        map_mul]
      rfl
    · apply Subtype.ext
      funext W
      change
        relativeFiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleFiniteComponent
                (K := K) (L := L) w (x * y)) W =
          relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w x) W *
            relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w y) W
      rw [show
        (fun w =>
          relativeAdeleFiniteComponent
            (K := K) (L := L) w (x * y)) =
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w x) *
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w y) by
          funext w
          exact map_mul _ _ _,
        map_mul]
      rfl

@[simp]
theorem relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L)
    (W : HeightOneSpectrum (𝓞 L)) :
    (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L) (a ⊗ₜ[K] x)).2 W =
      finitePlaceAdicCompletionMap K L
          (finitePlaceBelow (K := K) W) ⟨W, rfl⟩
          (a.2 (finitePlaceBelow (K := K) W)) *
        algebraMap L (W.adicCompletion L) x := by
  change
    finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        (a.2 (finitePlaceBelow (K := K) W) ⊗ₜ[K] x)
        ⟨W, rfl⟩ =
      _
  exact
    finitePlaceTensorRingEquivAboveAdic_tmul
      (K := K) (L := L)
      (finitePlaceBelow (K := K) W) ⟨W, rfl⟩
      (a.2 (finitePlaceBelow (K := K) W)) x

@[simp]
theorem relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L)
    (W : InfinitePlace L) :
    let v := infinitePlaceBelow (K := K) W
    letI : W.1.LiesOver v.1 := ⟨rfl⟩
    (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L) (a ⊗ₜ[K] x)).1 W =
      AbsoluteValue.Completion.map v.1 W.1 (a.1 v) *
        algebraMap L W.Completion x := by
  let v := infinitePlaceBelow (K := K) W
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  change
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) v
        (a.1 v ⊗ₜ[K] x) ⟨W, rfl⟩ =
      AbsoluteValue.Completion.map v.1 W.1 (a.1 v) *
        algebraMap L W.Completion x
  exact
    infinitePlaceTensorRingEquivAbove_tmul
      (K := K) (L := L) v ⟨W, rfl⟩ (a.1 v) x

theorem finitePlaceTensorRingEquivAboveAdic_tmul_one
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : L) :
    finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w
        ((1 : w.adicCompletion K) ⊗ₜ[K] x) W =
      algebraMap L (W.1.adicCompletion L) x := by
  obtain ⟨u, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [finitePlaceTensorRingEquivAboveAdic_apply_extension,
    finitePlaceLocalTensorDecompositionComponent_tmul]
  simp only [map_one, one_mul,
    finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
  rfl

theorem infinitePlaceTensorRingEquivAbove_tmul_one
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w})
    (x : L) :
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w
        ((1 : w.Completion) ⊗ₜ[K] x) W =
      algebraMap L W.1.Completion x := by
  rw [infinitePlaceTensorRingEquivAbove_apply]
  change
    (InfinitePlace.Completion.equiv W.1).symm
        (completionTensorDecomposition_left
          w.1 w.isNontrivial
          ((1 : w.1.Completion) ⊗ₜ[K] x)
          (infinitePlaceAboveEquivExtension
            (K := K) (L := L) w W)) =
      algebraMap L W.1.Completion x
  rw [completionTensorDecomposition_left_tmul_apply]
  simp only [map_one, one_mul]
  apply InfinitePlace.Completion.ext
  rfl

theorem relativeAdeleBaseChangeRingEquiv_fieldInclusion
    (x : L) :
    relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L)
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] x) =
      algebraMap L (NumberField.AdeleRing (𝓞 L) L) x := by
  change
    relativeAdeleToAdele
        (K := K) (L := L)
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] x) =
      algebraMap L (NumberField.AdeleRing (𝓞 L) L) x
  apply Prod.ext
  · funext W
    rw [relativeAdeleToAdele_infinite]
    change
      infinitePlaceTensorRingEquivAbove
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          ((1 :
            (infinitePlaceBelow
              (K := K) W).Completion) ⊗ₜ[K] x)
          ⟨W, rfl⟩ =
        algebraMap L W.Completion x
    exact infinitePlaceTensorRingEquivAbove_tmul_one
      (K := K) (L := L)
      (infinitePlaceBelow (K := K) W) ⟨W, rfl⟩ x
  · apply DFunLike.coe_injective
    funext W
    rw [relativeAdeleToAdele_finite]
    change
      finitePlaceTensorRingEquivAboveAdic
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W)
          ((1 :
            (finitePlaceBelow
              (K := K) W).adicCompletion K) ⊗ₜ[K] x)
          ⟨W, rfl⟩ =
        algebraMap L (W.adicCompletion L) x
    exact finitePlaceTensorRingEquivAboveAdic_tmul_one
      (K := K) (L := L)
      (finitePlaceBelow (K := K) W) ⟨W, rfl⟩ x

theorem finitePlaceTensorUnitsEquivAboveAdic_coe
    (w : HeightOneSpectrum (𝓞 K))
    (x : (w.adicCompletion K ⊗[K] L)ˣ)
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    ((finitePlaceTensorUnitsEquivAboveAdic
        (K := K) (L := L) w x W :
        (W.1.adicCompletion L)ˣ) :
        W.1.adicCompletion L) =
      finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w
        (x : w.adicCompletion K ⊗[K] L) W := by
  obtain ⟨u, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [finitePlaceTensorUnitsEquivAboveAdic_apply_extension,
    finitePlaceTensorRingEquivAboveAdic_apply_extension]
  rfl

theorem relativeFiniteTensorPiMulEquiv_coe
    (x : ∀ w : HeightOneSpectrum (𝓞 K),
      (w.adicCompletion K ⊗[K] L)ˣ)
    (W : HeightOneSpectrum (𝓞 L)) :
    ((relativeFiniteTensorPiMulEquiv
        (K := K) (L := L) x W :
        (W.adicCompletion L)ˣ) :
        W.adicCompletion L) =
      relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)
        (fun w =>
          (x w : w.adicCompletion K ⊗[K] L)) W := by
  rw [relativeFiniteTensorPiMulEquiv_apply,
    relativeFiniteTensorPiRingEquiv_apply]
  exact finitePlaceTensorUnitsEquivAboveAdic_coe
    (K := K) (L := L)
    (finitePlaceBelow (K := K) W)
    (x (finitePlaceBelow (K := K) W)) ⟨W, rfl⟩

theorem relativeIdeleBaseChangeMulEquiv_eq_ringUnits
    (z : RelativeIdeleGroup K L) :
    IdeleGroup.equivAdeleRingUnits
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z) =
      Units.mapEquiv
        (relativeAdeleBaseChangeRingEquiv
          (K := K) (L := L)).toMulEquiv z := by
  apply Units.ext
  apply Prod.ext
  · funext W
    change
      ((IdeleGroup.infiniteComponent W
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z) :
          W.Completionˣ) : W.Completion) =
        (relativeAdeleToAdele
          (K := K) (L := L)
          (z : RelativeAdeleRing K L)).1 W
    rfl
  · apply DFunLike.coe_injective
    funext W
    change
      ((((relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z).2 W :
          (W.adicCompletion L)ˣ)) :
          W.adicCompletion L) =
        relativeFiniteTensorPiRingEquiv
          (K := K) (L := L)
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w
              (z : RelativeAdeleRing K L)) W
    rw [relativeIdeleBaseChangeMulEquiv_finite,
      relativeFiniteIdeleToFiniteIdele_apply]
    exact relativeFiniteTensorPiMulEquiv_coe
      (K := K) (L := L)
      (fun w =>
        RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z) W

@[simp]
theorem relativeIdeleBaseChangeMulEquiv_principalIdele
    (x : Lˣ) :
    relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.principalIdele K L x) =
      IdeleGroup.principalIdele L x := by
  apply Prod.ext
  · apply Units.ext
    funext W
    change
      infinitePlaceTensorUnitsEquivAbove
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          ((relativeIdeleToLocalData
            (K := K) (L := L)
            (RelativeIdeleGroup.principalIdele K L x)).infinite
              (infinitePlaceBelow (K := K) W))
          ⟨W, rfl⟩ =
        algebraMap L W.Completion (x : L)
    simp only [relativeIdeleToLocalData]
    rw [RelativeIdeleGroup.infiniteComponent_principalIdele,
      infinitePlaceTensorUnitsEquivAbove_localFieldIdeleInclusion]
    simp
  · rw [relativeIdeleBaseChangeMulEquiv_finite]
    apply RestrictedProduct.ext
    intro W
    rw [relativeFiniteIdeleToFiniteIdele_apply,
      relativeFiniteTensorPiMulEquiv_apply]
    change
      finitePlaceTensorUnitsEquivAboveAdic
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W)
          ((relativeIdeleToLocalData
            (K := K) (L := L)
            (RelativeIdeleGroup.principalIdele K L x)).finite
              (finitePlaceBelow (K := K) W))
          ⟨W, rfl⟩ =
        Units.map (FinitePlace.embedding (K := L) W) x
    simp only [relativeIdeleToLocalData]
    rw [RelativeIdeleGroup.finiteComponent_principalIdele,
      finitePlaceTensorUnitsEquivAboveAdic_localFieldIdeleInclusion]
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdealClass
section
open scoped NumberField TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v w

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [IsGalois K L] in

theorem finitePlaceTensorUnitsEquivAboveAdic_localIdeleInclusion
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : (w.adicCompletion K)ˣ) :
    finitePlaceTensorUnitsEquivAboveAdic
        (K := K) (L := L) w
        (localIdeleInclusion
          (K := K) (L := L) w x) W =
      Units.map
        (finitePlaceAdicCompletionMap K L w W).toMonoidHom
        x := by
  obtain ⟨a, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [finitePlaceTensorUnitsEquivAboveAdic_apply_extension]
  apply Units.ext
  simp only [Units.coe_map, Units.coe_mapEquiv,
    finitePlaceLocalTensorDecompositionUnitsComponent_coe,
    localIdeleInclusion]
  change
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w a
        (finitePlaceLocalTensorDecompositionComponent
          (K := K) (L := L) w a
          ((x : w.adicCompletion K) ⊗ₜ[K] 1)) =
      finitePlaceAdicCompletionMap K L w
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a)
        (x : w.adicCompletion K)
  rw [finitePlaceLocalTensorDecompositionComponent_tmul]
  simp only [map_one, mul_one]
  exact
    finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
      K L w a (x : w.adicCompletion K)

omit [FiniteDimensional K L] [IsGalois K L] in

theorem localOrder_finitePlaceAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : (w.adicCompletion K)ˣ) :
    (FiniteIdeleGroup.localOrder W.1
      (Units.map
        (finitePlaceAdicCompletionMap K L w W).toMonoidHom
        x)).toAdd =
      (w.asIdeal.ramificationIdx' W.1.asIdeal : ℤ) *
        (FiniteIdeleGroup.localOrder w x).toAdd := by
  rw [FiniteIdeleGroup.localOrder_apply,
    FiniteIdeleGroup.localOrder_apply]
  simp only [Units.coe_map]
  change
    -WithZero.log
        (Valued.v
          (finitePlaceAdicCompletionMap K L w W
            (x : w.adicCompletion K))) =
      (w.asIdeal.ramificationIdx' W.1.asIdeal : ℤ) *
        -WithZero.log (Valued.v (x : w.adicCompletion K))
  rw [finitePlaceAdicCompletionMap_valued, WithZero.log_pow]
  simp

namespace FractionalIdealGroup

omit [FiniteDimensional K L] [IsGalois K L] in

noncomputable def extension :
    FractionalIdealGroup K →* FractionalIdealGroup L :=
  Units.map
    (FractionalIdeal.extendedHom L (𝓞 L)).toMonoidHom

omit [FiniteDimensional K L] [IsGalois K L] in

theorem extension_prime_val
    (w : HeightOneSpectrum (𝓞 K)) :
    ((extension K L (prime w) : FractionalIdealGroup L) :
      FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
      (w.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) := by
  change FractionalIdeal.extendedHom L (𝓞 L)
      (w.asIdeal :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = _
  exact
    FractionalIdeal.extendedHom_coeIdeal_eq_map
      L (𝓞 L) w.asIdeal

omit [FiniteDimensional K L] [IsGalois K L] in

theorem count_extension_prime
    (w : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : finitePlaceBelow (K := K) W = w) :
    FractionalIdeal.count L W
      ((extension K L (prime w) : FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
      (w.asIdeal.ramificationIdx' W.asIdeal : ℤ) := by
  let : W.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal hW.symm
  have hmap :
      w.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot w.ne_bot
  rw [extension_prime_val,
    FractionalIdeal.count_coe L W hmap,
    Ideal.count_associates_factors_eq
      hmap W.isPrime W.ne_bot]
  norm_cast
  rw [←
    Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      w.asIdeal W.asIdeal hmap]
  exact
    (Ideal.ramificationIdx'_eq_ramificationIdx
      w.asIdeal W.asIdeal w.ne_bot).symm

omit [FiniteDimensional K L] [IsGalois K L] in

theorem count_extension_prime_ne
    (w : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : finitePlaceBelow (K := K) W ≠ w) :
    FractionalIdeal.count L W
      ((extension K L (prime w) : FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = 0 := by
  have hmap :
      w.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot w.ne_bot
  rw [extension_prime_val,
    FractionalIdeal.count_coe L W hmap,
    Ideal.count_associates_factors_eq
      hmap W.isPrime W.ne_bot]
  norm_cast
  rw [Multiset.count_eq_zero]
  intro hmem
  have hprimes :
      W.asIdeal ∈ w.asIdeal.primesOver (𝓞 L) :=
    (Ideal.mem_primesOver_iff_mem_normalizedFactors
      (𝓞 L) w.ne_bot).2 hmem
  apply hW
  apply HeightOneSpectrum.ext
  rw [finitePlaceBelow_asIdeal]
  exact hprimes.2.over.symm

omit [FiniteDimensional K L] [IsGalois K L] in

theorem count_extension_factorization
    (exps : Multiplicative
      (HeightOneSpectrum (𝓞 K) →₀ ℤ))
    (W : HeightOneSpectrum (𝓞 L)) :
    FractionalIdeal.count L W
      ((extension K L
          (factorization exps) : FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
      ((finitePlaceBelow
          (K := K) W).asIdeal.ramificationIdx' W.asIdeal : ℤ) *
        exps.toAdd
          (finitePlaceBelow (K := K) W) := by
  classical
  change FractionalIdeal.count L W
      (((extension K L)
        (exps.toAdd.prod fun v n =>
          primePowerHom v (Multiplicative.ofAdd n)) :
          FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = _
  rw [Finsupp.prod, map_prod]
  simp only [primePowerHom, MonoidHom.mk'_apply,
    toAdd_ofAdd, map_zpow]
  have hcoe :
      (((∏ v ∈ exps.toAdd.support,
          extension K L (prime v) ^ exps.toAdd v) :
            FractionalIdealGroup L) :
          FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
        ∏ v ∈ exps.toAdd.support,
          (((extension K L (prime v) :
            FractionalIdealGroup L) :
              FractionalIdeal (nonZeroDivisors (𝓞 L)) L) ^
            exps.toAdd v) := by
    simp
  rw [hcoe, FractionalIdeal.count_prod]
  · simp only [FractionalIdeal.count_zpow]
    by_cases hbelow :
        finitePlaceBelow
          (K := K) W ∈ exps.toAdd.support
    · rw [Finset.sum_eq_single
          (finitePlaceBelow (K := K) W)]
      · rw [count_extension_prime K L
          (finitePlaceBelow (K := K) W) W rfl]
        ring
      · intro v hv hne
        rw [count_extension_prime_ne K L v W]
        · simp
        · exact Ne.symm hne
      · exact fun h => (h hbelow).elim
    · have hzero :
          exps.toAdd
            (finitePlaceBelow (K := K) W) = 0 :=
        Finsupp.notMem_support_iff.mp hbelow
      rw [hzero, mul_zero]
      apply Finset.sum_eq_zero
      intro v hv
      rw [count_extension_prime_ne K L v W]
      · simp
      · intro h
        apply hbelow
        simpa [h] using hv
  · intro v hv
    exact zpow_ne_zero _ (Units.ne_zero
      (extension K L (prime v)))

omit [FiniteDimensional K L] [IsGalois K L] in

theorem count_extension
    (I : FractionalIdealGroup K)
    (W : HeightOneSpectrum (𝓞 L)) :
    FractionalIdeal.count L W
      ((extension K L I : FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
      ((finitePlaceBelow
          (K := K) W).asIdeal.ramificationIdx' W.asIdeal : ℤ) *
        FractionalIdeal.count K
          (finitePlaceBelow (K := K) W)
          (I : FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K) := by
  obtain ⟨exps, rfl⟩ :=
    factorization_surjective (K := K) I
  rw [count_extension_factorization,
    count_factorization]

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem classGroup_mk_extension_prime
    (w : HeightOneSpectrum (𝓞 K)) :
    ClassGroup.mk L (extension K L (prime w)) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (ClassGroup.mk K (prime w)) := by
  let w₀ : (Ideal (𝓞 K))⁰ :=
    ⟨w.asIdeal,
      mem_nonZeroDivisors_iff_ne_zero.mpr w.ne_bot⟩
  have hw :
      prime w = FractionalIdeal.mk0 K w₀ := by
    apply Units.ext
    rfl
  rw [hw, ClassGroup.mk_mk0,
    ClassGroup.extendedHom_mk0]
  rw [← ClassGroup.mk_mk0 L
    (ClassGroup.extendedIdeal (𝓞 K) (𝓞 L) w₀)]
  apply congrArg (ClassGroup.mk L)
  apply Units.ext
  exact extension_prime_val K L w

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem classGroup_mk_extension
    (I : FractionalIdealGroup K) :
    ClassGroup.mk L (extension K L I) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (ClassGroup.mk K I) := by
  obtain ⟨exps, rfl⟩ :=
    factorization_surjective (K := K) I
  change
    ((ClassGroup.mk L).comp (extension K L))
        (factorization exps) =
      ((ClassGroup.extendedHom (𝓞 K) (𝓞 L)).comp
        (ClassGroup.mk K)) (factorization exps)
  rw [factorization, MonoidHom.mk'_apply, Finsupp.prod]
  simp only [map_prod, primePowerHom, MonoidHom.mk'_apply,
    toAdd_ofAdd, MonoidHom.comp_apply, map_zpow,
    classGroup_mk_extension_prime]

end FractionalIdealGroup

namespace ClassGroup

section ExtensionPrincipality

variable
    (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Module.IsTorsionFree A B]
    [IsDedekindDomain A] [IsDedekindDomain B]

theorem ideal_map_isPrincipal_of_extendedHom_eq_one
    (h : extendedHom A B = 1)
    (I : Ideal A) :
    (I.map (algebraMap A B)).IsPrincipal := by
  by_cases hI : I = ⊥
  · subst I
    refine ⟨0, ?_⟩
    simp
  · let I₀ : (Ideal A)⁰ :=
      ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
    have hclass :=
      DFunLike.congr_fun h (mk0 I₀)
    rw [extendedHom_mk0] at hclass
    simp only [MonoidHom.one_apply] at hclass
    have hprincipal :=
      (mk0_eq_one_iff
        (extendedIdeal A B I₀).2).mp hclass
    simpa [extendedIdeal, I₀] using hprincipal

theorem extendedHom_eq_one_iff_forall_ideal_map_isPrincipal :
    extendedHom A B = 1 ↔
      ∀ I : Ideal A,
        (I.map (algebraMap A B)).IsPrincipal := by
  constructor
  · intro h I
    exact ideal_map_isPrincipal_of_extendedHom_eq_one A B h I
  · exact extendedHom_eq_one_of_forall_isPrincipal A B

end ExtensionPrincipality

end ClassGroup

namespace IdeleGroup

noncomputable def extension :
    IdeleGroup K →* IdeleGroup L :=
  relativeIdeleBaseChangeMulEquiv.toMonoidHom.comp
    (RelativeIdeleGroup.inclusion K L)

omit [IsGalois K L] in
theorem extension_infiniteComponent
    (a : IdeleGroup K)
    (W : InfinitePlace L) :
    infiniteComponent W (extension K L a) =
      letI : Algebra.IsIntegral K L :=
        Algebra.IsIntegral.of_finite K L
      let v :=
        infinitePlaceBelow (K := K) W
      letI : W.1.LiesOver v.1 := ⟨rfl⟩
      Units.map
        (AbsoluteValue.Completion.map v.1 W.1)
        (infiniteComponent v a) := by
  let : Algebra.IsIntegral K L :=
    Algebra.IsIntegral.of_finite K L
  let : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_integral K L
  let v :=
    infinitePlaceBelow (K := K) W
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  apply Units.ext
  change
    (ContinuousMulEquiv.piUnits (extension K L a).1 W :
      W.Completion) = _
  change
    (ContinuousMulEquiv.piUnits
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.inclusion K L a)).1 W :
      W.Completion) = _
  rw [relativeIdeleBaseChangeMulEquiv_infinite]
  let f :=
    relativeInfiniteTensorPiMulEquiv
      (K := K) (L := L)
      ((relativeIdeleToLocalData
        (K := K) (L := L)
        (RelativeIdeleGroup.inclusion K L a)).infinite)
  change
    (ContinuousMulEquiv.piUnits
      (ContinuousMulEquiv.piUnits.symm f) W :
      W.Completion) = _
  rw [ContinuousMulEquiv.piUnits.apply_symm_apply]
  dsimp only [f]
  rw [relativeInfiniteTensorPiMulEquiv_apply]
  simp only [relativeIdeleToLocalData]
  rw [RelativeIdeleGroup.infiniteComponent_inclusion]
  rw [infinitePlaceTensorUnitsEquivAbove_apply]
  simp only [Units.coe_map]
  change
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) v
        ((infiniteComponent v a : v.Completion) ⊗ₜ[K] (1 : L))
        ⟨W, rfl⟩ =
      AbsoluteValue.Completion.map v.1 W.1
        (infiniteComponent v a : v.Completion)
  simpa only [map_one, mul_one] using
    (infinitePlaceTensorRingEquivAbove_tmul
      (K := K) (L := L) v ⟨W, rfl⟩
      (infiniteComponent v a : v.Completion) (1 : L))

omit [IsGalois K L] in

@[simp]
theorem extension_finiteComponent
    (a : IdeleGroup K)
    (W : HeightOneSpectrum (𝓞 L)) :
    finiteComponent W (extension K L a) =
      Units.map
        (finitePlaceAdicCompletionMap K L
          (finitePlaceBelow (K := K) W)
          ⟨W, rfl⟩).toMonoidHom
        (finiteComponent
          (finitePlaceBelow (K := K) W) a) := by
  change (extension K L a).2 W = _
  rw [extension, MonoidHom.comp_apply]
  change
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
      (RelativeIdeleGroup.inclusion K L a)).2 W = _
  rw [
    relativeIdeleBaseChangeMulEquiv_finite,
    relativeFiniteIdeleToFiniteIdele_apply,
    relativeFiniteTensorPiMulEquiv_apply]
  change
    finitePlaceTensorUnitsEquivAboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        ((relativeIdeleToLocalData
          (K := K) (L := L)
          (RelativeIdeleGroup.inclusion K L a)).finite
            (finitePlaceBelow (K := K) W))
        ⟨W, rfl⟩ =
      _
  simp only [relativeIdeleToLocalData]
  rw [RelativeIdeleGroup.finiteComponent_inclusion,
    finitePlaceTensorUnitsEquivAboveAdic_localIdeleInclusion]

omit [IsGalois K L] in

theorem extension_localOrder
    (a : IdeleGroup K)
    (W : HeightOneSpectrum (𝓞 L)) :
    (FiniteIdeleGroup.localOrder W
      (finiteComponent W (extension K L a))).toAdd =
      ((finitePlaceBelow
          (K := K) W).asIdeal.ramificationIdx' W.asIdeal : ℤ) *
        (FiniteIdeleGroup.localOrder
          (finitePlaceBelow (K := K) W)
          (finiteComponent
            (finitePlaceBelow (K := K) W) a)).toAdd := by
  rw [extension_finiteComponent]
  exact
    localOrder_finitePlaceAdicCompletionMap K L
      (finitePlaceBelow (K := K) W) ⟨W, rfl⟩
      (finiteComponent
        (finitePlaceBelow (K := K) W) a)

omit [IsGalois K L] in

theorem fractionalIdeal_extension
    (a : IdeleGroup K) :
    fractionalIdeal (extension K L a) =
      FractionalIdealGroup.extension K L
        (fractionalIdeal a) := by
  apply FractionalIdealGroup.ext_count
  intro W
  rw [FractionalIdealGroup.count_extension]
  change
    FractionalIdeal.count L W
        (((FractionalIdealGroup.factorization (K := L))
          (FiniteIdeleGroup.valuationVector
            (extension K L a).2) : FractionalIdealGroup L) :
          FractionalIdeal
            (nonZeroDivisors (𝓞 L)) L) =
      ((finitePlaceBelow
          (K := K) W).asIdeal.ramificationIdx' W.asIdeal : ℤ) *
        FractionalIdeal.count K
          (finitePlaceBelow (K := K) W)
          (((FractionalIdealGroup.factorization (K := K))
            (FiniteIdeleGroup.valuationVector a.2) :
              FractionalIdealGroup K) :
            FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K)
  rw [FractionalIdealGroup.count_factorization,
    FractionalIdealGroup.count_factorization]
  exact extension_localOrder K L a W

omit [IsGalois K L] in

theorem idealClass_extension
    (a : IdeleGroup K) :
    idealClass (extension K L a) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (idealClass a) := by
  change
    ClassGroup.mk L
        (fractionalIdeal (extension K L a)) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (ClassGroup.mk K (fractionalIdeal a))
  rw [fractionalIdeal_extension,
    FractionalIdealGroup.classGroup_mk_extension]

omit [IsGalois K L] in

theorem extension_mem_ordinaryIdealClassSubgroup
    {a : IdeleGroup K}
    (ha : a ∈
      integralAtFinitePlaces (K := K) ⊔
        principalSubgroup K) :
    extension K L a ∈
      integralAtFinitePlaces (K := L) ⊔
        principalSubgroup L := by
  change a ∈ ordinaryIdealClassSubgroup at ha
  change extension K L a ∈ ordinaryIdealClassSubgroup
  rw [ordinaryIdealClassSubgroup_eq_ker,
    MonoidHom.mem_ker] at ha ⊢
  rw [idealClass_extension, ha, map_one]

omit [IsGalois K L] in

@[simp]
theorem extension_principalIdele (x : Kˣ) :
    extension K L (principalIdele K x) =
      principalIdele L
        (Units.map (algebraMap K L).toMonoidHom x) := by
  rw [extension, MonoidHom.comp_apply,
    RelativeIdeleGroup.inclusion_principalIdele]
  apply Prod.ext
  · apply Units.ext
    funext W
    change
      infinitePlaceTensorUnitsEquivAbove
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          ((relativeIdeleToLocalData
            (K := K) (L := L)
            (RelativeIdeleGroup.principalIdele K L
              (Units.map (algebraMap K L).toMonoidHom x))).infinite
              (infinitePlaceBelow (K := K) W))
          ⟨W, rfl⟩ =
        algebraMap L W.Completion
          (algebraMap K L (x : K))
    simp only [relativeIdeleToLocalData]
    rw [RelativeIdeleGroup.infiniteComponent_principalIdele]
    rw [
      infinitePlaceTensorUnitsEquivAbove_localFieldIdeleInclusion]
    simp
  · change
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.principalIdele K L
          (Units.map (algebraMap K L).toMonoidHom x))).2 =
        (principalIdele L
          (Units.map (algebraMap K L).toMonoidHom x)).2
    rw [relativeIdeleBaseChangeMulEquiv_finite]
    apply RestrictedProduct.ext
    intro W
    rw [relativeFiniteIdeleToFiniteIdele_apply,
      relativeFiniteTensorPiMulEquiv_apply]
    change
      finitePlaceTensorUnitsEquivAboveAdic
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W)
          ((relativeIdeleToLocalData
            (K := K) (L := L)
            (RelativeIdeleGroup.principalIdele K L
              (Units.map (algebraMap K L).toMonoidHom x))).finite
              (finitePlaceBelow (K := K) W))
          ⟨W, rfl⟩ =
        Units.map (FinitePlace.embedding (K := L) W)
          (Units.map (algebraMap K L).toMonoidHom x)
    simp only [relativeIdeleToLocalData]
    rw [RelativeIdeleGroup.finiteComponent_principalIdele]
    rw [
      finitePlaceTensorUnitsEquivAboveAdic_localFieldIdeleInclusion]

@[simp]
theorem extension_self :
    extension K K = MonoidHom.id (IdeleGroup K) := by
  apply MonoidHom.ext
  intro a
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext W
    change
      infiniteComponent W (extension K K a) =
        infiniteComponent W a
    rw [extension_infiniteComponent]
    dsimp only
    have hmap
        (v : InfinitePlace K)
        (hv : v = W)
        [hov : W.1.LiesOver v.1] :
        Units.map
            (AbsoluteValue.Completion.map v.1 W.1).toMonoidHom
            (infiniteComponent v a) =
          infiniteComponent W a := by
      subst v
      apply Units.ext
      change
        AbsoluteValue.Completion.map W.1 W.1
            (infiniteComponent W a : W.Completion) =
          (infiniteComponent W a : W.Completion)
      exact
        infinitePlaceCompletionMap_self_apply
          (K := K) W
          (infiniteComponent W a : W.Completion)
    exact
      hmap
        (infinitePlaceBelow (K := K) W)
        (infinitePlaceBelow_self (K := K) W)
        (hov := ⟨rfl⟩)
  · apply RestrictedProduct.ext
    intro W
    change
      finiteComponent W (extension K K a) =
        finiteComponent W a
    rw [extension_finiteComponent]
    dsimp only
    have hmap
        (v : HeightOneSpectrum (𝓞 K))
        (hbelow :
          finitePlaceBelow (K := K) W = v)
        (hv : v = W) :
        Units.map
            (finitePlaceAdicCompletionMap K K v
              ⟨W, hbelow⟩).toMonoidHom
            (finiteComponent v a) =
          finiteComponent W a := by
      subst v
      apply Units.ext
      change
        finitePlaceAdicCompletionMap K K W
            ⟨W,
              finitePlaceBelow_self
                (K := K) W⟩
            (finiteComponent W a : W.adicCompletion K) =
          (finiteComponent W a : W.adicCompletion K)
      exact
        finitePlaceAdicCompletionMap_self_apply K W
          (finiteComponent W a : W.adicCompletion K)
    exact
      hmap
        (finitePlaceBelow (K := K) W)
        rfl
        (finitePlaceBelow_self (K := K) W)

theorem extension_comp
    (M : Type w)
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M] [IsGalois M L] :
    (extension M L).comp (extension K M) =
      extension K L := by
  apply MonoidHom.ext
  intro a
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext W
    change
      infiniteComponent W
          (extension M L (extension K M a)) =
        infiniteComponent W (extension K L a)
    rw [extension_infiniteComponent,
      extension_infiniteComponent]
    dsimp only
    rw [extension_infiniteComponent]
    dsimp only
    let V := infinitePlaceBelow (K := M) W
    let v := infinitePlaceBelow (K := K) W
    have hmap
        (v' : InfinitePlace K)
        (hv' : v' = v)
        [hVv : V.1.LiesOver v'.1]
        [hWV : W.1.LiesOver V.1]
        [hWv : W.1.LiesOver v.1] :
        Units.map
            (AbsoluteValue.Completion.map V.1 W.1).toMonoidHom
            (Units.map
              (AbsoluteValue.Completion.map v'.1 V.1).toMonoidHom
              (infiniteComponent v' a)) =
          Units.map
            (AbsoluteValue.Completion.map v.1 W.1).toMonoidHom
            (infiniteComponent v a) := by
      subst v'
      apply Units.ext
      change
        AbsoluteValue.Completion.map V.1 W.1
            (AbsoluteValue.Completion.map v.1 V.1
              (infiniteComponent v a : v.Completion)) =
          AbsoluteValue.Completion.map v.1 W.1
            (infiniteComponent v a : v.Completion)
      exact
        infinitePlaceCompletionMap_comp_apply
          (K := K) (L := L) (M := M) W
          (infiniteComponent v a : v.Completion)
    exact
      hmap
        (infinitePlaceBelow (K := K) V)
        (infinitePlaceBelow_infinitePlaceBelow
          (K := K) (M := M) (L := L) W)
        (hVv := ⟨rfl⟩)
        (hWV := ⟨rfl⟩)
        (hWv := ⟨rfl⟩)
  · apply RestrictedProduct.ext
    intro W
    change
      finiteComponent W
          (extension M L (extension K M a)) =
        finiteComponent W (extension K L a)
    rw [extension_finiteComponent,
      extension_finiteComponent]
    dsimp only
    rw [extension_finiteComponent]
    dsimp only
    let V := finitePlaceBelow (K := M) W
    let v := finitePlaceBelow (K := K) W
    have hmap
        (v' : HeightOneSpectrum (𝓞 K))
        (hv' : v' = v)
        (hV : finitePlaceBelow (K := K) V = v')
        (hWV : finitePlaceBelow (K := M) W = V)
        (hWv : finitePlaceBelow (K := K) W = v) :
        Units.map
            (finitePlaceAdicCompletionMap M L V
              ⟨W, hWV⟩).toMonoidHom
            (Units.map
              (finitePlaceAdicCompletionMap K M v'
                ⟨V, hV⟩).toMonoidHom
              (finiteComponent v' a)) =
          Units.map
            (finitePlaceAdicCompletionMap K L v
              ⟨W, hWv⟩).toMonoidHom
            (finiteComponent v a) := by
      subst v'
      apply Units.ext
      change
        finitePlaceAdicCompletionMap M L V ⟨W, hWV⟩
            (finitePlaceAdicCompletionMap K M v ⟨V, hV⟩
              (finiteComponent v a : v.adicCompletion K)) =
          finitePlaceAdicCompletionMap K L v ⟨W, hWv⟩
            (finiteComponent v a : v.adicCompletion K)
      exact
        finitePlaceAdicCompletionMap_comp
          K L (M := M) v V W
          hV hWV hWv
          (finiteComponent v a : v.adicCompletion K)
    exact
      hmap
        (finitePlaceBelow (K := K) V)
        (finitePlaceBelow_finitePlaceBelow
          (K := K) (M := M) (L := L) W)
        rfl rfl rfl

end IdeleGroup

noncomputable def ideleClassExtension :
    IdeleClassGroup K →* IdeleClassGroup L :=
  QuotientGroup.map
    (IdeleGroup.principalSubgroup K)
    (IdeleGroup.principalSubgroup L)
    (IdeleGroup.extension K L)
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ⟨Units.map (algebraMap K L).toMonoidHom x,
          (IdeleGroup.extension_principalIdele K L x).symm⟩)

omit [IsGalois K L] in
@[simp]
theorem ideleClassExtension_mk (a : IdeleGroup K) :
    ideleClassExtension K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (IdeleGroup.extension K L a) :=
  rfl

@[simp]
theorem ideleClassExtension_self :
    ideleClassExtension K K =
      MonoidHom.id (IdeleClassGroup K) := by
  apply MonoidHom.ext
  intro c
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    ideleClassExtension K K
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a
  rw [ideleClassExtension_mk,
    IdeleGroup.extension_self]
  rfl

theorem ideleClassExtension_comp
    (M : Type w)
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M] [IsGalois M L] :
    (ideleClassExtension M L).comp
        (ideleClassExtension K M) =
      ideleClassExtension K L := by
  apply MonoidHom.ext
  intro c
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    ideleClassExtension M L
        (ideleClassExtension K M
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      ideleClassExtension K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)
  rw [ideleClassExtension_mk,
    ideleClassExtension_mk,
    ideleClassExtension_mk]
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (((IdeleGroup.extension M L).comp
          (IdeleGroup.extension K M)) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (IdeleGroup.extension K L a)
  rw [IdeleGroup.extension_comp]
end
end


-- GaloisCohomology.Kummer.Concrete.ExtensionRoundTrip
section
noncomputable section

namespace KummerTheory

variable {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]

theorem kummerRootSet_finiteKummerRadicalSubgroup_le
    (E : IntermediateField K Omega) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    kummerRootSet (K := K) (Omega := Omega) n
        (finiteKummerRadicalSubgroup (K := K) (L := E) n) ⊆ E := by
  intro beta hbeta
  have hbeta_ne : beta ≠ 0 :=
    kummerRootSet_ne_zero n
      (finiteKummerRadicalSubgroup (K := K) (L := E) n) hbeta
  obtain ⟨a, hbeta_pow⟩ := hbeta
  obtain ⟨gamma, hgamma_pow⟩ := a.property
  let gammaOmega : Omegaˣ := Units.map E.val.toMonoidHom gamma
  let betaUnit : Omegaˣ := Units.mk0 beta hbeta_ne
  have hbetaUnit_pow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K Omega).toMonoidHom a.1 := by
    apply Units.ext
    exact hbeta_pow
  have hgammaOmega_pow : gammaOmega ^ (n : ℕ) =
      Units.map (algebraMap K Omega).toMonoidHom a.1 := by
    apply Units.ext
    exact congrArg E.val (congrArg Units.val hgamma_pow)
  have hratio_pow : (betaUnit / gammaOmega) ^ (n : ℕ) = 1 := by
    rw [div_pow, hbetaUnit_pow, hgammaOmega_pow]
    exact div_self' _
  let hbase : NthRootsOfUnityInBase (K := K) (L := Omega) n :=
    nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := Omega) n hmu
  obtain ⟨zeta, hzeta⟩ := hbase (betaUnit / gammaOmega) hratio_pow
  have hbeta_eq : betaUnit =
      Units.map (algebraMap K Omega).toMonoidHom zeta * gammaOmega := by
    rw [hzeta]
    exact (div_mul_cancel betaUnit gammaOmega).symm
  have hbeta_val := congrArg Units.val hbeta_eq
  change (betaUnit : Omega) ∈ E
  rw [hbeta_val]
  exact E.mul_mem (E.algebraMap_mem (zeta : K)) gamma.1.property

theorem kummerRadicalExtension_finiteKummerRadicalSubgroup_le
    (E : IntermediateField K Omega) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    kummerRadicalExtension (K := K) (Omega := Omega) n
        (finiteKummerRadicalSubgroup (K := K) (L := E) n) ≤ E := by
  exact IntermediateField.adjoin_le_iff.mpr
    (kummerRootSet_finiteKummerRadicalSubgroup_le E n hmu)

theorem le_kummerRadicalExtension_finiteKummerRadicalSubgroup
    (E : IntermediateField K Omega)
    [IsGalois K E] [IsMulCommutative Gal(E/K)]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1) :
    E ≤ kummerRadicalExtension (K := K) (Omega := Omega) n
      (finiteKummerRadicalSubgroup (K := K) (L := E) n) := by
  let R : IntermediateField K Omega :=
    kummerRadicalExtension (K := K) (Omega := Omega) n
      (finiteKummerRadicalSubgroup (K := K) (L := E) n)
  have hgeneration :
      IntermediateField.adjoin K
        (finiteKummerRootSet (K := K) (L := E) n) = ⊤ :=
    kummerRootSet_adjoin_eq_top
      (K := K) (Ω := E) n hmu hexponent
  have hroot_subset :
      finiteKummerRootSet (K := K) (L := E) n ⊆ R.comap E.val := by
    intro beta hbeta
    change (beta : Omega) ∈ R
    apply IntermediateField.subset_adjoin K
      (kummerRootSet (K := K) (Omega := Omega) n
        (finiteKummerRadicalSubgroup (K := K) (L := E) n))
    obtain ⟨hbeta_ne, a, hbeta_pow⟩ := hbeta
    let betaUnit : Eˣ := Units.mk0 beta hbeta_ne
    have ha : a ∈ finiteKummerRadicalSubgroup (K := K) (L := E) n := by
      refine ⟨betaUnit, ?_⟩
      apply Units.ext
      exact hbeta_pow
    refine ⟨⟨a, ha⟩, ?_⟩
    exact congrArg E.val hbeta_pow
  have htop_le : (⊤ : IntermediateField K E) ≤ R.comap E.val := by
    rw [← hgeneration]
    exact IntermediateField.adjoin_le_iff.mpr hroot_subset
  intro x hx
  let xE : E := ⟨x, hx⟩
  exact htop_le (Set.mem_univ xE)

theorem kummerRadicalExtension_finiteKummerRadicalSubgroup_eq
    (E : IntermediateField K Omega)
    [IsGalois K E] [IsMulCommutative Gal(E/K)]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1) :
    kummerRadicalExtension (K := K) (Omega := Omega) n
        (finiteKummerRadicalSubgroup (K := K) (L := E) n) = E := by
  apply le_antisymm
  · exact kummerRadicalExtension_finiteKummerRadicalSubgroup_le E n hmu
  · exact le_kummerRadicalExtension_finiteKummerRadicalSubgroup
      E n hmu hexponent

end KummerTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleClassBaseChange
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

theorem relativeIdelePrincipalSubgroup_map_baseChange :
    (RelativeIdeleGroup.principalSubgroup K L).map
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)).toMonoidHom =
      IdeleGroup.principalSubgroup L := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    rw [← hx]
    exact
      ⟨x,
        (relativeIdeleBaseChangeMulEquiv_principalIdele
          (K := K) (L := L) x).symm⟩
  · rintro ⟨x, rfl⟩
    refine
      ⟨RelativeIdeleGroup.principalIdele K L x,
        ⟨x, rfl⟩, ?_⟩
    exact
      relativeIdeleBaseChangeMulEquiv_principalIdele
        (K := K) (L := L) x

noncomputable def relativeIdeleClassBaseChangeMulEquiv :
    RelativeIdeleGroup.ClassGroup K L ≃*
      IdeleClassGroup L :=
  QuotientGroup.congr
    (RelativeIdeleGroup.principalSubgroup K L)
    (IdeleGroup.principalSubgroup L)
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L))
    (relativeIdelePrincipalSubgroup_map_baseChange
      (K := K) (L := L))

@[simp]
theorem relativeIdeleClassBaseChangeMulEquiv_mk
    (z : RelativeIdeleGroup K L) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L)
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) z) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z) :=
  rfl

@[simp]
theorem relativeIdeleClassBaseChangeMulEquiv_classInclusion
    (c : IdeleClassGroup K) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.classInclusion K L c) =
      ideleClassExtension K L c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  rfl

theorem relativeIdeleClassBaseChange_comp_classInclusion :
    (relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L)).toMonoidHom.comp
      (RelativeIdeleGroup.classInclusion K L) =
        ideleClassExtension K L := by
  ext c
  exact
    relativeIdeleClassBaseChangeMulEquiv_classInclusion
      (K := K) (L := L) c
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNorm
section
open scoped NumberField
open NumberField

noncomputable section

namespace IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

noncomputable def norm :
    IdeleGroup L →* IdeleGroup K :=
  (RelativeIdeleGroup.norm K L).comp
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)).symm.toMonoidHom

@[simp]
theorem norm_relativeIdeleBaseChangeMulEquiv
    (z : RelativeIdeleGroup K L) :
    norm K L
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z) =
      RelativeIdeleGroup.norm K L z := by
  simp [norm]

@[simp]
theorem norm_principalIdele
    (x : Lˣ) :
    norm K L (principalIdele L x) =
      principalIdele K (Units.map (Algebra.norm K) x) := by
  rw [← relativeIdeleBaseChangeMulEquiv_principalIdele
    (K := K) (L := L) x]
  rw [norm_relativeIdeleBaseChangeMulEquiv,
    RelativeIdeleGroup.norm_principalIdele]

end IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

noncomputable def ideleClassNorm :
    IdeleClassGroup L →* IdeleClassGroup K :=
  QuotientGroup.map
    (IdeleGroup.principalSubgroup L)
    (IdeleGroup.principalSubgroup K)
    (IdeleGroup.norm K L)
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ⟨Units.map (Algebra.norm K) x,
          (IdeleGroup.norm_principalIdele K L x).symm⟩)

noncomputable abbrev OrdinaryIdeleClass.normToBase :
    IdeleClassGroup L →* IdeleClassGroup K := ideleClassNorm K L

@[simp]
theorem ideleClassNorm_mk
    (a : IdeleGroup L) :
    ideleClassNorm K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L a) :=
  rfl
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.NormComparison
section
open scoped NumberField
open NumberField

noncomputable section

namespace RelativeIdeleGroup

universe u v w

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [NumberField K]
    [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [FiniteDimensional K L] [FiniteDimensional K M]

noncomputable def classEmbedding
    (f : L →ₐ[K] M) :
    RelativeIdeleGroup.ClassGroup K L →*
      RelativeIdeleGroup.ClassGroup K M :=
  QuotientGroup.map
    (RelativeIdeleGroup.principalSubgroup K L)
    (RelativeIdeleGroup.principalSubgroup K M)
    (RelativeIdeleGroup.ideleEmbedding f)
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨Units.map f x, ?_⟩
      apply Units.ext
      rfl)

omit [FiniteDimensional K L] [FiniteDimensional K M] in
@[simp]
theorem classEmbedding_mk
    (f : L →ₐ[K] M)
    (a : RelativeIdeleGroup K L) :
    classEmbedding f
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (RelativeIdeleGroup.ideleEmbedding f a) :=
  rfl

theorem classInclusion_ideleClassNorm_eq_prod_conjugates
    [IsGalois K L]
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classInclusion K L
        (RelativeIdeleGroup.classNorm K L c) =
      ∏ σ : L ≃ₐ[K] L, σ • c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        (RelativeIdeleGroup.inclusion K L
          (RelativeIdeleGroup.norm K L a)) =
      ∏ σ : L ≃ₐ[K] L,
        QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L)
          (σ • a)
  rw [RelativeIdeleGroup.inclusion_norm_eq_prod_conjugates]
  exact map_prod
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L))
    (fun σ : L ≃ₐ[K] L => σ • a)
    Finset.univ

variable [Algebra L M] [IsScalarTower K L M] [IsGalois K M]

local instance fixingSubextensionQuotientFintype :
    Fintype
      ((M ≃ₐ[K] M) ⧸
        RelativeIdeleGroup.fixingSubextension
          (K := K) (L := L) (M := M)) :=
  Fintype.ofFinite _

theorem classInclusion_ideleClassNorm_eq_prod_embeddings
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classInclusion K M
        (RelativeIdeleGroup.classNorm K L c) =
      ∏ f : L →ₐ[K] M,
        RelativeIdeleGroup.classEmbedding f c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (RelativeIdeleGroup.inclusion K M
          (RelativeIdeleGroup.norm K L a)) =
      ∏ f : L →ₐ[K] M,
        QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K M)
          (RelativeIdeleGroup.ideleEmbedding f a)
  rw [RelativeIdeleGroup.inclusion_norm_eq_prod_embeddings]
  exact map_prod
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K M))
    (fun f : L →ₐ[K] M =>
      RelativeIdeleGroup.ideleEmbedding f a)
    Finset.univ

theorem classInclusion_ideleClassNorm_eq_prod_galoisCosets
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classInclusion K M
        (RelativeIdeleGroup.classNorm K L c) =
      ∏ q :
          (M ≃ₐ[K] M) ⧸
            RelativeIdeleGroup.fixingSubextension
              (K := K) (L := L) (M := M),
        RelativeIdeleGroup.classEmbedding
          (RelativeIdeleGroup.cosetEquivEmbedding q) c := by
  calc
    RelativeIdeleGroup.classInclusion K M
        (RelativeIdeleGroup.classNorm K L c) =
        ∏ f : L →ₐ[K] M,
          RelativeIdeleGroup.classEmbedding f c :=
      RelativeIdeleGroup.classInclusion_ideleClassNorm_eq_prod_embeddings c
    _ =
        ∏ q :
            (M ≃ₐ[K] M) ⧸
              RelativeIdeleGroup.fixingSubextension
                (K := K) (L := L) (M := M),
          RelativeIdeleGroup.classEmbedding
            (RelativeIdeleGroup.cosetEquivEmbedding q) c := by
      exact
        ((RelativeIdeleGroup.cosetEquivEmbedding
          (K := K) (L := L) (M := M)).prod_comp
            (fun f ↦ RelativeIdeleGroup.classEmbedding f c)).symm

end RelativeIdeleGroup

variable
    {K L : Type*}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]

omit [IsGalois K L] in

@[simp]
theorem ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
    (c : RelativeIdeleGroup.ClassGroup K L) :
    OrdinaryIdeleClass.normToBase K L
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) c) =
      RelativeIdeleGroup.classNorm K L c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) a)) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K L a)
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv]

omit [IsGalois K L] in

theorem ordinaryIdeleClassNorm_range_eq_relative :
    (OrdinaryIdeleClass.normToBase K L).range =
      (RelativeIdeleGroup.classNorm K L).range := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    refine
      ⟨(relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L)).symm d, ?_⟩
    simpa using
      (ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
        (K := K) (L := L)
        ((relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L)).symm d)).symm
  · rintro ⟨d, rfl⟩
    exact
      ⟨relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) d,
        ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
          (K := K) (L := L) d⟩
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.AlgEquiv
section
open scoped NumberField TensorProduct
open NumberField
open IsDedekindDomain

noncomputable section

open RelativeIdeleGroup.Cohomology

universe u v w

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [Field M] [Algebra K M]

noncomputable def relativeAdeleCongr
    (e : L ≃ₐ[K] M) :
    RelativeAdeleRing K L ≃ₐ[
      NumberField.AdeleRing (𝓞 K) K]
      RelativeAdeleRing K M :=
  Algebra.TensorProduct.congr AlgEquiv.refl e

@[simp]
theorem relativeAdeleCongr_tmul
    (e : L ≃ₐ[K] M)
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L) :
    relativeAdeleCongr (K := K) e (a ⊗ₜ[K] x) =
      a ⊗ₜ[K] e x :=
  rfl

noncomputable def relativeIdeleCongr
    (e : L ≃ₐ[K] M) :
    RelativeIdeleGroup K L ≃*
      RelativeIdeleGroup K M :=
  Units.mapEquiv
    (relativeAdeleCongr (K := K) e).toMulEquiv

@[simp]
theorem relativeIdeleCongr_coe
    (e : L ≃ₐ[K] M)
    (a : RelativeIdeleGroup K L) :
    ((relativeIdeleCongr (K := K) e a :
        RelativeIdeleGroup K M) :
      RelativeAdeleRing K M) =
        relativeAdeleCongr (K := K) e
          (a : RelativeAdeleRing K L) :=
  rfl

theorem relativeIdeleCongr_eq_smul
    (σ : L ≃ₐ[K] L)
    (a : RelativeIdeleGroup K L) :
    relativeIdeleCongr (K := K) σ a = σ • a :=
  rfl

@[simp]
theorem relativeIdeleCongr_principalIdele
    (e : L ≃ₐ[K] M)
    (x : Lˣ) :
    relativeIdeleCongr (K := K) e
        (RelativeIdeleGroup.principalIdele K L x) =
      RelativeIdeleGroup.principalIdele K M
        (Units.mapEquiv e.toMulEquiv x) := by
  apply Units.ext
  change
    relativeAdeleCongr (K := K) e
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] (x : L)) =
      (1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] e (x : L)
  rfl

theorem relativeIdelePrincipalSubgroup_map_congr
    (e : L ≃ₐ[K] M) :
    (RelativeIdeleGroup.principalSubgroup K L).map
        (relativeIdeleCongr (K := K) e) =
      RelativeIdeleGroup.principalSubgroup K M := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    rw [← hx]
    exact
      ⟨Units.mapEquiv e.toMulEquiv x,
        (relativeIdeleCongr_principalIdele
          (K := K) e x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ :=
      (Units.mapEquiv e.toMulEquiv).surjective y
    exact
      ⟨RelativeIdeleGroup.principalIdele K L x,
        ⟨x, rfl⟩,
        relativeIdeleCongr_principalIdele
          (K := K) e x⟩

noncomputable def relativeIdeleClassCongr
    (e : L ≃ₐ[K] M) :
    RelativeIdeleGroup.ClassGroup K L ≃*
      RelativeIdeleGroup.ClassGroup K M :=
  QuotientGroup.congr
    (RelativeIdeleGroup.principalSubgroup K L)
    (RelativeIdeleGroup.principalSubgroup K M)
    (relativeIdeleCongr (K := K) e)
    (relativeIdelePrincipalSubgroup_map_congr
      (K := K) e)

@[simp]
theorem relativeIdeleClassCongr_mk
    (e : L ≃ₐ[K] M)
    (a : RelativeIdeleGroup K L) :
    relativeIdeleClassCongr (K := K) e
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (relativeIdeleCongr (K := K) e a) :=
  rfl

theorem RelativeIdeleGroup.classEmbedding_relativeIdeleClassCongr
    {N : Type*} [Field N] [Algebra K N]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [FiniteDimensional K N]
    (e : L ≃ₐ[K] M)
    (f : M →ₐ[K] N)
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classEmbedding f
        (relativeIdeleClassCongr (K := K) e c) =
      RelativeIdeleGroup.classEmbedding
        (f.comp e.toAlgHom) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    RelativeIdeleGroup.classEmbedding f
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K M)
          (relativeIdeleCongr (K := K) e a)) =
      RelativeIdeleGroup.classEmbedding
        (f.comp e.toAlgHom)
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a)
  rw [RelativeIdeleGroup.classEmbedding_mk,
    RelativeIdeleGroup.classEmbedding_mk]
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K N))
  apply Units.ext
  change
    RelativeIdeleGroup.adeleEmbedding f
        (relativeAdeleCongr (K := K) e
          (a : RelativeAdeleRing K L)) =
      RelativeIdeleGroup.adeleEmbedding
        (f.comp e.toAlgHom)
        (a : RelativeAdeleRing K L)
  induction (a : RelativeAdeleRing K L) using
      TensorProduct.inductionOn with
  | tmul x y =>
      simp only [relativeAdeleCongr_tmul,
        RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul,
        AlgHom.coe_comp, Function.comp_apply]
      rfl
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy

@[simp]
theorem relativeIdeleCongr_norm
    (e : L ≃ₐ[K] M)
    (a : RelativeIdeleGroup K L) :
    RelativeIdeleGroup.norm K M
        (relativeIdeleCongr (K := K) e a) =
      RelativeIdeleGroup.norm K L a := by
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := K)).injective
  simp only [RelativeIdeleGroup.norm,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  apply Units.ext
  change
    Algebra.norm
        (NumberField.AdeleRing (𝓞 K) K)
        (relativeAdeleCongr (K := K) e
          (a : RelativeAdeleRing K L)) =
      Algebra.norm
        (NumberField.AdeleRing (𝓞 K) K)
        (a : RelativeAdeleRing K L)
  exact
    Algebra.norm_eq_of_algEquiv
      (relativeAdeleCongr (K := K) e)
      (a : RelativeAdeleRing K L)

section Norm

variable [FiniteDimensional K L] [FiniteDimensional K M]

@[simp]
theorem relativeIdeleClassCongr_ideleClassNorm
    (e : L ≃ₐ[K] M)
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classNorm K M
        (relativeIdeleClassCongr (K := K) e c) =
      RelativeIdeleGroup.classNorm K L c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K M
          (relativeIdeleCongr (K := K) e a)) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K L a)
  rw [relativeIdeleCongr_norm (K := K) e a]

theorem ideleClassNorm_range_algEquiv
    (e : L ≃ₐ[K] M) :
    (RelativeIdeleGroup.classNorm K M).range =
      (RelativeIdeleGroup.classNorm K L).range := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    refine
      ⟨(relativeIdeleClassCongr
          (K := K) e).symm d, ?_⟩
    have h :=
      relativeIdeleClassCongr_ideleClassNorm
        (K := K) e
        ((relativeIdeleClassCongr
          (K := K) e).symm d)
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm
  · rintro ⟨d, rfl⟩
    exact
      ⟨relativeIdeleClassCongr (K := K) e d,
        relativeIdeleClassCongr_ideleClassNorm
          (K := K) e d⟩

theorem ideleClassNorm_index_algEquiv
    (e : L ≃ₐ[K] M) :
    (RelativeIdeleGroup.classNorm K M).range.index =
      (RelativeIdeleGroup.classNorm K L).range.index := by
  rw [ideleClassNorm_range_algEquiv
    (K := K) e]

end Norm

section Absolute

variable
    {K : Type u} {M : Type w}
    [Field K] [NumberField K] [Algebra ℚ K]
    [Field M] [NumberField M] [Algebra ℚ M]

noncomputable def adeleCongr
    (e : K ≃ₐ[ℚ] M) :
    NumberField.AdeleRing (𝓞 K) K ≃+*
      NumberField.AdeleRing (𝓞 M) M :=
  (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).symm |>.trans
    ((relativeAdeleCongr (K := ℚ) e).toRingEquiv.trans
      (relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)))

theorem relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
    (e : K ≃ₐ[ℚ] M)
    (z : RelativeAdeleRing ℚ K) :
    relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)
        (relativeAdeleCongr (K := ℚ) e z) =
      adeleCongr e
        (relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) z) := by
  change
    relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)
        (relativeAdeleCongr (K := ℚ) e z) =
      relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)
        (relativeAdeleCongr (K := ℚ) e
          ((relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := K)).symm
            (relativeAdeleBaseChangeRingEquiv
              (K := ℚ) (L := K) z)))
  rw [RingEquiv.symm_apply_apply]

@[simp]
theorem adeleCongr_algebraMap
    (e : K ≃ₐ[ℚ] M)
    (x : K) :
    adeleCongr e
        (algebraMap K
          (NumberField.AdeleRing (𝓞 K) K) x) =
      algebraMap M
        (NumberField.AdeleRing (𝓞 M) M) (e x) := by
  have hx :
      (relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K)).symm
          (algebraMap K
            (NumberField.AdeleRing (𝓞 K) K) x) =
        (1 : NumberField.AdeleRing (𝓞 ℚ) ℚ) ⊗ₜ[ℚ] x := by
    apply
      (relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := K)).injective
    rw [RingEquiv.apply_symm_apply,
      relativeAdeleBaseChangeRingEquiv_fieldInclusion]
  change
    relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)
        (relativeAdeleCongr (K := ℚ) e
          ((relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := K)).symm
              (algebraMap K
                (NumberField.AdeleRing (𝓞 K) K) x))) =
      algebraMap M
        (NumberField.AdeleRing (𝓞 M) M) (e x)
  rw [hx, relativeAdeleCongr_tmul,
    relativeAdeleBaseChangeRingEquiv_fieldInclusion]

noncomputable def finitePlaceCongr
    (e : K ≃ₐ[ℚ] M) :
    HeightOneSpectrum (𝓞 K) ≃
      HeightOneSpectrum (𝓞 M) :=
  HeightOneSpectrum.equivOfRingEquiv
    (NumberField.RingOfIntegers.mapRingEquiv
      e.toRingEquiv)

omit [NumberField K] [NumberField M] in
@[simp]
theorem finitePlaceCongr_asIdeal
    (e : K ≃ₐ[ℚ] M)
    (v : HeightOneSpectrum (𝓞 K)) :
    (finitePlaceCongr e v).asIdeal =
      v.asIdeal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          e.toRingEquiv) := by
  ext x
  exact Ideal.symm_apply_mem_of_equiv_iff

theorem finitePlaceBelow_eq_finitePlaceCongr_symm
    (e : K ≃ₐ[ℚ] M)
    (W : HeightOneSpectrum (𝓞 M)) :
    letI : Algebra K M := e.toRingHom.toAlgebra
    finitePlaceBelow (K := K) W =
      (finitePlaceCongr e).symm W := by
  apply HeightOneSpectrum.ext
  rfl

noncomputable def finitePlaceAdicCompletionCongrHom
    (e : K ≃ₐ[ℚ] M)
    (W : HeightOneSpectrum (𝓞 M)) :
    ((finitePlaceCongr e).symm W).adicCompletion K →+*
      W.adicCompletion M := by
  letI : Algebra K M := e.toRingHom.toAlgebra
  exact
    finitePlaceAdicCompletionMap K M
      ((finitePlaceCongr e).symm W)
      ⟨W, finitePlaceBelow_eq_finitePlaceCongr_symm e W⟩

theorem adeleCongr_finiteComponent
    (e : K ≃ₐ[ℚ] M)
    (a : NumberField.AdeleRing (𝓞 K) K)
    (W : HeightOneSpectrum (𝓞 M)) :
    (adeleCongr e a).2 W =
      finitePlaceAdicCompletionCongrHom e W
        (a.2 ((finitePlaceCongr e).symm W)) := by
  let : Algebra K M := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ K M :=
    IsScalarTower.of_algHom e.toAlgHom
  let componentK :=
    (finiteAdeleComponentAlgHom
      ((finitePlaceCongr e).symm W)).toAddMonoidHom
  let componentM :=
    (finiteAdeleComponentAlgHom W).toAddMonoidHom
  change
    componentM (adeleCongr e a) =
      finitePlaceAdicCompletionCongrHom e W
        (componentK a)
  let z :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).symm a
  have ha :
      relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) z = a :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).apply_symm_apply a
  rw [← ha]
  have htransport :
      componentM
        (relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)
        (relativeAdeleCongr (K := ℚ) e z)) =
        componentM
          (adeleCongr e
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := K) z)) :=
    congrArg
      componentM
      (relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
        e z)
  rw [← htransport]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul b x =>
      let w : HeightOneSpectrum (𝓞 K) :=
        (finitePlaceCongr e).symm W
      have hW :
          finitePlaceBelow (K := K) W = w := by
        exact finitePlaceBelow_eq_finitePlaceCongr_symm e W
      have hq :
          finitePlaceBelow (K := ℚ) w =
            finitePlaceBelow (K := ℚ) W := by
        rw [← hW, finitePlaceBelow_finitePlaceBelow]
      have hcomponent
          (q' : HeightOneSpectrum (𝓞 ℚ))
          (hq' :
            q' = finitePlaceBelow (K := ℚ) W)
          (hwq :
            finitePlaceBelow (K := ℚ) w = q') :
          finitePlaceAdicCompletionMap ℚ M
                (finitePlaceBelow (K := ℚ) W) ⟨W, rfl⟩
                (b.2 (finitePlaceBelow (K := ℚ) W)) *
              algebraMap M (W.adicCompletion M) (e x) =
            finitePlaceAdicCompletionMap K M w ⟨W, hW⟩
              (finitePlaceAdicCompletionMap ℚ K q'
                    ⟨w, hwq⟩ (b.2 q') *
                algebraMap K (w.adicCompletion K) x) := by
        subst q'
        have hx :
            finitePlaceAdicCompletionMap K M w ⟨W, hW⟩
                (algebraMap K (w.adicCompletion K) x) =
              algebraMap M (W.adicCompletion M) (e x) := by
          change
            finitePlaceAdicCompletionMap K M w ⟨W, hW⟩
                (x : w.adicCompletion K) =
              (e x : W.adicCompletion M)
          exact
            finitePlaceAdicCompletionMap_coe K M w
              ⟨W, hW⟩ x
        rw [map_mul,
          finitePlaceAdicCompletionMap_comp ℚ M (M := K)
            (finitePlaceBelow (K := ℚ) W) w W
            hwq hW rfl,
          hx]
      rw [relativeAdeleCongr_tmul]
      change
        (relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := M)
          (b ⊗ₜ[ℚ] e x)).2 W =
          finitePlaceAdicCompletionCongrHom e W
            ((relativeAdeleBaseChangeRingEquiv
              (K := ℚ) (L := K)
              (b ⊗ₜ[ℚ] x)).2 w)
      rw [
        relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul,
        relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul]
      change
        finitePlaceAdicCompletionMap ℚ M
              (finitePlaceBelow (K := ℚ) W) ⟨W, rfl⟩
              (b.2 (finitePlaceBelow (K := ℚ) W)) *
            algebraMap M (W.adicCompletion M) (e x) =
          finitePlaceAdicCompletionMap K M w ⟨W, hW⟩
            (finitePlaceAdicCompletionMap ℚ K
                  (finitePlaceBelow (K := ℚ) w) ⟨w, rfl⟩
                  (b.2 (finitePlaceBelow (K := ℚ) w)) *
              algebraMap K (w.adicCompletion K) x)
      exact hcomponent
        (finitePlaceBelow (K := ℚ) w) hq rfl

noncomputable def ideleCongr
    (e : K ≃ₐ[ℚ] M) :
    IdeleGroup K ≃* IdeleGroup M :=
  (IdeleGroup.equivAdeleRingUnits (K := K)).trans
    ((Units.mapEquiv (adeleCongr e).toMulEquiv).trans
      (IdeleGroup.equivAdeleRingUnits (K := M)).symm)

theorem relativeIdeleBaseChangeMulEquiv_relativeIdeleCongr
    (e : K ≃ₐ[ℚ] M)
    (a : RelativeIdeleGroup ℚ K) :
    relativeIdeleBaseChangeMulEquiv
        (K := ℚ) (L := M)
        (relativeIdeleCongr (K := ℚ) e a) =
      ideleCongr e
        (relativeIdeleBaseChangeMulEquiv
          (K := ℚ) (L := K) a) := by
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := M)).injective
  rw [relativeIdeleBaseChangeMulEquiv_eq_ringUnits]
  simp only [ideleCongr, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply,
    relativeIdeleBaseChangeMulEquiv_eq_ringUnits]
  apply Units.ext
  exact
    relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
      e (a : RelativeAdeleRing ℚ K)

theorem relativeIdeleBaseChangeMulEquiv_smul_congr
    {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (σ : E ≃ₐ[ℚ] E)
    (a : RelativeIdeleGroup ℚ E) :
    relativeIdeleBaseChangeMulEquiv
        (K := ℚ) (L := E) (σ • a) =
      ideleCongr σ
        (relativeIdeleBaseChangeMulEquiv
          (K := ℚ) (L := E) a) := by
  rw [← relativeIdeleCongr_eq_smul (K := ℚ) σ a]
  exact
    relativeIdeleBaseChangeMulEquiv_relativeIdeleCongr
      σ a

@[simp]
theorem ideleCongr_finiteComponent
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K)
    (W : HeightOneSpectrum (𝓞 M)) :
    IdeleGroup.finiteComponent W (ideleCongr e a) =
      Units.map
        (finitePlaceAdicCompletionCongrHom e W).toMonoidHom
        (IdeleGroup.finiteComponent
          ((finitePlaceCongr e).symm W) a) := by
  apply Units.ext
  exact
    adeleCongr_finiteComponent e
      (((IdeleGroup.equivAdeleRingUnits
        (K := K) a :
          (NumberField.AdeleRing (𝓞 K) K)ˣ) :
        NumberField.AdeleRing (𝓞 K) K))
      W

omit [NumberField K] in
private theorem finitePlaceCongr_ramificationIdx
    (e : K ≃ₐ[ℚ] M)
    (W : HeightOneSpectrum (𝓞 M)) :
    letI : Algebra K M := e.toRingHom.toAlgebra
    ((finitePlaceCongr e).symm W).asIdeal.ramificationIdx'
        W.asIdeal = 1 := by
  let : Algebra K M := e.toRingHom.toAlgebra
  let w : HeightOneSpectrum (𝓞 K) :=
    (finitePlaceCongr e).symm W
  have hmap :
      w.asIdeal.map (algebraMap (𝓞 K) (𝓞 M)) =
        W.asIdeal := by
    change
      w.asIdeal.map
          (NumberField.RingOfIntegers.mapRingEquiv
            e.toRingEquiv) =
        W.asIdeal
    rw [← finitePlaceCongr_asIdeal e w]
    simp [w]
  rw [← hmap]
  exact
    Ideal.ramificationIdx'_map_self_eq_one
      (p := w.asIdeal)
      (by rw [hmap]; exact W.isPrime.ne_top)
      (by rw [hmap]; exact W.ne_bot)

theorem ideleCongr_localOrder
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K)
    (W : HeightOneSpectrum (𝓞 M)) :
    (FiniteIdeleGroup.localOrder W
        (IdeleGroup.finiteComponent W
          (ideleCongr e a))).toAdd =
      (FiniteIdeleGroup.localOrder
        ((finitePlaceCongr e).symm W)
        (IdeleGroup.finiteComponent
          ((finitePlaceCongr e).symm W) a)).toAdd := by
  let : Algebra K M := e.toRingHom.toAlgebra
  let w : HeightOneSpectrum (𝓞 K) :=
    (finitePlaceCongr e).symm W
  have hW :
      finitePlaceBelow (K := K) W = w :=
    finitePlaceBelow_eq_finitePlaceCongr_symm e W
  rw [ideleCongr_finiteComponent]
  have hr :
      w.asIdeal.ramificationIdx' W.asIdeal = 1 :=
    finitePlaceCongr_ramificationIdx e W
  change
    (FiniteIdeleGroup.localOrder W
      (Units.map
        (finitePlaceAdicCompletionMap K M w ⟨W, hW⟩).toMonoidHom
        (IdeleGroup.finiteComponent w a))).toAdd =
      (FiniteIdeleGroup.localOrder w
        (IdeleGroup.finiteComponent w a)).toAdd
  simpa only [hr, Nat.cast_one, one_mul] using
    localOrder_finitePlaceAdicCompletionMap K M w
      ⟨W, hW⟩
      (IdeleGroup.finiteComponent w a)

theorem ideleCongr_mem_integralAtFinitePlaces_iff
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    ideleCongr e a ∈
        IdeleGroup.integralAtFinitePlaces (K := M) ↔
      a ∈ IdeleGroup.integralAtFinitePlaces (K := K) := by
  change
    (∀ W : HeightOneSpectrum (𝓞 M),
        IdeleGroup.finiteComponent W (ideleCongr e a) ∈
          (W.adicCompletionIntegers M).units) ↔
      ∀ w : HeightOneSpectrum (𝓞 K),
        IdeleGroup.finiteComponent w a ∈
          (w.adicCompletionIntegers K).units
  constructor
  · intro h w
    let W : HeightOneSpectrum (𝓞 M) :=
      finitePlaceCongr e w
    apply
      (FiniteIdeleGroup.localOrder_eq_zero_iff w
        (IdeleGroup.finiteComponent w a)).1
    have horder := ideleCongr_localOrder e a W
    rw [show (finitePlaceCongr e).symm W = w by
      simp [W]] at horder
    rw [← horder]
    exact
      (FiniteIdeleGroup.localOrder_eq_zero_iff W
        (IdeleGroup.finiteComponent W
          (ideleCongr e a))).2 (h W)
  · intro h W
    apply
      (FiniteIdeleGroup.localOrder_eq_zero_iff W
        (IdeleGroup.finiteComponent W
          (ideleCongr e a))).1
    rw [ideleCongr_localOrder]
    exact
      (FiniteIdeleGroup.localOrder_eq_zero_iff
        ((finitePlaceCongr e).symm W)
        (IdeleGroup.finiteComponent
          ((finitePlaceCongr e).symm W) a)).2
        (h ((finitePlaceCongr e).symm W))

theorem ideleIntegralAtFinitePlaces_map_congr
    (e : K ≃ₐ[ℚ] M) :
    (IdeleGroup.integralAtFinitePlaces (K := K)).map
        (ideleCongr e).toMonoidHom =
      IdeleGroup.integralAtFinitePlaces (K := M) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact
      (ideleCongr_mem_integralAtFinitePlaces_iff
        e a).2 ha
  · intro hb
    let a : IdeleGroup K := (ideleCongr e).symm b
    refine ⟨a, ?_, ?_⟩
    · exact
        (ideleCongr_mem_integralAtFinitePlaces_iff
          e a).1 (by simpa [a] using hb)
    · exact (ideleCongr e).apply_symm_apply b

@[simp]
theorem ideleCongr_principalIdele
    (e : K ≃ₐ[ℚ] M)
    (x : Kˣ) :
    ideleCongr e (IdeleGroup.principalIdele K x) =
      IdeleGroup.principalIdele M
        (Units.mapEquiv e.toMulEquiv x) := by
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := M)).injective
  apply Units.ext
  exact adeleCongr_algebraMap e (x : K)

theorem idelePrincipalSubgroup_map_congr
    (e : K ≃ₐ[ℚ] M) :
    (IdeleGroup.principalSubgroup K).map
        (ideleCongr e) =
      IdeleGroup.principalSubgroup M := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    rw [← hx]
    exact
      ⟨Units.mapEquiv e.toMulEquiv x,
        (ideleCongr_principalIdele e x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ :=
      (Units.mapEquiv e.toMulEquiv).surjective y
    exact
      ⟨IdeleGroup.principalIdele K x,
        ⟨x, rfl⟩,
        ideleCongr_principalIdele e x⟩

theorem ordinaryIdealClassSubgroup_map_congr
    (e : K ≃ₐ[ℚ] M) :
    (IdeleGroup.ordinaryIdealClassSubgroup (K := K)).map
        (ideleCongr e).toMonoidHom =
      IdeleGroup.ordinaryIdealClassSubgroup (K := M) := by
  rw [IdeleGroup.ordinaryIdealClassSubgroup,
    IdeleGroup.ordinaryIdealClassSubgroup,
    Subgroup.map_sup,
    ideleIntegralAtFinitePlaces_map_congr]
  apply congrArg
    (fun H =>
      IdeleGroup.integralAtFinitePlaces (K := M) ⊔ H)
  change
    (IdeleGroup.principalSubgroup K).map
        (ideleCongr e) =
      IdeleGroup.principalSubgroup M
  exact idelePrincipalSubgroup_map_congr e

noncomputable def ideleClassCongr
    (e : K ≃ₐ[ℚ] M) :
    IdeleClassGroup K ≃* IdeleClassGroup M :=
  QuotientGroup.congr
    (IdeleGroup.principalSubgroup K)
    (IdeleGroup.principalSubgroup M)
    (ideleCongr e)
    (idelePrincipalSubgroup_map_congr e)

@[simp]
theorem ideleClassCongr_mk
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    ideleClassCongr e
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup M)
        (ideleCongr e a) :=
  rfl

theorem
    relativeIdeleClassBaseChangeMulEquiv_relativeIdeleClassCongr
    (e : K ≃ₐ[ℚ] M)
    (c : RelativeIdeleGroup.ClassGroup ℚ K) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := M)
        (relativeIdeleClassCongr (K := ℚ) e c) =
      ideleClassCongr e
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := M)
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup ℚ M)
          (relativeIdeleCongr (K := ℚ) e a)) =
      ideleClassCongr e
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K)
          (QuotientGroup.mk'
            (RelativeIdeleGroup.principalSubgroup ℚ K) a))
  rw [relativeIdeleClassBaseChangeMulEquiv_mk,
    relativeIdeleClassBaseChangeMulEquiv_mk,
    ideleClassCongr_mk,
    relativeIdeleBaseChangeMulEquiv_relativeIdeleCongr]

section GaloisBaseChangeNaturality

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E]

local instance :
    MulDistribMulAction (E ≃ₐ[ℚ] E)
      (RelativeIdeleGroup.ClassGroup ℚ E) :=
  RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction ℚ E

theorem relativeIdeleClassBaseChangeMulEquiv_smul_congr
    (σ : E ≃ₐ[ℚ] E)
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E) (σ • c) =
      ideleClassCongr σ
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E)
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup ℚ E)
          (σ • a)) =
      ideleClassCongr σ
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E)
          (QuotientGroup.mk'
            (RelativeIdeleGroup.principalSubgroup ℚ E) a))
  rw [relativeIdeleClassBaseChangeMulEquiv_mk,
    relativeIdeleClassBaseChangeMulEquiv_mk,
    ideleClassCongr_mk,
    relativeIdeleBaseChangeMulEquiv_smul_congr]

end GaloisBaseChangeNaturality

theorem ordinaryIdealClassSubgroup_image_map_ideleClassCongr
    (e : K ≃ₐ[ℚ] M) :
    (Subgroup.map
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K))
        (IdeleGroup.ordinaryIdealClassSubgroup (K := K))).map
          (ideleClassCongr e).toMonoidHom =
      Subgroup.map
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup M))
        (IdeleGroup.ordinaryIdealClassSubgroup (K := M)) := by
  have hcomp :
      (ideleClassCongr e).toMonoidHom.comp
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)) =
        (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup M)).comp
          (ideleCongr e).toMonoidHom := by
    ext a
    exact ideleClassCongr_mk e a
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map,
    ordinaryIdealClassSubgroup_map_congr]

omit [Algebra ℚ K] in
private theorem
    relativeAdeleBaseChangeRingEquiv_self_tmul_one
    (a : NumberField.AdeleRing (𝓞 K) K) :
    relativeAdeleBaseChangeRingEquiv
        (K := K) (L := K) (a ⊗ₜ[K] (1 : K)) =
      a := by
  apply Prod.ext
  · funext W
    rw [relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul]
    simp only [map_one, mul_one]
    let V := infinitePlaceBelow (K := K) W
    have hV : V = W :=
      infinitePlaceBelow_self (K := K) W
    let : W.1.LiesOver V.1 := ⟨rfl⟩
    change
      AbsoluteValue.Completion.map V.1 W.1 (a.1 V) =
        a.1 W
    subst V
    exact
      infinitePlaceCompletionMap_self_apply
        (K := K) W (a.1 W)
  · apply DFunLike.coe_injective
    funext W
    rw [relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul]
    simp only [map_one, mul_one]
    let v := finitePlaceBelow (K := K) W
    have hv : v = W :=
      finitePlaceBelow_self (K := K) W
    change
      finitePlaceAdicCompletionMap K K v
          ⟨W, by rfl⟩ (a.2 v) =
        a.2 W
    subst v
    exact
      finitePlaceAdicCompletionMap_self_apply
        K W (a.2 W)

omit [Algebra ℚ K] in
private theorem
    relativeAdeleBaseChangeRingEquiv_self_symm_apply
    (a : NumberField.AdeleRing (𝓞 K) K) :
    (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := K)).symm a =
      a ⊗ₜ[K] (1 : K) := by
  apply
    (relativeAdeleBaseChangeRingEquiv
      (K := K) (L := K)).injective
  rw [RingEquiv.apply_symm_apply,
    relativeAdeleBaseChangeRingEquiv_self_tmul_one]

theorem rationalAdeleExtension_eq_adeleCongr
    (e : ℚ ≃ₐ[ℚ] M)
    (a : NumberField.AdeleRing (𝓞 ℚ) ℚ) :
    relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)
        (RelativeIdeleGroup.adeleInclusion ℚ M a) =
      adeleCongr e a := by
  change
    relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)
        (a ⊗ₜ[ℚ] (1 : M)) =
      relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M)
        (relativeAdeleCongr (K := ℚ) e
          ((relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := ℚ)).symm a))
  rw [relativeAdeleBaseChangeRingEquiv_self_symm_apply]
  simp only [relativeAdeleCongr_tmul, map_one]

theorem rationalIdeleExtension_eq_ideleCongr
    (e : ℚ ≃ₐ[ℚ] M) :
    IdeleGroup.extension ℚ M =
      (ideleCongr e).toMonoidHom := by
  apply MonoidHom.ext
  intro a
  change
    relativeIdeleBaseChangeMulEquiv
        (K := ℚ) (L := M)
        (RelativeIdeleGroup.inclusion ℚ M a) =
      ideleCongr e a
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := M)).injective
  rw [relativeIdeleBaseChangeMulEquiv_eq_ringUnits]
  apply Units.ext
  exact
    rationalAdeleExtension_eq_adeleCongr e
      ((IdeleGroup.equivAdeleRingUnits
        (K := ℚ) a :
          (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ) :
        NumberField.AdeleRing (𝓞 ℚ) ℚ)

theorem rationalIdeleClassExtension_eq_ideleClassCongr
    (e : ℚ ≃ₐ[ℚ] M) :
    ideleClassExtension ℚ M =
      (ideleClassCongr e).toMonoidHom := by
  apply MonoidHom.ext
  intro c
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup M)
        (IdeleGroup.extension ℚ M a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup M)
        (ideleCongr e a)
  exact congrArg
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup M))
    (DFunLike.congr_fun
      (rationalIdeleExtension_eq_ideleCongr e) a)

section RelativeTowerCongr

variable
    {K L K' L' : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [Field K'] [NumberField K']
    [Field L'] [NumberField L'] [Algebra K' L']

noncomputable def relativeAdeleMapOfCompatibleEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eA :
      NumberField.AdeleRing (𝓞 K) K ≃+*
        NumberField.AdeleRing (𝓞 K') K')
    (hA : ∀ x : K,
      eA
          (algebraMap K
            (NumberField.AdeleRing (𝓞 K) K) x) =
        algebraMap K'
          (NumberField.AdeleRing (𝓞 K') K') (eK x))
    (eL : L ≃ₐ[ℚ] L')
    (hL : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    RelativeAdeleRing K L →+*
      RelativeAdeleRing K' L' := by
  letI : Algebra K (RelativeAdeleRing K' L') :=
    ((algebraMap K' (RelativeAdeleRing K' L')).comp
      eK.toRingHom).toAlgebra
  let fA :
      NumberField.AdeleRing (𝓞 K) K →ₐ[K]
        RelativeAdeleRing K' L' :=
    { __ :=
        (RelativeIdeleGroup.adeleInclusion K' L').comp
          eA.toRingHom
      commutes' := by
        intro x
        change
          RelativeIdeleGroup.adeleInclusion K' L'
              (eA
                (algebraMap K
                  (NumberField.AdeleRing (𝓞 K) K) x)) =
            algebraMap K'
              (RelativeAdeleRing K' L') (eK x)
        rw [hA]
        simp [RelativeIdeleGroup.adeleInclusion] }
  let fL : L →ₐ[K] RelativeAdeleRing K' L' :=
    { __ :=
        (RelativeIdeleGroup.fieldInclusion K' L').comp
          eL.toRingHom
      commutes' := by
        intro x
        change
          RelativeIdeleGroup.fieldInclusion K' L'
              (eL (algebraMap K L x)) =
            algebraMap K'
              (RelativeAdeleRing K' L') (eK x)
        rw [hL]
        simp [RelativeIdeleGroup.fieldInclusion] }
  exact
    (Algebra.TensorProduct.lift
      fA fL (fun _ _ ↦ Commute.all _ _)).toRingHom

@[simp]
theorem relativeAdeleMapOfCompatibleEquiv_tmul
    (eK : K ≃ₐ[ℚ] K')
    (eA :
      NumberField.AdeleRing (𝓞 K) K ≃+*
        NumberField.AdeleRing (𝓞 K') K')
    (hA : ∀ x : K,
      eA
          (algebraMap K
            (NumberField.AdeleRing (𝓞 K) K) x) =
        algebraMap K'
          (NumberField.AdeleRing (𝓞 K') K') (eK x))
    (eL : L ≃ₐ[ℚ] L')
    (hL : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L) :
    relativeAdeleMapOfCompatibleEquiv
        eK eA hA eL hL (a ⊗ₜ[K] x) =
      eA a ⊗ₜ[K'] eL x := by
  change
    Algebra.TensorProduct.includeLeft
          (R := K') (S := K')
          (A := NumberField.AdeleRing (𝓞 K') K') (B := L')
          (eA a) *
        Algebra.TensorProduct.includeRight
          (R := K')
          (A := NumberField.AdeleRing (𝓞 K') K') (B := L')
          (eL x) =
      eA a ⊗ₜ[K'] eL x
  rw [Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

noncomputable def relativeAdeleCongrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    RelativeAdeleRing K L ≃+*
      RelativeAdeleRing K' L' := by
  let eA := adeleCongr eK
  have hA : ∀ x : K,
      eA
          (algebraMap K
            (NumberField.AdeleRing (𝓞 K) K) x) =
        algebraMap K'
          (NumberField.AdeleRing (𝓞 K') K') (eK x) :=
    adeleCongr_algebraMap eK
  have hA' : ∀ x : K',
      eA.symm
          (algebraMap K'
            (NumberField.AdeleRing (𝓞 K') K') x) =
        algebraMap K
          (NumberField.AdeleRing (𝓞 K) K)
          (eK.symm x) := by
    intro x
    apply eA.injective
    calc
      eA
          (eA.symm
            (algebraMap K'
              (NumberField.AdeleRing (𝓞 K') K') x)) =
          algebraMap K'
            (NumberField.AdeleRing (𝓞 K') K') x :=
        eA.apply_symm_apply _
      _ =
          algebraMap K'
            (NumberField.AdeleRing (𝓞 K') K')
            (eK (eK.symm x)) := by
        rw [eK.apply_symm_apply]
      _ =
          eA
            (algebraMap K
              (NumberField.AdeleRing (𝓞 K) K)
              (eK.symm x)) :=
        (hA (eK.symm x)).symm
  have h' : ∀ x : K',
      eL.symm (algebraMap K' L' x) =
        algebraMap K L (eK.symm x) := by
    intro x
    apply eL.injective
    calc
      eL (eL.symm (algebraMap K' L' x)) =
          algebraMap K' L' x :=
        eL.apply_symm_apply _
      _ = algebraMap K' L' (eK (eK.symm x)) := by
        rw [eK.apply_symm_apply]
      _ = eL (algebraMap K L (eK.symm x)) :=
        (h (eK.symm x)).symm
  let f :=
    relativeAdeleMapOfCompatibleEquiv
      eK eA hA eL h
  let g :=
    relativeAdeleMapOfCompatibleEquiv
      eK.symm eA.symm hA' eL.symm h'
  exact
    { f with
      invFun := g
      left_inv := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
            calc
              g (f (x + y)) =
                  g (f x + f y) :=
                congrArg g (map_add f x y)
              _ = g (f x) + g (f y) :=
                map_add g (f x) (f y)
              _ = x + y :=
                congrArg₂ (· + ·) hx hy
        | tmul a x =>
            calc
              g (f (a ⊗ₜ[K] x)) =
                  g (eA a ⊗ₜ[K'] eL x) :=
                congrArg g
                  (relativeAdeleMapOfCompatibleEquiv_tmul
                    eK eA hA eL h a x)
              _ = eA.symm (eA a) ⊗ₜ[K] eL.symm (eL x) :=
                relativeAdeleMapOfCompatibleEquiv_tmul
                  eK.symm eA.symm hA' eL.symm h'
                  (eA a) (eL x)
              _ = a ⊗ₜ[K] x := by simp
      right_inv := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
            calc
              f (g (x + y)) =
                  f (g x + g y) :=
                congrArg f (map_add g x y)
              _ = f (g x) + f (g y) :=
                map_add f (g x) (g y)
              _ = x + y :=
                congrArg₂ (· + ·) hx hy
        | tmul a x =>
            calc
              f (g (a ⊗ₜ[K'] x)) =
                  f (eA.symm a ⊗ₜ[K] eL.symm x) :=
                congrArg f
                  (relativeAdeleMapOfCompatibleEquiv_tmul
                    eK.symm eA.symm hA' eL.symm h' a x)
              _ = eA (eA.symm a) ⊗ₜ[K'] eL (eL.symm x) :=
                relativeAdeleMapOfCompatibleEquiv_tmul
                  eK eA hA eL h (eA.symm a) (eL.symm x)
              _ = a ⊗ₜ[K'] x := by simp }

@[simp]
theorem relativeAdeleCongrOfAlgEquiv_tmul
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L) :
    relativeAdeleCongrOfAlgEquiv eK eL h
        (a ⊗ₜ[K] x) =
      adeleCongr eK a ⊗ₜ[K'] eL x :=
  relativeAdeleMapOfCompatibleEquiv_tmul
    eK (adeleCongr eK)
    (adeleCongr_algebraMap eK) eL h a x

noncomputable def relativeIdeleCongrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    RelativeIdeleGroup K L ≃*
      RelativeIdeleGroup K' L' :=
  Units.mapEquiv
    (relativeAdeleCongrOfAlgEquiv eK eL h).toMulEquiv

@[simp]
theorem relativeIdeleCongrOfAlgEquiv_principalIdele
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (x : Lˣ) :
    relativeIdeleCongrOfAlgEquiv eK eL h
        (RelativeIdeleGroup.principalIdele K L x) =
      RelativeIdeleGroup.principalIdele K' L'
        (Units.mapEquiv eL.toMulEquiv x) := by
  apply Units.ext
  change
    relativeAdeleCongrOfAlgEquiv eK eL h
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] (x : L)) =
      (1 : NumberField.AdeleRing (𝓞 K') K') ⊗ₜ[K'] eL (x : L)
  rw [relativeAdeleCongrOfAlgEquiv_tmul]
  simp

theorem relativeIdelePrincipalSubgroup_map_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    (RelativeIdeleGroup.principalSubgroup K L).map
        (relativeIdeleCongrOfAlgEquiv eK eL h) =
      RelativeIdeleGroup.principalSubgroup K' L' := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    rw [← hx]
    exact
      ⟨Units.mapEquiv eL.toMulEquiv x,
        (relativeIdeleCongrOfAlgEquiv_principalIdele
          eK eL h x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ :=
      (Units.mapEquiv eL.toMulEquiv).surjective y
    exact
      ⟨RelativeIdeleGroup.principalIdele K L x,
        ⟨x, rfl⟩,
        relativeIdeleCongrOfAlgEquiv_principalIdele
          eK eL h x⟩

noncomputable def relativeIdeleClassCongrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    RelativeIdeleGroup.ClassGroup K L ≃*
      RelativeIdeleGroup.ClassGroup K' L' :=
  QuotientGroup.congr
    (RelativeIdeleGroup.principalSubgroup K L)
    (RelativeIdeleGroup.principalSubgroup K' L')
    (relativeIdeleCongrOfAlgEquiv eK eL h)
    (relativeIdelePrincipalSubgroup_map_congrOfAlgEquiv
      eK eL h)

@[simp]
theorem relativeIdeleClassCongrOfAlgEquiv_mk
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (a : RelativeIdeleGroup K L) :
    relativeIdeleClassCongrOfAlgEquiv eK eL h
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K' L')
        (relativeIdeleCongrOfAlgEquiv eK eL h a) :=
  rfl

section Norm

variable
    [FiniteDimensional K L]
    [FiniteDimensional K' L']

omit [FiniteDimensional K L] [FiniteDimensional K' L'] in

theorem relativeAdeleCongrOfAlgEquiv_norm
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (z : RelativeAdeleRing K L) :
    adeleCongr eK
        (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K) z) =
      Algebra.norm
        (NumberField.AdeleRing (𝓞 K') K')
        (relativeAdeleCongrOfAlgEquiv eK eL h z) := by
  have hcompat :
      (algebraMap
          (NumberField.AdeleRing (𝓞 K') K')
          (RelativeAdeleRing K' L')).comp
          (adeleCongr eK).toRingHom =
        (relativeAdeleCongrOfAlgEquiv eK eL h).toRingHom.comp
          (algebraMap
            (NumberField.AdeleRing (𝓞 K) K)
            (RelativeAdeleRing K L)) := by
    ext a
    change
      (adeleCongr eK a) ⊗ₜ[K'] (1 : L') =
        relativeAdeleCongrOfAlgEquiv eK eL h
          (a ⊗ₜ[K] (1 : L))
    rw [relativeAdeleCongrOfAlgEquiv_tmul]
    simp
  have hnorm :=
    Algebra.norm_eq_of_equiv_equiv
      (adeleCongr eK)
      (relativeAdeleCongrOfAlgEquiv eK eL h)
      hcompat z
  simpa using congrArg (adeleCongr eK) hnorm

omit [FiniteDimensional K L] [FiniteDimensional K' L'] in

theorem relativeIdeleCongrOfAlgEquiv_norm
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (a : RelativeIdeleGroup K L) :
    ideleCongr eK (RelativeIdeleGroup.norm K L a) =
      RelativeIdeleGroup.norm K' L'
        (relativeIdeleCongrOfAlgEquiv eK eL h a) := by
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := K')).injective
  apply Units.ext
  exact
    relativeAdeleCongrOfAlgEquiv_norm
      eK eL h (a : RelativeAdeleRing K L)

variable [IsGalois K L] [IsGalois K' L']

omit [IsGalois K L] [IsGalois K' L'] in

@[simp]
theorem relativeIdeleClassCongrOfAlgEquiv_ideleClassNorm
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (c : RelativeIdeleGroup.ClassGroup K L) :
    ideleClassCongr eK
        (RelativeIdeleGroup.classNorm K L c) =
      RelativeIdeleGroup.classNorm K' L'
        (relativeIdeleClassCongrOfAlgEquiv
          eK eL h c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K'))
    (relativeIdeleCongrOfAlgEquiv_norm eK eL h a)

omit [IsGalois K L] [IsGalois K' L'] in

theorem relativeIdeleClassNorm_range_map_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    (RelativeIdeleGroup.classNorm K L).range.map
        (ideleClassCongr eK).toMonoidHom =
      (RelativeIdeleGroup.classNorm K' L').range := by
  ext c
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact
      ⟨relativeIdeleClassCongrOfAlgEquiv
          eK eL h d,
        (relativeIdeleClassCongrOfAlgEquiv_ideleClassNorm
          eK eL h d).symm⟩
  · rintro ⟨d, rfl⟩
    let c :=
      (relativeIdeleClassCongrOfAlgEquiv
        eK eL h).symm d
    refine
      ⟨RelativeIdeleGroup.classNorm K L c,
        ⟨c, rfl⟩, ?_⟩
    simpa [c] using
      (relativeIdeleClassCongrOfAlgEquiv_ideleClassNorm
        eK eL h c)

omit [FiniteDimensional K L] [FiniteDimensional K' L']
  [IsGalois K L] [IsGalois K' L'] in

theorem ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    (OrdinaryIdeleClass.normToBase K L).range.map
        (ideleClassCongr eK).toMonoidHom =
      (OrdinaryIdeleClass.normToBase K' L').range := by
  rw [ordinaryIdeleClassNorm_range_eq_relative
      (K := K) (L := L),
    ordinaryIdeleClassNorm_range_eq_relative
      (K := K') (L := L')]
  exact
    relativeIdeleClassNorm_range_map_congrOfAlgEquiv
      eK eL h

local instance normIdeleClassGroup_isMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

noncomputable def ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) ≃*
      (IdeleClassGroup K' ⧸
        (OrdinaryIdeleClass.normToBase K' L').range) :=
  QuotientGroup.congr
    (OrdinaryIdeleClass.normToBase K L).range
    (OrdinaryIdeleClass.normToBase K' L').range
    (ideleClassCongr eK)
    (ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
      eK eL h)

omit [FiniteDimensional K L] [FiniteDimensional K' L']
  [IsGalois K L] [IsGalois K' L'] in

@[simp]
theorem ordinaryIdeleClassNormQuotientCongrOfAlgEquiv_mk
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (c : IdeleClassGroup K) :
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
        eK eL h
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range c) =
      QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K' L').range
        (ideleClassCongr eK c) :=
  rfl

end Norm

end RelativeTowerCongr
end Absolute
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Completion.UnramifiedComparison.LocalNorm
section
open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

theorem adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
    (v₀ : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v₀) :
    (v₀.adicCompletionIntegers K).units ≤
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v₀ := by
  let vK := HeightOneSpectrum.adicAbv K v₀
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v₀
  let :
      IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        vK.Completion E := by
    simpa [ChosenFinitePlaceIsUnramified] using hunram
  intro x hx
  let e :=
    finitePlaceCompletionUnitsContinuousMulEquiv v₀
  let x₀ : vK.Completionˣ := e.symm x
  have hx₀map : e x₀ = x :=
    e.apply_symm_apply x
  rw [Submonoid.mem_units_iff] at hx
  have hx₀norm :
      ‖(x₀ : vK.Completion)‖ ≤ 1 := by
    have hval :=
      congrArg
        (fun q : (v₀.adicCompletion K)ˣ =>
          (q : v₀.adicCompletion K)) hx₀map
    have hnorm :
        ‖finitePlaceCompletionRingHom v₀
            (x₀ : vK.Completion)‖ =
          ‖(x₀ : vK.Completion)‖ :=
      (finitePlaceCompletionRingHom_isometry v₀).norm_map_of_map_zero
        (map_zero (finitePlaceCompletionRingHom v₀)) _
    rw [← hnorm]
    rw [show finitePlaceCompletionRingHom v₀
          (x₀ : vK.Completion) = (x : v₀.adicCompletion K) by
      exact hval]
    exact norm_le_one_of_mem_adicCompletionIntegers v₀ hx.1
  have hx₀invnorm :
      ‖((x₀⁻¹ : vK.Completionˣ) : vK.Completion)‖ ≤ 1 := by
    have hval :=
      congrArg
        (fun q : (v₀.adicCompletion K)ˣ =>
          (q : v₀.adicCompletion K))
        (congrArg Inv.inv hx₀map)
    have hnorm :
        ‖finitePlaceCompletionRingHom v₀
            ((x₀⁻¹ : vK.Completionˣ) : vK.Completion)‖ =
          ‖((x₀⁻¹ : vK.Completionˣ) : vK.Completion)‖ :=
      (finitePlaceCompletionRingHom_isometry v₀).norm_map_of_map_zero
        (map_zero (finitePlaceCompletionRingHom v₀)) _
    rw [← hnorm]
    rw [show finitePlaceCompletionRingHom v₀
          ((x₀⁻¹ : vK.Completionˣ) : vK.Completion) =
        ((x⁻¹ : (v₀.adicCompletion K)ˣ) :
          v₀.adicCompletion K) by
      exact hval]
    exact norm_le_one_of_mem_adicCompletionIntegers v₀ hx.2
  have hBaseMem (a : vK.Completion) :
      a ∈ 𝒪[vK.Completion] ↔ ‖a‖ ≤ 1 := by
    simpa [vK] using
      (finitePlaceCompletion_mem_integers_iff_norm_le_one
        vK (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀) a)
  let x₀O : 𝒪[vK.Completion]ˣ :=
    { val := ⟨x₀, (hBaseMem (x₀ : vK.Completion)).2 hx₀norm⟩
      inv :=
        ⟨x₀⁻¹,
          by
            simpa using
              (hBaseMem
                ((x₀⁻¹ : vK.Completionˣ) :
                  vK.Completion)).2 hx₀invnorm⟩
      val_inv := by
        apply Subtype.ext
        simp
      inv_val := by
        apply Subtype.ext
        simp }
  have hx₀O :
      integerUnitsToFieldUnits vK.Completion x₀O = x₀ := by
    apply Units.ext
    rfl
  obtain ⟨yO, hyO⟩ :=
    LocalClassFieldTheory.normIntegerUnits_surjective_unramified_of_isIntegralClosure
      vK.Completion E x₀O
  have hx₀Norm :
      x₀ ∈ localNormSubgroup vK.Completion E := by
    rw [← hx₀O, ← hyO,
      LocalClassFieldTheory.normIntegerUnits_to_fieldUnits]
    exact ⟨integerUnitsToFieldUnits E yO, rfl⟩
  change
    x ∈
      (localNormSubgroup vK.Completion E).map e.toMonoidHom
  exact ⟨x₀, hx₀Norm, hx₀map⟩
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.NormQuotient
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

local instance normQuotientIdeleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

def globalNormClassFromIdele :
    IdeleGroup K →*
      IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range :=
  (QuotientGroup.mk'
      (OrdinaryIdeleClass.normToBase K L).range).comp
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K))

omit [FiniteDimensional K L] in

@[simp]
theorem globalNormClassFromIdele_principalIdele
    (x : Kˣ) :
    globalNormClassFromIdele K L
        (IdeleGroup.principalIdele K x) = 1 := by
  rw [globalNormClassFromIdele, MonoidHom.comp_apply]
  have hclass :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x) = 1 :=
    (QuotientGroup.eq_one_iff
      (IdeleGroup.principalIdele K x)).2 ⟨x, rfl⟩
  rw [hclass, map_one]

end Reciprocity
end GlobalClassFieldTheory
end
end

