import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book094GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book095GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book096LocalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteGlobalArtin
section

open scoped Classical IsMulCommutative NNReal NumberField Topology
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open CategoryTheory Opposite
open FiniteGaloisIntermediateField ProfiniteGrp

theorem rationalInfinitePlace_isReal
    (v : InfinitePlace ℚ) :
    v.IsReal := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace

public noncomputable def rationalPositiveArchimedeanLocalComponent
    (v : InfinitePlace ℚ) :
    ℝ≥0ˣ →* v.Completionˣ :=
  (Units.mapEquiv
      (InfinitePlace.Completion.ringEquivRealOfIsReal
        (rationalInfinitePlace_isReal v)).symm.toMulEquiv).toMonoidHom.comp
    (Units.map NNReal.toRealHom.toMonoidHom)

public noncomputable def rationalPositiveArchimedeanInfinitePart :
    ℝ≥0ˣ →* InfiniteIdeleGroup ℚ :=
  ContinuousMulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi rationalPositiveArchimedeanLocalComponent)

private theorem rationalPositiveArchimedeanInfinitePart_component
    (r : ℝ≥0ˣ) (v : InfinitePlace ℚ) :
    ContinuousMulEquiv.piUnits
        (rationalPositiveArchimedeanInfinitePart r) v =
      rationalPositiveArchimedeanLocalComponent v r := by
  change
    ContinuousMulEquiv.piUnits
        (ContinuousMulEquiv.piUnits.symm
          ((MonoidHom.pi rationalPositiveArchimedeanLocalComponent) r)) v =
      rationalPositiveArchimedeanLocalComponent v r
  exact congrFun
    (ContinuousMulEquiv.piUnits.apply_symm_apply
      ((MonoidHom.pi rationalPositiveArchimedeanLocalComponent) r)) v

noncomputable def rationalPositiveArchimedeanIdele :
    ℝ≥0ˣ →* IdeleGroup ℚ := by
  exact
    { toFun := fun r =>
        (rationalPositiveArchimedeanInfinitePart r, 1)
      map_one' := by simp
      map_mul' := by simp }

@[simp]
theorem rationalPositiveArchimedeanIdele_finiteComponent
    (r : ℝ≥0ˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    IdeleGroup.finiteComponent v
        (rationalPositiveArchimedeanIdele r) =
      1 :=
  rfl

theorem rationalPositiveArchimedeanIdele_infiniteComponent
    (r : ℝ≥0ˣ) :
    Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace).toMulEquiv
        (IdeleGroup.infiniteComponent Rat.infinitePlace
          (rationalPositiveArchimedeanIdele r)) =
      Units.map NNReal.toRealHom.toMonoidHom r := by
  change
    Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace).toMulEquiv
        (ContinuousMulEquiv.piUnits
          (rationalPositiveArchimedeanInfinitePart r)
          Rat.infinitePlace) =
      Units.map NNReal.toRealHom.toMonoidHom r
  rw [rationalPositiveArchimedeanInfinitePart_component]
  let e :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal
      Rat.isReal_infinitePlace).toMulEquiv
  change
    Units.mapEquiv e
        (Units.mapEquiv e.symm
          (Units.map NNReal.toRealHom.toMonoidHom r)) =
      Units.map NNReal.toRealHom.toMonoidHom r
  rw [← Units.mapEquiv_symm]
  exact
    (Units.mapEquiv e).apply_symm_apply
      (Units.map NNReal.toRealHom.toMonoidHom r)

theorem rationalPositiveArchimedeanIdele_absoluteNorm
    (r : ℝ≥0ˣ) :
    IdeleGroup.absoluteNorm
        (rationalPositiveArchimedeanIdele r) =
      r⁻¹ := by
  have hcomponent :=
    congrArg Units.val
      (rationalPositiveArchimedeanIdele_infiniteComponent r)
  have hcomponent' :
      InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace
          ((IdeleGroup.infiniteComponent Rat.infinitePlace
            (rationalPositiveArchimedeanIdele r) :
              Rat.infinitePlace.Completionˣ) :
            Rat.infinitePlace.Completion) =
        ((r : ℝ≥0ˣ) : ℝ) := by
    simpa using hcomponent
  have hlocalNorm :
      ‖((IdeleGroup.infiniteComponent Rat.infinitePlace
          (rationalPositiveArchimedeanIdele r) :
            Rat.infinitePlace.Completionˣ) :
          Rat.infinitePlace.Completion)‖₊ =
        (r : ℝ≥0) := by
    apply NNReal.eq
    simp only [coe_nnnorm]
    calc
      ‖((IdeleGroup.infiniteComponent Rat.infinitePlace
          (rationalPositiveArchimedeanIdele r) :
            Rat.infinitePlace.Completionˣ) :
          Rat.infinitePlace.Completion)‖ =
          ‖InfinitePlace.Completion.ringEquivRealOfIsReal
            Rat.isReal_infinitePlace
            ((IdeleGroup.infiniteComponent Rat.infinitePlace
              (rationalPositiveArchimedeanIdele r) :
                Rat.infinitePlace.Completionˣ) :
              Rat.infinitePlace.Completion)‖ :=
        ((InfinitePlace.Completion.isometryEquivRealOfIsReal
          Rat.isReal_infinitePlace).isometry.norm_map_of_map_zero
          (map_zero
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              Rat.isReal_infinitePlace))
          _).symm
      _ = ‖((r : ℝ≥0ˣ) : ℝ)‖ := by
        rw [hcomponent']
      _ = ((r : ℝ≥0ˣ) : ℝ) :=
        Real.norm_of_nonneg (r : ℝ≥0).coe_nonneg
  have hinfinite :
      InfiniteIdeleGroup.archimedeanNorm
          (rationalPositiveArchimedeanIdele r).1 =
        r := by
    rw [InfiniteIdeleGroup.archimedeanNorm_apply,
      Fintype.prod_unique]
    rw [show
      (default : InfinitePlace ℚ) = Rat.infinitePlace by
        exact Subsingleton.elim _ _,
      InfinitePlace.mult_isReal
      ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩,
      pow_one]
    apply Units.ext
    exact hlocalNorm
  rw [IdeleGroup.absoluteNorm_apply]
  change
    FiniteIdeleGroup.absoluteNorm (1 : FiniteIdeleGroup ℚ) *
        (InfiniteIdeleGroup.archimedeanNorm
          (rationalPositiveArchimedeanIdele r).1)⁻¹ =
      r⁻¹
  rw [map_one, hinfinite, one_mul]

theorem globalArtinMonoidHom_rationalPositiveArchimedeanIdele
    {L : Type}
    [Field L] [NumberField L] [Algebra ℚ L]
    [IsAbelianGalois ℚ L]
    (r : ℝ≥0ˣ) :
    globalArtinMonoidHom
        (K := ℚ) (L := L)
        (rationalPositiveArchimedeanIdele r) =
      1 := by
  have hcomponent :=
    congrArg Units.val
      (rationalPositiveArchimedeanIdele_infiniteComponent r)
  have hpos :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace
          ((IdeleGroup.infiniteComponent Rat.infinitePlace
            (rationalPositiveArchimedeanIdele r) :
              Rat.infinitePlace.Completionˣ) :
            Rat.infinitePlace.Completion) := by
    have hvalue :
        InfinitePlace.Completion.ringEquivRealOfIsReal
            Rat.isReal_infinitePlace
            ((IdeleGroup.infiniteComponent Rat.infinitePlace
              (rationalPositiveArchimedeanIdele r) :
                Rat.infinitePlace.Completionˣ) :
              Rat.infinitePlace.Completion) =
          ((r : ℝ≥0ˣ) : ℝ) := by
      simpa using hcomponent
    rw [hvalue]
    exact
      NNReal.coe_pos.mpr
        (pos_iff_ne_zero.mpr (Units.ne_zero r))
  rw [globalArtinMonoidHom_apply]
  have hinfinite :
      (∏ v : InfinitePlace ℚ,
        chosenInfinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.infiniteComponent v
            (rationalPositiveArchimedeanIdele r))) =
        1 := by
    rw [Fintype.prod_unique,
      show
        (default : InfinitePlace ℚ) = Rat.infinitePlace by
          exact Subsingleton.elim _ _]
    exact
      chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
        (K := ℚ) (L := L)
        Rat.infinitePlace Rat.isReal_infinitePlace _ hpos
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.finiteComponent v
            (rationalPositiveArchimedeanIdele r))) =
        1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [rationalPositiveArchimedeanIdele_finiteComponent,
      map_one]
  rw [hinfinite, hfinite, mul_one]

noncomputable def infiniteGlobalArtinLimitPoint
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) :
    limit
      (InfiniteGalois.asProfiniteGaloisGroupFunctor
        K Ω) := by
  letI (E :
      FiniteGaloisIntermediateField
        K Ω) :
      NumberField E :=
    NumberField.of_module_finite K E
  exact
    { val := fun E =>
        globalArtinMonoidHom
          (K := K) (L := E.unop) a
      property := by
        intro E F f
        algebraize [Subsemiring.inclusion <| leOfHom f.1]
        have : IsScalarTower K F.unop E.unop :=
          IsScalarTower.of_algebraMap_eq (congrFun rfl)
        change
          AlgEquiv.restrictNormalHom F.unop
              (globalArtinMonoidHom
                (K := K) (L := E.unop) a) =
            globalArtinMonoidHom
              (K := K) (L := F.unop) a
        exact
          DFunLike.congr_fun
            (globalArtinMonoidHom_restrict_tower
              (K := K) (E := F.unop) (L := E.unop)) a }

noncomputable def infiniteGlobalArtinToLimit
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    IdeleGroup K →ₜ*
      limit
        (InfiniteGalois.asProfiniteGaloisGroupFunctor
          K Ω) := by
  letI
      (E :
        FiniteGaloisIntermediateField
          K Ω) :
      NumberField E :=
    NumberField.of_module_finite K E
  exact
    { toFun := infiniteGlobalArtinLimitPoint K Ω
      map_one' := by
        apply Subtype.ext
        funext E
        exact
          (globalArtinMonoidHom
            (K := K) (L := E.unop)).map_one
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext E
        exact
          (globalArtinMonoidHom
            (K := K) (L := E.unop)).map_mul x y
      continuous_toFun := by
        have hcontinuous
            (E :
              (FiniteGaloisIntermediateField
                K Ω)ᵒᵖ) :
            @Continuous
              (IdeleGroup K) (E.unop ≃ₐ[K] E.unop)
              inferInstance (krullTopology K E.unop)
              (globalArtinMonoidHom
                (K := K) (L := E.unop)) :=
          globalArtinMonoidHom_continuous
            (K := K) (L := E.unop)
        let
            (E :
              (FiniteGaloisIntermediateField
                K Ω)ᵒᵖ) :
            TopologicalSpace (E.unop ≃ₐ[K] E.unop) :=
          ((InfiniteGalois.asProfiniteGaloisGroupFunctor
            K Ω).obj E).toProfinite.toTop.str
        apply Continuous.subtype_mk
        exact continuous_pi fun E => by
          change
            @Continuous
              (IdeleGroup K) (E.unop ≃ₐ[K] E.unop)
              inferInstance inferInstance
              (globalArtinMonoidHom
                (K := K) (L := E.unop))
          rw [show
            (inferInstance :
              TopologicalSpace (E.unop ≃ₐ[K] E.unop)) =
                krullTopology K E.unop by
            change
              (⊥ : TopologicalSpace
                (E.unop ≃ₐ[K] E.unop)) =
                  krullTopology K E.unop
            exact
              (@DiscreteTopology.eq_bot _
                (krullTopology K E.unop)
                inferInstance).symm]
          exact hcontinuous E }

noncomputable def infiniteGlobalArtinMonoidHom
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    IdeleGroup K →ₜ* (Ω ≃ₐ[K] Ω) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (InfiniteGalois.continuousMulEquivToLimit
      K Ω).symm).comp
    (infiniteGlobalArtinToLimit K Ω)

set_option maxHeartbeats 4000000 in

set_option maxRecDepth 4096 in
@[simp]
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E) :
    letI : NumberField E := hE
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom
        (K := K) (L := E) a := by
  let : NumberField E := hE
  have hcomponent :=
    congrArg
      (InfiniteGalois.proj
        (k := K) (K := Ω) E)
      ((InfiniteGalois.continuousMulEquivToLimit
        K Ω).apply_symm_apply
          (infiniteGlobalArtinToLimit K Ω a))
  let lhs := (InfiniteGalois.continuousMulEquivToLimit K Ω).symm (infiniteGlobalArtinToLimit K Ω a)
  have hleft : AlgEquiv.restrictNormalHom E lhs =
        InfiniteGalois.proj (k := K) (K := Ω) E ((InfiniteGalois.continuousMulEquivToLimit K Ω) lhs) := rfl
  have hright : InfiniteGalois.proj (k := K) (K := Ω) E (infiniteGlobalArtinToLimit K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
    dsimp only [InfiniteGalois.proj, infiniteGlobalArtinToLimit, infiniteGlobalArtinLimitPoint, DFunLike.coe]
  exact hleft.trans (hcomponent.trans hright)

theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois K E) :
    letI : NumberField E := hE
    letI : IsAbelianGalois K E := hAbelian
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom
        (K := K) (L := E) a := by
  let : NumberField E := hE
  let : IsAbelianGalois K E := hAbelian
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE

set_option maxHeartbeats 4000000 in

set_option maxRecDepth 4096 in
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E]
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois K E) :
    letI : NumberField E := hE
    letI : IsAbelianGalois K E := hAbelian
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  let G : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := E
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  let : NumberField E := hE
  let : IsAbelianGalois K E := hAbelian
  have coordinate := restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures K Ω a G hE hAbelian
  convert! coordinate using 1

theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_intermediateField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [NumberField E] [IsAbelianGalois K E] :
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
      K Ω a E (inferInstance : NumberField E)
        (inferInstance : IsAbelianGalois K E)

theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField_apply
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    (x : E) :
    letI : NumberField E := hE
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) x =
      globalArtinMonoidHom
        (K := K) (L := E) a x := by
  let : NumberField E := hE
  exact DFunLike.congr_fun
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE) x

theorem map_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    {M : Type} (f : (E ≃ₐ[K] E) → M) :
    letI : NumberField E := hE
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      f (globalArtinMonoidHom
        (K := K) (L := E) a) := by
  let : NumberField E := hE
  exact congrArg f
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE)

theorem map_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois K E)
    {M : Type} (f : (E ≃ₐ[K] E) → M) :
    letI : NumberField E := hE
    letI : IsAbelianGalois K E := hAbelian
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      f (globalArtinMonoidHom
        (K := K) (L := E) a) := by
  let : NumberField E := hE
  let : IsAbelianGalois K E := hAbelian
  exact congrArg f
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
      K Ω a E hE hAbelian)

theorem
    map_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E]
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois K E)
    {M : Type} (f : (E ≃ₐ[K] E) → M) :
    letI : NumberField E := hE
    letI : IsAbelianGalois K E := hAbelian
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      f (globalArtinMonoidHom (K := K) (L := E) a) := by
  let : NumberField E := hE
  let : IsAbelianGalois K E := hAbelian
  exact congrArg f
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
      K Ω a E hE hAbelian)

noncomputable def globalArtinMonoidHomOfNumberField
    (K L : Type) [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAbelianGalois K L]
    (hL : NumberField L) :
    IdeleGroup K →* (L ≃ₐ[K] L) := by
  letI : NumberField L := hL
  exact globalArtinMonoidHom (K := K) (L := L)

theorem globalArtinMonoidHomOfNumberField_norm_restriction
    (K L K' L' : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    [Field K'] [NumberField K']
    [Field L'] [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (hL' : NumberField L') :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (globalArtinMonoidHomOfNumberField K' L' hL') =
      (globalArtinMonoidHom (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  let : NumberField L' := hL'
  exact globalArtinMonoidHom_norm_restriction

theorem comp_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    {M : Type} [Monoid M]
    (f : (E ≃ₐ[K] E) →* M) :
    letI : NumberField E := hE
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      (f.comp (globalArtinMonoidHomOfNumberField K E hE)) a := by
  let : NumberField E := hE
  exact
    (map_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE f).trans rfl

noncomputable def
    compRestrictNormalHomInfiniteGlobalArtinDataOfNumberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    {M : Type} [Monoid M]
    (f : (E ≃ₐ[K] E) →* M) :
    letI : NumberField E := hE
    {x : M //
      x = (f.comp
        (globalArtinMonoidHomOfNumberField K E hE)) a} := by
  letI : NumberField E := hE
  exact
    ⟨f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)),
      comp_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
        K Ω a E hE f⟩

noncomputable def
    compRestrictNormalHomInfiniteGlobalArtinNaturalityDataOfNumberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    {M : Type} [Monoid M]
    (f : (E ≃ₐ[K] E) →* M)
    (g : IdeleGroup K →* M)
    (hnat :
      f.comp (globalArtinMonoidHomOfNumberField K E hE) = g) :
    letI : NumberField E := hE
    {x : M // x = g a} := by
  letI : NumberField E := hE
  have hprojection :=
    comp_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE f
  exact
    ⟨f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)),
      hprojection.trans (DFunLike.congr_fun hnat a)⟩

theorem map_restrictNormalHom_infiniteGlobalArtinMonoidHom
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    [NumberField E]
    {M : Type} (f : (E ≃ₐ[K] E) → M) :
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      f (globalArtinMonoidHom
        (K := K) (L := E) a) :=
  congrArg f
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E (inferInstance : NumberField E))

@[simp]
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω) :
    letI : NumberField E :=
      NumberField.of_module_finite K E
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom
        (K := K) (L := E) a := by
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E (NumberField.of_module_finite K E)

theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  let j : E →ₐ[K] Ω := IsScalarTower.toAlgHom K E Ω
  let G : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := j.fieldRange
      finiteDimensional :=
        j.equivFieldRange.toLinearEquiv.finiteDimensional
      isGalois := IsGalois.of_algEquiv j.equivFieldRange }
  let _ : FiniteDimensional K G := G.finiteDimensional
  let _ : NumberField G :=
    NumberField.of_module_finite K G
  let _ : IsAbelianGalois K G :=
    IsAbelianGalois.of_algHom G.toIntermediateField.val
  let _ : Algebra E G :=
    j.equivFieldRange.toRingHom.toAlgebra
  let _ : SMul E G := Algebra.toSMul
  let _ : IsScalarTower K E G :=
    IsScalarTower.of_algHom j.equivFieldRange.toAlgHom
  let _ : IsScalarTower K G Ω :=
    IntermediateField.isScalarTower_mid G.toIntermediateField
  let _ : IsScalarTower E G Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hProjection :
      AlgEquiv.restrictNormalHom G
          (infiniteGlobalArtinMonoidHom K Ω a) =
        globalArtinMonoidHom (K := K) (L := G) a :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom K Ω a G
  calc
    AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom K Ω a) =
        AlgEquiv.restrictNormalHom E
          (AlgEquiv.restrictNormalHom G
            (infiniteGlobalArtinMonoidHom K Ω a)) :=
      IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E G
        (infiniteGlobalArtinMonoidHom K Ω a)
    _ = AlgEquiv.restrictNormalHom E
          (globalArtinMonoidHom (K := K) (L := G) a) :=
      congrArg (AlgEquiv.restrictNormalHom E) hProjection
    _ = globalArtinMonoidHom (K := K) (L := E) a :=
      DFunLike.congr_fun
        (globalArtinMonoidHom_restrict_tower
          (K := K) (L := G) (E := E)) a

theorem infiniteGlobalArtinMonoidHom_denseRange
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    DenseRange (infiniteGlobalArtinMonoidHom K Ω) := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨σ, hσU⟩
  let V : Set (Ω ≃ₐ[K] Ω) :=
    (Homeomorph.mulLeft σ) ⁻¹' U
  have hVopen : IsOpen V :=
    hU.preimage (Homeomorph.mulLeft σ).continuous
  have hVone : (1 : Ω ≃ₐ[K] Ω) ∈ V := by
    change σ * 1 ∈ U
    simpa using hσU
  have hVnhds :
      V ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω) :=
    hVopen.mem_nhds hVone
  obtain ⟨E, hEV⟩ :=
    (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
        (k := K) (K := Ω) V).mp
      hVnhds
  let : NumberField E :=
    NumberField.of_module_finite K E
  obtain ⟨a, ha⟩ :=
    globalArtinMonoidHom_surjective
      (K := K) (L := E)
      (AlgEquiv.restrictNormalHom E σ)
  have hfix :
      σ⁻¹ * infiniteGlobalArtinMonoidHom K Ω a ∈
        E.fixingSubgroup := by
    rw [
      FiniteGaloisIntermediateField.mem_fixingSubgroup_iff,
      map_mul, map_inv,
      restrictNormalHom_infiniteGlobalArtinMonoidHom,
      ha, inv_mul_cancel]
  have hmemV :
      σ⁻¹ * infiniteGlobalArtinMonoidHom K Ω a ∈ V :=
    hEV hfix
  refine
    ⟨infiniteGlobalArtinMonoidHom K Ω a, ?_,
      ⟨a, rfl⟩⟩
  simpa [V, mul_assoc] using hmemV

noncomputable def rationalCyclotomicZHatGlobalArtin :
    IdeleGroup ℚ →ₜ*
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
  infiniteGlobalArtinMonoidHom ℚ rationalCyclotomicZHatField

private theorem
    continuousMulEquivToLimit_rationalCyclotomicZHatGlobalArtin_apply
    (a : IdeleGroup ℚ) :
    InfiniteGalois.continuousMulEquivToLimit
        ℚ rationalCyclotomicZHatField
        (rationalCyclotomicZHatGlobalArtin a) =
      infiniteGlobalArtinToLimit
        ℚ rationalCyclotomicZHatField a := by
  exact
    (InfiniteGalois.continuousMulEquivToLimit
      ℚ rationalCyclotomicZHatField).apply_symm_apply _

set_option maxRecDepth 4096 in
@[simp]
theorem restrictNormalHom_rationalCyclotomicZHatGlobalArtin
    (a : IdeleGroup ℚ)
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    letI : IsAbelianGalois ℚ E :=
      IsAbelianGalois.of_algHom E.toIntermediateField.val
    AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin a) =
      globalArtinMonoidHom
        (K := ℚ) (L := E) a := by
  have coordinate := restrictNormalHom_infiniteGlobalArtinMonoidHom
    ℚ rationalCyclotomicZHatField a E
  convert! coordinate using 1

set_option maxRecDepth 4096 in
theorem restrictNormalHom_rationalCyclotomicZHatGlobalArtin_of_structures
    (a : IdeleGroup ℚ)
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois ℚ E) :
    letI : NumberField E := hE
    letI : IsAbelianGalois ℚ E := hAbelian
    AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin a) =
      globalArtinMonoidHom
        (K := ℚ) (L := E) a := by
  let : NumberField E := hE
  let : IsAbelianGalois ℚ E := hAbelian
  have coordinate := restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
    ℚ rationalCyclotomicZHatField a E hE hAbelian
  convert! coordinate using 1

noncomputable def
    compRestrictNormalHomInfiniteGlobalArtinRationalCyclotomicDataOfNumberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E' : FiniteGaloisIntermediateField K Ω)
    (hE' : NumberField E')
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois ℚ E)
    (f : (E' ≃ₐ[K] E') →* Gal(E / ℚ))
    (hnat :
      letI : NumberField E' := hE'
      letI : NumberField E := hE
      letI : IsAbelianGalois ℚ E := hAbelian
      f.comp (globalArtinMonoidHomOfNumberField K E' hE') =
        (globalArtinMonoidHom (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)) :
    letI : NumberField E' := hE'
    letI : NumberField E := hE
    letI : IsAbelianGalois ℚ E := hAbelian
    {x : Gal(E / ℚ) × Gal(E / ℚ) × Gal(E / ℚ) //
      x.1 = x.2.1 ∧ x.2.1 = x.2.2} := by
  letI : NumberField E' := hE'
  letI : NumberField E := hE
  letI : IsAbelianGalois ℚ E := hAbelian
  let relativeData :=
    compRestrictNormalHomInfiniteGlobalArtinNaturalityDataOfNumberField
      K Ω a E' hE' f
      ((globalArtinMonoidHom (K := ℚ) (L := E)).comp
        (IdeleGroup.norm ℚ K))
      hnat
  have hcomp :
      ((globalArtinMonoidHom (K := ℚ) (L := E)).comp
        (IdeleGroup.norm ℚ K)) a =
        globalArtinMonoidHom (K := ℚ) (L := E)
          (IdeleGroup.norm ℚ K a) :=
    rfl
  exact
    ⟨(relativeData.1,
        ((globalArtinMonoidHom (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)) a,
        AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin
            (IdeleGroup.norm ℚ K a))),
      relativeData.2,
      hcomp.trans
        (restrictNormalHom_rationalCyclotomicZHatGlobalArtin_of_structures
          (IdeleGroup.norm ℚ K a) E hE hAbelian).symm⟩

theorem rationalCyclotomicZHatGlobalArtin_denseRange :
    DenseRange rationalCyclotomicZHatGlobalArtin :=
  infiniteGlobalArtinMonoidHom_denseRange
    ℚ rationalCyclotomicZHatField

set_option maxRecDepth 4096 in
@[simp]
theorem
    rationalCyclotomicZHatGlobalArtin_rationalPositiveArchimedeanIdele
    (r : ℝ≥0ˣ) :
    rationalCyclotomicZHatGlobalArtin
        (rationalPositiveArchimedeanIdele r) =
      1 := by
  let
      (E :
        FiniteGaloisIntermediateField
          ℚ rationalCyclotomicZHatField) :
      NumberField E :=
    NumberField.of_module_finite ℚ E
  let
      (E :
        FiniteGaloisIntermediateField
          ℚ rationalCyclotomicZHatField) :
      IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  apply (InfiniteGalois.continuousMulEquivToLimit ℚ rationalCyclotomicZHatField).injective
  apply Subtype.ext
  funext E
  let g := rationalCyclotomicZHatGlobalArtin (rationalPositiveArchimedeanIdele r)
  have pr : AlgEquiv.restrictNormalHom E.unop g = 1 := by
    calc
      _ = _ := restrictNormalHom_rationalCyclotomicZHatGlobalArtin (rationalPositiveArchimedeanIdele r) E.unop
      _ = 1 := globalArtinMonoidHom_rationalPositiveArchimedeanIdele (L := E.unop) r
  have pone : AlgEquiv.restrictNormalHom E.unop (1 : Gal(rationalCyclotomicZHatField / ℚ)) = 1 :=
    map_one _
  exact pr.trans pone.symm

theorem
    exists_normOneIdele_same_rationalCyclotomicZHatGlobalArtin
    (a : IdeleGroup ℚ) :
    ∃ b : IdeleGroup.normOneSubgroup (K := ℚ),
      rationalCyclotomicZHatGlobalArtin b =
        rationalCyclotomicZHatGlobalArtin a := by
  let r := IdeleGroup.absoluteNorm a
  refine
    ⟨⟨a * rationalPositiveArchimedeanIdele r, ?_⟩,
      ?_⟩
  · change
      IdeleGroup.absoluteNorm
          (a * rationalPositiveArchimedeanIdele r) =
        1
    rw [map_mul,
      rationalPositiveArchimedeanIdele_absoluteNorm]
    simp [r]
  · change
      rationalCyclotomicZHatGlobalArtin
          (a * rationalPositiveArchimedeanIdele r) =
        rationalCyclotomicZHatGlobalArtin a
    rw [map_mul,
      rationalCyclotomicZHatGlobalArtin_rationalPositiveArchimedeanIdele,
      mul_one]

theorem rationalCyclotomicZHatGlobalArtin_normOne_denseRange :
    DenseRange
      (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatGlobalArtin b) := by
  apply rationalCyclotomicZHatGlobalArtin_denseRange.mono
  rintro σ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ :=
    exists_normOneIdele_same_rationalCyclotomicZHatGlobalArtin a
  exact ⟨b, hb⟩

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicIdeleValue
section
noncomputable section

open scoped Topology

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation

noncomputable def rationalCyclotomicZHatIdeleValue :
    IdeleGroup ℚ →ₜ* Multiplicative ZHat :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    rationalCyclotomicZHatFieldGalEquivZHat).comp
      rationalCyclotomicZHatGlobalArtin

@[simp]
theorem rationalCyclotomicZHatIdeleValue_apply
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValue a =
      rationalCyclotomicZHatFieldGalEquivZHat
        (rationalCyclotomicZHatGlobalArtin a) :=
  rfl

theorem rationalCyclotomicZHatIdeleValue_denseRange :
    DenseRange rationalCyclotomicZHatIdeleValue := by
  change
    DenseRange
      (fun a =>
        rationalCyclotomicZHatFieldGalEquivZHat
          (rationalCyclotomicZHatGlobalArtin a))
  exact
    rationalCyclotomicZHatFieldGalEquivZHat.surjective.denseRange.comp
      rationalCyclotomicZHatGlobalArtin_denseRange
      rationalCyclotomicZHatFieldGalEquivZHat.continuous

theorem rationalCyclotomicZHatIdeleValue_normOne_denseRange :
    DenseRange
      (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatIdeleValue b) := by
  change
    DenseRange
      (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatFieldGalEquivZHat
          (rationalCyclotomicZHatGlobalArtin b))
  exact
    rationalCyclotomicZHatFieldGalEquivZHat.surjective.denseRange.comp
      rationalCyclotomicZHatGlobalArtin_normOne_denseRange
      rationalCyclotomicZHatFieldGalEquivZHat.continuous

variable (K : Type) [Field K] [NumberField K]

local instance
    (E : FiniteGaloisIntermediateField
      ℚ rationalCyclotomicZHatField) :
    IsAbelianGalois ℚ E :=
  IsAbelianGalois.of_algHom E.toIntermediateField.val

@[simp]
theorem
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom
    (a : IdeleGroup K) :
    numberFieldCyclotomicZHatCompositumRestriction K
        (infiniteGlobalArtinMonoidHom K
          (numberFieldCyclotomicZHatCompositum K) a) =
      rationalCyclotomicZHatGlobalArtin
        (IdeleGroup.norm ℚ K a) := by
  apply
    (InfiniteGalois.continuousMulEquivToLimit
      ℚ rationalCyclotomicZHatField).injective
  apply Subtype.ext
  funext Eop
  let E := Eop.unop
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let P :=
    numberFieldCyclotomicZHatFiniteGaloisLayerInCompositum K E
  let : NumberField P :=
    numberFieldCyclotomicZHatFiniteLayerInCompositum_numberField K E
  let : Algebra E P :=
    rationalCyclotomicZHatFiniteLayerInCompositum_algebra K E
  let : SMul E P :=
    rationalCyclotomicZHatFiniteLayerInCompositum_smul K E
  let : Module E P := Algebra.toModule
  let : IsScalarTower ℚ E P :=
    rationalCyclotomicZHatFiniteLayerInCompositum_scalarTower K E
  let : IsAbelianGalois K P :=
    numberFieldCyclotomicZHatFiniteLayerInCompositum_isAbelianGalois K E
  have hcomm :
      (IntermediateField.restrictRestrictAlgEquivMapHom
          ℚ E K P).comp
          (globalArtinMonoidHom
            (K := K) (L := P)) =
        (globalArtinMonoidHom
          (K := ℚ) (L := E)).comp
            (IdeleGroup.norm ℚ K) := by
    have hr :
        IntermediateField.restrictRestrictAlgEquivMapHom
            ℚ E K P =
          (AlgEquiv.restrictNormalHom E).comp
            (AlgEquiv.restrictScalarsHom ℚ) := by
      ext σ x
      exact rfl
    rw [hr]
    exact
      globalArtinMonoidHom_norm_restriction
        (K := ℚ) (L := E)
        (K' := K)
        (L' := P)
  have hPProjection :
      AlgEquiv.restrictNormalHom P
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K) a) =
        globalArtinMonoidHom (K := K) (L := P) a :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom
      K (numberFieldCyclotomicZHatCompositum K) a P
  have hQProjection :
      AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin
            (IdeleGroup.norm ℚ K a)) =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) :=
    restrictNormalHom_rationalCyclotomicZHatGlobalArtin
      (IdeleGroup.norm ℚ K a) E
  change
    AlgEquiv.restrictNormalHom E
        (numberFieldCyclotomicZHatCompositumRestriction K
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K) a)) =
      AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin
          (IdeleGroup.norm ℚ K a))
  calc
    AlgEquiv.restrictNormalHom E
          (numberFieldCyclotomicZHatCompositumRestriction K
            (infiniteGlobalArtinMonoidHom K
              (numberFieldCyclotomicZHatCompositum K) a)) =
        IntermediateField.restrictRestrictAlgEquivMapHom ℚ E K
          P
          (AlgEquiv.restrictNormalHom
            P
            (infiniteGlobalArtinMonoidHom K
              (numberFieldCyclotomicZHatCompositum K) a)) :=
      restrictNormalHom_numberFieldCyclotomicZHatCompositumRestriction
        K E
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K) a)
    _ = IntermediateField.restrictRestrictAlgEquivMapHom ℚ E K
          P
          (globalArtinMonoidHom
            (K := K) (L := P) a) :=
      congrArg
        (IntermediateField.restrictRestrictAlgEquivMapHom ℚ E K P)
        hPProjection
    _ = globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) :=
      DFunLike.congr_fun hcomm a
    _ = AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin
            (IdeleGroup.norm ℚ K a)) := by
      exact hQProjection.symm

@[simp]
theorem cyclotomicZHatIntersectionDegree_rat :
    cyclotomicZHatIntersectionDegree ℚ = 1 :=
  Nat.dvd_one.mp (by
    simpa using
      (cyclotomicZHatIntersectionDegree_dvd_finrank ℚ))

noncomputable def cyclotomicZHatNormComposite :
    Additive (IdeleGroup K) →+ ZHat :=
  MonoidHom.toAdditive
    (rationalCyclotomicZHatIdeleValue.toMonoidHom.comp
      (IdeleGroup.norm ℚ K))

@[simp]
theorem cyclotomicZHatNormComposite_apply
    (a : IdeleGroup K) :
    cyclotomicZHatNormComposite K (Additive.ofMul a) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue
          (IdeleGroup.norm ℚ K a)) :=
  rfl

theorem cyclotomicZHatNormComposite_baseIdeleInclusion
    (a : IdeleGroup ℚ) :
    cyclotomicZHatNormComposite K
        (Additive.ofMul
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K)
            (RelativeIdeleGroup.inclusion ℚ K a))) =
      Module.finrank ℚ K •
        Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue a) := by
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue
          (IdeleGroup.norm ℚ K
            (relativeIdeleBaseChangeMulEquiv
              (K := ℚ) (L := K)
              (RelativeIdeleGroup.inclusion ℚ K a)))) =
      Module.finrank ℚ K •
        Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue a)
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv,
    RelativeIdeleGroup.norm_inclusion, map_pow,
    toAdd_pow]

theorem
    nsmulImage_rationalCyclotomicZHatIdeleValue_range_le_normComposite_range :
    nsmulImage
        ((AddEquiv.additiveMultiplicative ZHat).toAddMonoidHom.comp
          (MonoidHom.toAdditive
            rationalCyclotomicZHatIdeleValue.toMonoidHom)).range
        (Module.finrank ℚ K) ≤
      (cyclotomicZHatNormComposite K).range := by
  intro z hz
  rw [mem_nsmulImage_iff] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨a, rfl⟩ := hx
  refine
    ⟨Additive.ofMul
        (relativeIdeleBaseChangeMulEquiv
          (K := ℚ) (L := K)
          (RelativeIdeleGroup.inclusion ℚ K
            (Additive.toMul a))),
      ?_⟩
  exact
    cyclotomicZHatNormComposite_baseIdeleInclusion
      K (Additive.toMul a)

theorem finiteCyclotomicLayer_normArtin_range
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    let C :=
      numberFieldCyclotomicZHatFiniteCompositum K E
    ((globalArtinMonoidHom
        (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)).range =
      (IntermediateField.restrictRestrictAlgEquivMapHom
        ℚ E K C).range := by
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let C :=
    numberFieldCyclotomicZHatFiniteCompositum K E
  let r :
      (C ≃ₐ[K] C) →* (E ≃ₐ[ℚ] E) :=
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ E K C
  have hcomm :
      r.comp
          (globalArtinMonoidHom
            (K := K) (L := C)) =
        (globalArtinMonoidHom
          (K := ℚ) (L := E)).comp
            (IdeleGroup.norm ℚ K) :=
    by
      have hr :
          r =
            (AlgEquiv.restrictNormalHom E).comp
              (AlgEquiv.restrictScalarsHom ℚ) := by
        ext σ x
        exact rfl
      rw [hr]
      exact
        globalArtinMonoidHom_norm_restriction
          (K := ℚ) (L := E) (K' := K) (L' := C)
  apply le_antisymm
  · rintro σ ⟨a, rfl⟩
    refine
      ⟨globalArtinMonoidHom
          (K := K) (L := C) a,
        ?_⟩
    exact DFunLike.congr_fun hcomm a
  · rintro σ ⟨τ, rfl⟩
    obtain ⟨a, ha⟩ :=
      globalArtinMonoidHom_surjective
        (K := K) (L := C) τ
    refine ⟨a, ?_⟩
    have h := DFunLike.congr_fun hcomm a
    change
      r (globalArtinMonoidHom (K := K) (L := C) a) =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) at h
    calc
      globalArtinMonoidHom
            (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) =
          r (globalArtinMonoidHom (K := K) (L := C) a) := h.symm
      _ = r τ := congrArg r ha

theorem finiteCyclotomicLayer_normArtin_range_eq_fixingSubgroup
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    ((globalArtinMonoidHom
        (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)).range =
      (numberFieldCyclotomicZHatFiniteIntersection K E).fixingSubgroup := by
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  rw [finiteCyclotomicLayer_normArtin_range K E]
  exact
    numberFieldCyclotomicZHatFiniteCompositum_restriction_range
      K E

theorem
    ideleNorm_mem_cyclotomicZHatIntersection_relativeIdeleNorm_range
    (a : IdeleGroup K) :
    let hle :
        numberFieldCyclotomicZHatIntersection K ≤
          rationalCyclotomicZHatField :=
      inf_le_right
    let E :=
      (numberFieldCyclotomicZHatIntersection K).restrict hle
    letI : FiniteDimensional ℚ E :=
      (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finiteDimensional
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    IdeleGroup.norm ℚ K a ∈
      (RelativeIdeleGroup.norm ℚ E).range := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let E :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  let : FiniteDimensional ℚ E :=
    (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finiteDimensional
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let eEK : E →ₐ[ℚ] K :=
    (numberFieldCyclotomicZHatIntersectionEmbedding K).comp
      (IntermediateField.restrictAlgEquiv hle).symm.toAlgHom
  let : Algebra E K :=
    eEK.toRingHom.toAlgebra
  let : IsScalarTower ℚ E K :=
    IsScalarTower.of_algebraMap_eq'
      eEK.comp_algebraMap.symm
  let : FiniteDimensional E K :=
    FiniteDimensional.right ℚ E K
  let b : RelativeIdeleGroup ℚ K :=
    (relativeIdeleBaseChangeMulEquiv
      (K := ℚ) (L := K)).symm a
  let t : TowerRelativeIdeleGroup ℚ E K :=
    (towerRelativeIdeleEquiv ℚ E K).symm b
  refine
    ⟨TowerRelativeIdeleGroup.norm ℚ E K t,
      ?_⟩
  calc
    RelativeIdeleGroup.norm ℚ E
          (TowerRelativeIdeleGroup.norm
            ℚ E K t) =
        RelativeIdeleGroup.norm ℚ K
          (towerRelativeIdeleEquiv
            ℚ E K t) :=
      TowerRelativeIdeleGroup.norm_transitive_flatten ℚ E K t
    _ = RelativeIdeleGroup.norm ℚ K b := by
      rw [show
        towerRelativeIdeleEquiv ℚ E K t = b by
          simp [t]]
    _ = IdeleGroup.norm ℚ K
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K) b) :=
      (IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv
        ℚ K b).symm
    _ = IdeleGroup.norm ℚ K a := by
      rw [show
        relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K) b = a by
          simp [b]]

theorem
    rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
    (a : IdeleGroup K) :
    rationalCyclotomicZHatGlobalArtin
          (IdeleGroup.norm ℚ K a) ∈
      ((numberFieldCyclotomicZHatIntersection K).restrict
        (show
          numberFieldCyclotomicZHatIntersection K ≤
            rationalCyclotomicZHatField from
          inf_le_right)).fixingSubgroup := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let E₀ :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  let : FiniteDimensional ℚ E₀ :=
    (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finiteDimensional
  let : NumberField E₀ :=
    NumberField.of_module_finite ℚ E₀
  let : IsAbelianGalois ℚ rationalCyclotomicZHatField :=
    rationalCyclotomicZHatField_isAbelianGalois
  let inclusion : E₀ →ₐ[ℚ] rationalCyclotomicZHatField :=
    E₀.val.toRingHom.toRatAlgHom
  let E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField :=
    { toIntermediateField := E₀
      finiteDimensional := inferInstance
      isGalois :=
        (IsAbelianGalois.of_algHom (K := ℚ) (L := E₀)
          (M := rationalCyclotomicZHatField) inclusion).toIsGalois }
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  have hnorm :
      IdeleGroup.norm ℚ K a ∈
        (RelativeIdeleGroup.norm ℚ E).range := by
    change
      IdeleGroup.norm ℚ K a ∈
        (RelativeIdeleGroup.norm ℚ E₀).range
    simpa only [E₀, hle] using
      ideleNorm_mem_cyclotomicZHatIntersection_relativeIdeleNorm_range
        K a
  obtain ⟨z, hz⟩ := hnorm
  let : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom (K := ℚ) (L := E)
      (M := rationalCyclotomicZHatField)
      (show E →ₐ[ℚ] rationalCyclotomicZHatField from
        E.toIntermediateField.val.toRingHom.toRatAlgHom)
  have hfinite :
      globalArtinMonoidHom
          (K := ℚ) (L := E)
          (IdeleGroup.norm ℚ K a) =
        1 := by
    rw [← hz]
    exact
      globalArtinMonoidHom_relativeIdeleNorm_eq_one
        (K := ℚ) (L := E) z
  change
    rationalCyclotomicZHatGlobalArtin
          (IdeleGroup.norm ℚ K a) ∈
      E.fixingSubgroup
  rw [
    FiniteGaloisIntermediateField.mem_fixingSubgroup_iff]
  calc
    AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin
            (IdeleGroup.norm ℚ K a)) =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) :=
      restrictNormalHom_rationalCyclotomicZHatGlobalArtin
        (IdeleGroup.norm ℚ K a) E
    _ = 1 := hfinite

theorem
    rationalCyclotomicZHatGlobalArtin_norm_denseRange_in_intersection_fixingSubgroup :
    let hle :
        numberFieldCyclotomicZHatIntersection K ≤
          rationalCyclotomicZHatField :=
      inf_le_right
    let F :=
      (numberFieldCyclotomicZHatIntersection K).restrict hle
    DenseRange
      (fun a : IdeleGroup K =>
        (⟨rationalCyclotomicZHatGlobalArtin
              (IdeleGroup.norm ℚ K a),
            rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
              K a⟩ :
          F.fixingSubgroup)) := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let F :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  change
    DenseRange
      (fun a : IdeleGroup K =>
        (⟨rationalCyclotomicZHatGlobalArtin
              (IdeleGroup.norm ℚ K a),
            rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
              K a⟩ :
          F.fixingSubgroup))
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨σ, hσU⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨U₀, hU₀open, hUeq⟩ := hU
  have hσU₀ :
      σ.1 ∈ U₀ := by
    have hσpre :
        σ ∈
          Subtype.val ⁻¹' U₀ := by
      exact hUeq.symm ▸ hσU
    exact hσpre
  let V :
      Set
        (rationalCyclotomicZHatField ≃ₐ[ℚ]
          rationalCyclotomicZHatField) :=
    (Homeomorph.mulLeft
      σ.1) ⁻¹' U₀
  have hVopen : IsOpen V :=
    hU₀open.preimage
      (Homeomorph.mulLeft
        σ.1).continuous
  have hVone : ((1 : F.fixingSubgroup).1) ∈ V := by
    change
      σ.1 * (1 : F.fixingSubgroup).1 ∈ U₀
    rw [show
      σ.1 * (1 : F.fixingSubgroup).1 = σ.1 by
        exact congrArg Subtype.val (mul_one σ)]
    exact hσU₀
  have hVnhds :
      V ∈ 𝓝 ((1 : F.fixingSubgroup).1) :=
    hVopen.mem_nhds hVone
  have hkrull :=
    InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
      (k := ℚ) (K := rationalCyclotomicZHatField) V
  obtain ⟨E, hEV⟩ :=
    hkrull.mp hVnhds
  let hENumberField : NumberField E :=
    NumberField.of_module_finite ℚ E
  let : NumberField E := hENumberField
  let hEAbelian : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  let : IsAbelianGalois ℚ E := hEAbelian
  have hσfix :
      ∀ x : rationalCyclotomicZHatField,
        x ∈ F →
          σ.1 x = x := by
    exact
      (IntermediateField.mem_fixingSubgroup_iff F σ.1).1
        σ.property
  have hrestrictFix :
      AlgEquiv.restrictNormalHom E
          σ.1 ∈
        (numberFieldCyclotomicZHatFiniteIntersection K E).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    have hxF :
        ((x : E) : rationalCyclotomicZHatField) ∈ F := by
      apply
        (IntermediateField.mem_restrict hle
          ((x : E) : rationalCyclotomicZHatField)).2
      exact
        numberFieldCyclotomicZHatFiniteIntersection_coe_mem_intersection
          K E x hx
    calc
      (((AlgEquiv.restrictNormalHom E
            σ.1) x : E) :
          rationalCyclotomicZHatField) =
          σ.1
            ((x : E) : rationalCyclotomicZHatField) :=
        AlgEquiv.restrictNormal_commutes
          σ.1 E x
      _ = ((x : E) : rationalCyclotomicZHatField) :=
        hσfix ((x : E) : rationalCyclotomicZHatField) hxF
  have hrestrictRange :
      AlgEquiv.restrictNormalHom E
          σ.1 ∈
        ((globalArtinMonoidHom
            (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)).range := by
    rw [
      finiteCyclotomicLayer_normArtin_range_eq_fixingSubgroup
        K E]
    exact hrestrictFix
  obtain ⟨a, ha⟩ := hrestrictRange
  let τ :
      F.fixingSubgroup :=
    ⟨rationalCyclotomicZHatGlobalArtin
        (IdeleGroup.norm ℚ K a),
      rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
        K a⟩
  let δ : F.fixingSubgroup := σ⁻¹ * τ
  have hδ :
      δ.1 = (σ.1)⁻¹ * τ.1 :=
    rfl
  have hτ :
      τ.1 =
        rationalCyclotomicZHatGlobalArtin
          (IdeleGroup.norm ℚ K a) :=
    rfl
  have ha' :
      globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) =
        AlgEquiv.restrictNormalHom E σ.1 := by
    simpa only [MonoidHom.comp_apply] using ha
  have hτProjection :
      AlgEquiv.restrictNormalHom E τ.1 =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) := by
    rw [hτ]
    change
      AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom
            ℚ rationalCyclotomicZHatField
            (IdeleGroup.norm ℚ K a)) =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a)
    exact
      restrictNormalHom_rationalCyclotomicZHatGlobalArtin_of_structures
        (IdeleGroup.norm ℚ K a) E hENumberField hEAbelian
  have hrestrictEq :
      AlgEquiv.restrictNormalHom E τ.1 =
        AlgEquiv.restrictNormalHom E σ.1 :=
    hτProjection.trans ha'
  have hfixE :
      δ.1 ∈ E.fixingSubgroup := by
    apply
      (IntermediateField.mem_fixingSubgroup_iff
        E.toIntermediateField δ.1).2
    intro x hx
    have hrestrictedValue :=
      congrArg
        (fun f : E ≃ₐ[ℚ] E => f ⟨x, hx⟩)
        hrestrictEq
    have hτx : τ.1 x = σ.1 x := by
      calc
        τ.1 x =
            ((AlgEquiv.restrictNormalHom E τ.1)
              ⟨x, hx⟩ : E) :=
          (AlgEquiv.restrictNormal_commutes
            τ.1 E ⟨x, hx⟩).symm
        _ =
            ((AlgEquiv.restrictNormalHom E σ.1)
              ⟨x, hx⟩ : E) :=
          congrArg Subtype.val hrestrictedValue
        _ = σ.1 x :=
          AlgEquiv.restrictNormal_commutes
            σ.1 E ⟨x, hx⟩
    calc
      δ.1 x = ((σ.1)⁻¹ * τ.1) x :=
        congrArg (fun f => f x) hδ
      _ = (σ.1)⁻¹ (τ.1 x) := rfl
      _ = (σ.1)⁻¹ (σ.1 x) :=
        congrArg
          (fun y : rationalCyclotomicZHatField =>
            (σ.1)⁻¹ y)
          hτx
      _ = x := (σ.1).symm_apply_apply x
  have hmemV :
      δ.1 ∈ V :=
    hEV hfixE
  have hτU₀ :
      τ.1 ∈ U₀ := by
    change σ.1 * δ.1 ∈ U₀ at hmemV
    have hcancel : σ * δ = τ := by
      dsimp only [δ]
      exact mul_inv_cancel_left σ τ
    have hcancelVal := congrArg Subtype.val hcancel
    change σ.1 * δ.1 = τ.1 at hcancelVal
    rw [hcancelVal] at hmemV
    exact hmemV
  have hτU : τ ∈ U := by
    have hτpre : τ ∈ Subtype.val ⁻¹' U₀ :=
      hτU₀
    exact hUeq ▸ hτpre
  exact ⟨τ, hτU, ⟨a, rfl⟩⟩

theorem cyclotomicZHatNormComposite_mem_mulNat_range
    (a : Additive (IdeleGroup K)) :
    cyclotomicZHatNormComposite K a ∈
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range := by
  let σ :=
    rationalCyclotomicZHatGlobalArtin
      (IdeleGroup.norm ℚ K (Additive.toMul a))
  have hfix :
      σ ∈
        ((numberFieldCyclotomicZHatIntersection K).restrict
          (show
            numberFieldCyclotomicZHatIntersection K ≤
              rationalCyclotomicZHatField from
            inf_le_right)).fixingSubgroup := by
    exact
      rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
        K (Additive.toMul a)
  have hmap :
      rationalCyclotomicZHatFieldGalEquivZHat σ ∈
        ((numberFieldCyclotomicZHatIntersection K).restrict
          (show
            numberFieldCyclotomicZHatIntersection K ≤
              rationalCyclotomicZHatField from
            inf_le_right)).fixingSubgroup.map
          rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom :=
    ⟨σ, hfix, rfl⟩
  have hadd :
      Multiplicative.toAdd
          (rationalCyclotomicZHatFieldGalEquivZHat σ) ∈
        Subgroup.toAddSubgroup'
          (((numberFieldCyclotomicZHatIntersection K).restrict
            (show
              numberFieldCyclotomicZHatIntersection K ≤
                rationalCyclotomicZHatField from
              inf_le_right)).fixingSubgroup.map
          rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom) := by
    rw [Subgroup.mem_toAddSubgroup']
    simpa using hmap
  rw [
    rationalCyclotomicZHatFieldGal_fixingSubgroup_image_eq_mulNat_range
      K] at hadd
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatFieldGalEquivZHat σ) ∈
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range
  exact hadd

theorem cyclotomicZHatNormComposite_range_le_mulNat_range :
    (cyclotomicZHatNormComposite K).range ≤
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range := by
  rintro _ ⟨a, rfl⟩
  exact cyclotomicZHatNormComposite_mem_mulNat_range K a

noncomputable def cyclotomicZHatNormCompositeInMulNatRange :
    Additive (IdeleGroup K) →+
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range :=
  (cyclotomicZHatNormComposite K).codRestrict
    (zHatMulNat
    (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range
    (cyclotomicZHatNormComposite_mem_mulNat_range K)

theorem cyclotomicZHatNormCompositeInMulNatRange_denseRange :
    DenseRange
      (cyclotomicZHatNormCompositeInMulNatRange K) := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let F :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  let H := F.fixingSubgroup
  let f := cyclotomicZHatIntersectionDegree K
  let R :=
    (zHatMulNat f).toAddMonoidHom.range
  let e :=
    rationalCyclotomicZHatFieldGalEquivZHat
  have himage :
      (H.map e.toMonoidHom).toAddSubgroup' = R := by
    simpa only [H, F, f, R, e] using
      (rationalCyclotomicZHatFieldGal_fixingSubgroup_image_eq_mulNat_range
        K)
  let g : H → R :=
    fun σ =>
      ⟨Multiplicative.toAdd (e σ.1), by
        have hσ :
            Multiplicative.toAdd (e σ.1) ∈
              (H.map e.toMonoidHom).toAddSubgroup' := by
          rw [Subgroup.mem_toAddSubgroup']
          exact ⟨σ.1, σ.2, rfl⟩
        rw [himage] at hσ
        exact hσ⟩
  have hgContinuous : Continuous g := by
    apply Continuous.subtype_mk
    change
      Continuous
        (fun σ : H =>
          e σ.1)
    exact e.continuous.comp continuous_subtype_val
  have hgSurjective : Function.Surjective g := by
    intro z
    have hz :
        z.1 ∈
          (H.map e.toMonoidHom).toAddSubgroup' := by
      rw [himage]
      exact z.2
    rw [Subgroup.mem_toAddSubgroup'] at hz
    obtain ⟨σ, hσ, hσz⟩ := hz
    refine ⟨⟨σ, hσ⟩, ?_⟩
    apply Subtype.ext
    exact congrArg Multiplicative.toAdd hσz
  have hnormDense :
      DenseRange
        (fun a : IdeleGroup K =>
          (⟨rationalCyclotomicZHatGlobalArtin
                (IdeleGroup.norm ℚ K a),
              rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
                K a⟩ :
            H)) := by
    simpa only [H, F] using
      (rationalCyclotomicZHatGlobalArtin_norm_denseRange_in_intersection_fixingSubgroup
        K)
  have hcompDense :
      DenseRange
        (fun a : IdeleGroup K =>
          g
            (⟨rationalCyclotomicZHatGlobalArtin
                  (IdeleGroup.norm ℚ K a),
                rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
                  K a⟩ :
              H)) :=
    hgSurjective.denseRange.comp
      hnormDense hgContinuous
  apply hcompDense.mono
  rintro z ⟨a, rfl⟩
  refine ⟨Additive.ofMul a, ?_⟩
  apply Subtype.ext
  rfl

noncomputable def normalizedCyclotomicZHatIdeleValue :
    Additive (IdeleGroup K) →+ ZHat :=
  (zHatDivide
    (cyclotomicZHatIntersectionDegree K)
    (cyclotomicZHatIntersectionDegree_pos K)).toAddMonoidHom.comp
      (cyclotomicZHatNormCompositeInMulNatRange K)

theorem normalizedCyclotomicZHatIdeleValue_denseRange :
    DenseRange (normalizedCyclotomicZHatIdeleValue K) := by
  change
    DenseRange
      (fun a =>
        zHatDivide
          (cyclotomicZHatIntersectionDegree K)
          (cyclotomicZHatIntersectionDegree_pos K)
          (cyclotomicZHatNormCompositeInMulNatRange K a))
  exact
    (zHatMulNatRangeEquiv
        (cyclotomicZHatIntersectionDegree K)
        (cyclotomicZHatIntersectionDegree_pos K)).symm.surjective.denseRange.comp
      (cyclotomicZHatNormCompositeInMulNatRange_denseRange K)
      (zHatDivide
        (cyclotomicZHatIntersectionDegree K)
        (cyclotomicZHatIntersectionDegree_pos K)).continuous

theorem cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
    (a : Additive (IdeleGroup K)) :
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleValue K a =
      cyclotomicZHatNormComposite K a := by
  exact
    zHatMulNat_zHatDivide
      (cyclotomicZHatIntersectionDegree K)
      (cyclotomicZHatIntersectionDegree_pos K)
      (cyclotomicZHatNormCompositeInMulNatRange K a)

theorem normalizedCyclotomicZHatIdeleValue_baseIdeleInclusion
    (a : IdeleGroup ℚ) :
    normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K)
            (RelativeIdeleGroup.inclusion ℚ K a))) =
      (Module.finrank ℚ K /
          cyclotomicZHatIntersectionDegree K) •
        Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue a) := by
  apply
    zHatMulNat_injective
      (cyclotomicZHatIntersectionDegree_pos K)
  rw [zHatMulNat_apply, zHatMulNat_apply,
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue,
    cyclotomicZHatNormComposite_baseIdeleInclusion,
    ← mul_nsmul,
    Nat.div_mul_cancel
      (cyclotomicZHatIntersectionDegree_dvd_finrank K)]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicPrincipalIdele
section
open scoped BigOperators Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain ClassFormation

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance rationalCyclotomicPrimePowerNumberField
    (p : Nat.Primes) (k : ℕ) :
    NumberField
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrimePowerIsGalois
    (p : Nat.Primes) (k : ℕ) :
    IsGalois ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_isGalois
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrimePowerIsAbelianGalois
    (p : Nat.Primes) (k : ℕ) :
  IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  IsAbelianGalois.of_algHom
    (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩).val

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

noncomputable local instance
    cyclotomicPrincipalLevelIsAbelianGalois
    (m : ℕ+) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) := by
  have : IsGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
    inferInstance
  let e :=
    IsCyclotomicExtension.Rat.galEquivZMod
      (m : ℕ) (KummerTheory.rationalCyclotomicLevel m)
  exact
    { is_comm.comm σ τ := by
        apply e.injective
        simp only [map_mul]
        exact mul_comm _ _ }

theorem finiteSubfieldOfRationalCyclotomicField_le_level
    (E :
      IntermediateField ℚ
        KummerTheory.rationalCyclotomicField)
    [FiniteDimensional ℚ E] :
    ∃ n : ℕ+,
      E ≤ KummerTheory.rationalCyclotomicLevel n := by
  classical
  have hdirected :
      Directed (· ≤ ·)
        (KummerTheory.rationalCyclotomicLevel :
          ℕ+ →
            IntermediateField ℚ
              KummerTheory.rationalCyclotomicField) := by
    intro m n
    refine ⟨m * n, ?_, ?_⟩
    · apply KummerTheory.rationalCyclotomicLevel_mono
      exact ⟨(n : ℕ), rfl⟩
    · apply KummerTheory.rationalCyclotomicLevel_mono
      exact ⟨(m : ℕ), by simp [Nat.mul_comm]⟩
  have helement :
      ∀ x : KummerTheory.rationalCyclotomicField,
        ∃ n : ℕ+,
          x ∈ KummerTheory.rationalCyclotomicLevel n := by
    intro x
    have hx :
        x ∈
          ⋃ n : ℕ+,
            (KummerTheory.rationalCyclotomicLevel n :
              Set KummerTheory.rationalCyclotomicField) := by
      rw [← IntermediateField.coe_iSup_of_directed hdirected,
        KummerTheory.iSup_rationalCyclotomicLevel]
      exact Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact ⟨n, hn⟩
  let levelIndex :
      KummerTheory.rationalCyclotomicField → ℕ+ :=
    fun x => Classical.choose (helement x)
  have hlevelIndex
      (x : KummerTheory.rationalCyclotomicField) :
      x ∈
        KummerTheory.rationalCyclotomicLevel
          (levelIndex x) :=
    Classical.choose_spec (helement x)
  have hmoduleFinite : E.toSubmodule.FG :=
    Submodule.FG.of_finite
  have hfg : E.FG :=
    E.fg_of_fg_toSubalgebra
      (Subalgebra.fg_of_fg_toSubmodule hmoduleFinite)
  obtain ⟨s, hsFinite, hsE⟩ :=
    IntermediateField.fg_def.mp hfg
  let t : Finset KummerTheory.rationalCyclotomicField :=
    hsFinite.toFinset
  let N : ℕ :=
    ∏ x ∈ t, (levelIndex x : ℕ)
  have hNpos : 0 < N := by
    dsimp only [N]
    exact Finset.prod_pos fun x _ => (levelIndex x).property
  let n : ℕ+ := ⟨N, hNpos⟩
  refine ⟨n, ?_⟩
  rw [← hsE, IntermediateField.adjoin_le_iff]
  intro x hx
  have hxt : x ∈ t := by
    simpa only [t, Set.Finite.mem_toFinset] using hx
  have hdiv :
      (levelIndex x : ℕ) ∣ (n : ℕ) := by
    change
      (levelIndex x : ℕ) ∣
        ∏ y ∈ t, (levelIndex y : ℕ)
    exact
      Finset.dvd_prod_of_mem
        (fun y => (levelIndex y : ℕ)) hxt
  exact
    KummerTheory.rationalCyclotomicLevel_mono hdiv
      (hlevelIndex x)

theorem finiteSubfieldOfRationalCyclotomicZHatField_mapsIntoLevel
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    ∃ (n : ℕ+)
        (F :
          IntermediateField ℚ
            KummerTheory.rationalCyclotomicField)
        (_e : E ≃ₐ[ℚ] F),
      F ≤ KummerTheory.rationalCyclotomicLevel n := by
  let hfull :
      rationalCyclotomicZHatField ≤
        KummerTheory.rationalCyclotomicField :=
    IntermediateField.lift_le
      KummerTheory.rationalCyclotomicTorsionFixedField
  let i :
      rationalCyclotomicZHatField →ₐ[ℚ]
        KummerTheory.rationalCyclotomicField :=
    IntermediateField.inclusion hfull
  let F :
      IntermediateField ℚ
        KummerTheory.rationalCyclotomicField :=
    (E : IntermediateField ℚ
      rationalCyclotomicZHatField).map i
  let e : E ≃ₐ[ℚ] F :=
    IntermediateField.equivMap
      (E : IntermediateField ℚ
        rationalCyclotomicZHatField) i
  let _ : FiniteDimensional ℚ F :=
    e.toLinearEquiv.finiteDimensional
  obtain ⟨n, hn⟩ :=
    finiteSubfieldOfRationalCyclotomicField_le_level F
  exact ⟨n, F, e, hn⟩

private theorem rationalCyclotomicFullRestrictionToZHat_commutes
    (σ : KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
      KummerTheory.rationalCyclotomicField)
    (x : rationalCyclotomicZHatField) :
    (IntermediateField.inclusion
        (IntermediateField.lift_le
          KummerTheory.rationalCyclotomicTorsionFixedField))
        (rationalCyclotomicFullRestrictionToZHat σ x) =
      σ
        ((IntermediateField.inclusion
          (IntermediateField.lift_le
            KummerTheory.rationalCyclotomicTorsionFixedField)) x) := by
  let T := KummerTheory.rationalCyclotomicTorsionFixedField
  let hTZ : IntermediateField.lift T ≤
      KummerTheory.rationalCyclotomicField :=
    IntermediateField.lift_le T
  let φ := IntermediateField.liftAlgEquiv T
  let _ : Normal ℚ T := by
    dsimp only [T]
    exact KummerTheory.rationalCyclotomicTorsionFixedField_normal
  let rσ : T ≃ₐ[ℚ] T :=
    AlgEquiv.restrictNormalHom T σ
  change
    (IntermediateField.inclusion hTZ) (φ.autCongr rσ x) =
      σ ((IntermediateField.inclusion hTZ) x)
  have hlift (y : T) :
      (IntermediateField.inclusion hTZ) (φ y) = y.1 := by
    apply Subtype.ext
    rfl
  have hinv :
      ((φ.symm x : T) : KummerTheory.rationalCyclotomicField) =
        (IntermediateField.inclusion hTZ) x := by
    apply Subtype.ext
    rfl
  calc
    (IntermediateField.inclusion hTZ) (φ.autCongr rσ x) =
        (IntermediateField.inclusion hTZ) (φ (rσ (φ.symm x))) := by
      rfl
    _ = (rσ (φ.symm x) : T) := hlift _
    _ = σ ((φ.symm x : T) :
          KummerTheory.rationalCyclotomicField) := by
      exact AlgEquiv.restrictNormalHom_apply T σ (φ.symm x)
    _ = σ ((IntermediateField.inclusion hTZ) x) :=
      congrArg σ hinv

private theorem restrictNormalHom_eq_of_commuting_square
    (K E Z Ω : Type*)
    [Field K] [Field E] [Field Z] [Field Ω]
    [Algebra K E] [Algebra K Z] [Algebra K Ω]
    [Algebra E Z] [Algebra E Ω] [Algebra Z Ω]
    [IsScalarTower K E Z] [IsScalarTower K E Ω]
    [IsScalarTower K Z Ω] [IsScalarTower E Z Ω]
    [Normal K E]
    (τ : Z ≃ₐ[K] Z) (σ : Ω ≃ₐ[K] Ω)
    (hcommutes : ∀ z : Z,
      algebraMap Z Ω (τ z) = σ (algebraMap Z Ω z)) :
    AlgEquiv.restrictNormalHom E τ =
      AlgEquiv.restrictNormalHom E σ := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E Ω).injective
  calc
    algebraMap E Ω ((AlgEquiv.restrictNormalHom E τ) x) =
        algebraMap Z Ω
          (algebraMap E Z ((AlgEquiv.restrictNormalHom E τ) x)) :=
      IsScalarTower.algebraMap_apply E Z Ω _
    _ = algebraMap Z Ω (τ (algebraMap E Z x)) :=
      congrArg (algebraMap Z Ω)
        (AlgEquiv.restrictNormal_commutes τ E x)
    _ = σ (algebraMap Z Ω (algebraMap E Z x)) :=
      hcommutes _
    _ = σ (algebraMap E Ω x) :=
      congrArg σ (IsScalarTower.algebraMap_apply E Z Ω x).symm
    _ = algebraMap E Ω ((AlgEquiv.restrictNormalHom E σ) x) :=
      (AlgEquiv.restrictNormal_commutes σ E x).symm

theorem rationalCyclotomicZHatGlobalArtin_eq_fullRestriction
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatGlobalArtin a =
      rationalCyclotomicFullRestrictionToZHat
        (infiniteGlobalArtinMonoidHom
          ℚ KummerTheory.rationalCyclotomicField a) := by
  let hfull :
      rationalCyclotomicZHatField ≤
        KummerTheory.rationalCyclotomicField :=
    IntermediateField.lift_le
      KummerTheory.rationalCyclotomicTorsionFixedField
  let i :
      rationalCyclotomicZHatField →ₐ[ℚ]
        KummerTheory.rationalCyclotomicField :=
    IntermediateField.inclusion hfull
  apply
    (InfiniteGalois.continuousMulEquivToLimit
      ℚ rationalCyclotomicZHatField).injective
  apply Subtype.ext
  funext Eop
  let E := Eop.unop
  let hENumberField : NumberField E :=
    NumberField.of_module_finite ℚ E
  let hEAbelian : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom
      (E : IntermediateField ℚ
        rationalCyclotomicZHatField).val
  let : NumberField E := hENumberField
  let : IsAbelianGalois ℚ E := hEAbelian
  let σ : KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
      KummerTheory.rationalCyclotomicField :=
    infiniteGlobalArtinMonoidHom
      ℚ KummerTheory.rationalCyclotomicField a
  let j : E →ₐ[ℚ] KummerTheory.rationalCyclotomicField :=
    i.comp
      (E : IntermediateField ℚ
        rationalCyclotomicZHatField).val
  let algZHatFull : Algebra rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    i.toRingHom.toAlgebra
  let _ : SMul rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    @Algebra.toSMul rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField _ _ algZHatFull
  let _ : Algebra rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    algZHatFull
  let _ : IsScalarTower ℚ rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    IsScalarTower.of_algHom i
  let algEFull : Algebra E
      KummerTheory.rationalCyclotomicField :=
    j.toRingHom.toAlgebra
  let _ : SMul E KummerTheory.rationalCyclotomicField :=
    @Algebra.toSMul E
      KummerTheory.rationalCyclotomicField _ _ algEFull
  let _ : Algebra E KummerTheory.rationalCyclotomicField :=
    algEFull
  let _ : IsScalarTower ℚ E
      KummerTheory.rationalCyclotomicField :=
    IsScalarTower.of_algHom j
  let _ : IsScalarTower E rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htransport :
      AlgEquiv.restrictNormalHom E
          (rationalCyclotomicFullRestrictionToZHat σ) =
        AlgEquiv.restrictNormalHom E σ := by
    apply restrictNormalHom_eq_of_commuting_square
      ℚ E rationalCyclotomicZHatField
        KummerTheory.rationalCyclotomicField
    intro x
    exact rationalCyclotomicFullRestrictionToZHat_commutes σ x
  have hfullArtin :
      AlgEquiv.restrictNormalHom E σ =
        globalArtinMonoidHom (K := ℚ) (L := E) a :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower
      ℚ E KummerTheory.rationalCyclotomicField a
  change
    AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin a) =
      AlgEquiv.restrictNormalHom E
        (rationalCyclotomicFullRestrictionToZHat
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField a))
  calc
    AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin a) =
        globalArtinMonoidHom (K := ℚ) (L := E) a :=
      restrictNormalHom_rationalCyclotomicZHatGlobalArtin a E
    _ = AlgEquiv.restrictNormalHom E σ :=
      hfullArtin.symm
    _ = AlgEquiv.restrictNormalHom E
          (rationalCyclotomicFullRestrictionToZHat σ) :=
      htransport.symm

theorem rationalCyclotomicZHatIdeleValue_eq_fullCharacterFreePart
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValue a =
      (KummerTheory.zHatUnitsDecomposition
        (KummerTheory.rationalCyclotomicCharacterContinuousMulEquiv
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField a))).1 := by
  rw [rationalCyclotomicZHatIdeleValue_apply,
    rationalCyclotomicZHatGlobalArtin_eq_fullRestriction,
    rationalCyclotomicZHatFieldGalEquivZHat_fullRestriction]

def rationalIdeleArchimedeanPart
    (a : IdeleGroup ℚ) :
    IdeleGroup ℚ :=
  (a.1, 1)

def rationalIdeleFinitePart
    (a : IdeleGroup ℚ) :
    IdeleGroup ℚ :=
  (1, a.2)

@[simp]
theorem rationalIdeleArchimedeanPart_infiniteComponent
    (a : IdeleGroup ℚ)
    (v : InfinitePlace ℚ) :
    IdeleGroup.infiniteComponent v
        (rationalIdeleArchimedeanPart a) =
      IdeleGroup.infiniteComponent v a :=
  rfl

@[simp]
theorem rationalIdeleArchimedeanPart_finiteComponent
    (a : IdeleGroup ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    IdeleGroup.finiteComponent v
        (rationalIdeleArchimedeanPart a) =
      1 :=
  rfl

@[simp]
theorem rationalIdeleFinitePart_infiniteComponent
    (a : IdeleGroup ℚ)
    (v : InfinitePlace ℚ) :
    IdeleGroup.infiniteComponent v
        (rationalIdeleFinitePart a) =
      1 :=
  rfl

@[simp]
theorem rationalIdeleFinitePart_finiteComponent
    (a : IdeleGroup ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    IdeleGroup.finiteComponent v
        (rationalIdeleFinitePart a) =
      IdeleGroup.finiteComponent v a :=
  rfl

private theorem globalArtinMonoidHom_rationalIdeleFinitePart
    {L : Type}
    [Field L] [NumberField L] [Algebra ℚ L]
    [IsAbelianGalois ℚ L]
    (a : IdeleGroup ℚ) :
    globalArtinMonoidHom (K := ℚ) (L := L)
        (rationalIdeleFinitePart a) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.finiteComponent v a) := by
  rw [globalArtinMonoidHom_apply, Fintype.prod_unique]
  have harch (v : InfinitePlace ℚ) :
      chosenInfinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.infiniteComponent v
            (rationalIdeleFinitePart a)) =
        1 := by
    rw [rationalIdeleFinitePart_infiniteComponent, map_one]
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.finiteComponent v
            (rationalIdeleFinitePart a))) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          chosenFinitePlaceArtinMonoidHom
            (K := ℚ) (L := L) v
            (IdeleGroup.finiteComponent v a) := by
    apply finprod_congr
    intro v
    rw [rationalIdeleFinitePart_finiteComponent]
  rw [harch, one_mul, hfinite]

theorem rationalIdeleArchimedeanPart_mul_finitePart
    (a : IdeleGroup ℚ) :
    rationalIdeleArchimedeanPart a *
        rationalIdeleFinitePart a =
      a := by
  ext <;> simp [rationalIdeleArchimedeanPart,
    rationalIdeleFinitePart]

theorem globalArtinMonoidHom_rationalIdeleArchimedeanPart_sq
    {L : Type}
    [Field L] [NumberField L] [Algebra ℚ L]
    [IsAbelianGalois ℚ L]
    (a : IdeleGroup ℚ) :
    globalArtinMonoidHom
          (K := ℚ) (L := L)
          (rationalIdeleArchimedeanPart a) ^ 2 =
      1 := by
  rw [globalArtinMonoidHom_apply, Fintype.prod_unique]
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.finiteComponent v
            (rationalIdeleArchimedeanPart a))) =
        1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [rationalIdeleArchimedeanPart_finiteComponent,
      map_one]
  rw [hfinite, mul_one]
  rw [show (default : InfinitePlace ℚ) = Rat.infinitePlace by
    exact Subsingleton.elim _ _]
  rw [← map_pow]
  apply
    chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
      (K := ℚ) (L := L)
      Rat.infinitePlace Rat.isReal_infinitePlace
  have hne :
      InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace
          ((IdeleGroup.infiniteComponent
            Rat.infinitePlace
            (rationalIdeleArchimedeanPart a) :
              Rat.infinitePlace.Completionˣ) :
            Rat.infinitePlace.Completion) ≠
        0 := by
    exact
      (map_ne_zero
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace)).2
        (Units.ne_zero
          (IdeleGroup.infiniteComponent
            Rat.infinitePlace
            (rationalIdeleArchimedeanPart a)))
  simpa only [Units.val_pow_eq_pow_val, map_pow] using
    sq_pos_of_ne_zero hne

set_option maxRecDepth 4096 in
@[simp]
theorem
    rationalCyclotomicZHatGlobalArtin_rationalIdeleArchimedeanPart
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatGlobalArtin
        (rationalIdeleArchimedeanPart a) =
      1 := by
  let _
      (E :
        FiniteGaloisIntermediateField
          ℚ rationalCyclotomicZHatField) :
      NumberField E :=
    NumberField.of_module_finite ℚ E
  let _
      (E :
        FiniteGaloisIntermediateField
          ℚ rationalCyclotomicZHatField) :
      IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  have hsq :
      rationalCyclotomicZHatGlobalArtin
          (rationalIdeleArchimedeanPart a) ^ 2 =
        1 := by
    have happly :
        InfiniteGalois.continuousMulEquivToLimit
            ℚ rationalCyclotomicZHatField
            (rationalCyclotomicZHatGlobalArtin
              (rationalIdeleArchimedeanPart a)) =
          infiniteGlobalArtinToLimit
            ℚ rationalCyclotomicZHatField
            (rationalIdeleArchimedeanPart a) := by
      exact
        (InfiniteGalois.continuousMulEquivToLimit
          ℚ rationalCyclotomicZHatField).apply_symm_apply _
    apply
      (InfiniteGalois.continuousMulEquivToLimit
        ℚ rationalCyclotomicZHatField).injective
    rw [map_pow, happly, map_one]
    apply Subtype.ext
    funext E
    dsimp only [infiniteGlobalArtinToLimit, infiniteGlobalArtinLimitPoint, DFunLike.coe]
    have hfinite :=
      @globalArtinMonoidHom_rationalIdeleArchimedeanPart_sq
        E.unop _ (NumberField.of_module_finite ℚ E.unop)
        E.unop.algebra' (IsAbelianGalois.of_algHom E.unop.toIntermediateField.val) a
    convert! hfinite using 1
  exact sq_eq_one.mp hsq

@[simp]
theorem
    rationalCyclotomicZHatIdeleValue_rationalIdeleArchimedeanPart
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValue
        (rationalIdeleArchimedeanPart a) =
      1 := by
  rw [rationalCyclotomicZHatIdeleValue_apply,
    rationalCyclotomicZHatGlobalArtin_rationalIdeleArchimedeanPart,
    map_one]

theorem rationalCyclotomicZHatIdeleValue_eq_finitePart
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValue a =
      rationalCyclotomicZHatIdeleValue
        (rationalIdeleFinitePart a) := by
  calc
    rationalCyclotomicZHatIdeleValue a =
        rationalCyclotomicZHatIdeleValue
          (rationalIdeleArchimedeanPart a *
            rationalIdeleFinitePart a) :=
      congrArg rationalCyclotomicZHatIdeleValue
        (rationalIdeleArchimedeanPart_mul_finitePart a).symm
    _ = rationalCyclotomicZHatIdeleValue
          (rationalIdeleArchimedeanPart a) *
        rationalCyclotomicZHatIdeleValue
          (rationalIdeleFinitePart a) :=
      (rationalCyclotomicZHatIdeleValue).map_mul _ _
    _ = rationalCyclotomicZHatIdeleValue
          (rationalIdeleFinitePart a) := by
      rw [
        rationalCyclotomicZHatIdeleValue_rationalIdeleArchimedeanPart,
        one_mul]

set_option maxRecDepth 4096 in
private theorem rationalCyclotomicGlobalArtin_restrict_primePowerLevel
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    AlgEquiv.restrictNormalHom
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (infiniteGlobalArtinMonoidHom
          ℚ KummerTheory.rationalCyclotomicField a) =
      globalArtinMonoidHom
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        a := by
  let m : ℕ+ := ⟨p.1 ^ k, pow_pos p.2.pos k⟩
  have hrestriction := restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
    ℚ KummerTheory.rationalCyclotomicField a (KummerTheory.rationalCyclotomicLevel m)
    (rationalCyclotomicPrimePowerNumberField p k)
    (rationalCyclotomicPrimePowerIsAbelianGalois p k)
  convert! hrestriction using 1

private theorem rationalCyclotomicGlobalArtin_projection_toZModPow
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        ((infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField a).restrictNormal
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)) =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (globalArtinMonoidHom
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          a) := by
  exact
    congrArg
      (IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩))
      (rationalCyclotomicGlobalArtin_restrict_primePowerLevel a p k)

theorem rationalCyclotomicGlobalArtin_character_toZModPow
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField a) p) =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (globalArtinMonoidHom
          (K := ℚ)
          (L :=
            KummerTheory.rationalCyclotomicLevel
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          a) := by
  exact
    (KummerTheory.rationalCyclotomicCharacterPrimeProduct_toZModPow
      (infiniteGlobalArtinMonoidHom
        ℚ KummerTheory.rationalCyclotomicField a) p k).trans
      (rationalCyclotomicGlobalArtin_projection_toZModPow a p k)

theorem rationalCyclotomicGlobalArtin_character_toZModPow_finitePart
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField
            (rationalIdeleFinitePart a)) p) =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v a)) := by
  rw [
    rationalCyclotomicGlobalArtin_character_toZModPow,
    globalArtinMonoidHom_rationalIdeleFinitePart]

theorem
    rationalCyclotomicGlobalArtin_character_toZModPow_finitePart_eq_finprod
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField
            (rationalIdeleFinitePart a)) p) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v a)) := by
  rw [rationalCyclotomicGlobalArtin_character_toZModPow_finitePart]
  exact
    MonoidHom.map_finprod
      (IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)).toMonoidHom
      (finitePlaceArtinFactors_hasFiniteMulSupport
        (K := ℚ)
        (L :=
          KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        a)

theorem
    rationalCyclotomicZHatIdeleValue_principalIdele_eq_finitePart
    (x : ℚˣ) :
    rationalCyclotomicZHatIdeleValue
        (IdeleGroup.principalIdele ℚ x) =
      rationalCyclotomicZHatIdeleValue
        (rationalIdeleFinitePart
          (IdeleGroup.principalIdele ℚ x)) :=
  rationalCyclotomicZHatIdeleValue_eq_finitePart
    (IdeleGroup.principalIdele ℚ x)

theorem
    restrictNormalHom_rationalCyclotomicZHatGlobalArtin_finitePart
    (a : IdeleGroup ℚ)
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    letI : IsAbelianGalois ℚ E :=
      IsAbelianGalois.of_algHom E.toIntermediateField.val
    AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin
          (rationalIdeleFinitePart a)) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := E) v
          (IdeleGroup.finiteComponent v a) := by
  let hE : NumberField E :=
    NumberField.of_module_finite ℚ E
  let hAbelian : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  let _ : NumberField E := hE
  let _ : IsAbelianGalois ℚ E := hAbelian
  exact
    (restrictNormalHom_rationalCyclotomicZHatGlobalArtin_of_structures
      (rationalIdeleFinitePart a) E hE hAbelian).trans
      (globalArtinMonoidHom_rationalIdeleFinitePart
        (L := E) a)

theorem cyclotomicZHatNormComposite_principalIdele_eq_finitePart
    (K : Type) [Field K] [NumberField K]
    (x : Kˣ) :
    cyclotomicZHatNormComposite K
        (Additive.ofMul
          (IdeleGroup.principalIdele K x)) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue
          (rationalIdeleFinitePart
            (IdeleGroup.principalIdele ℚ
              (Units.map (Algebra.norm ℚ) x)))) := by
  rw [cyclotomicZHatNormComposite_apply,
    IdeleGroup.norm_principalIdele,
    rationalCyclotomicZHatIdeleValue_principalIdele_eq_finitePart]

theorem
    normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero_iff_finitePart
    (K : Type) [Field K] [NumberField K]
    (x : Kˣ) :
    normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul
            (IdeleGroup.principalIdele K x)) =
        0 ↔
      rationalCyclotomicZHatIdeleValue
          (rationalIdeleFinitePart
            (IdeleGroup.principalIdele ℚ
              (Units.map (Algebra.norm ℚ) x))) =
        1 := by
  constructor
  · intro hzero
    have hnormalize :=
      cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
        K
        (Additive.ofMul
          (IdeleGroup.principalIdele K x))
    rw [hzero, smul_zero,
      cyclotomicZHatNormComposite_principalIdele_eq_finitePart]
        at hnormalize
    simpa using hnormalize.symm
  · intro hfinite
    apply
      zHatMulNat_injective
        (cyclotomicZHatIntersectionDegree_pos K)
    rw [zHatMulNat_apply, zHatMulNat_apply,
      cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue,
      cyclotomicZHatNormComposite_principalIdele_eq_finitePart,
      hfinite, smul_zero]
    rfl

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicNormOneCorrection
section
open scoped NNReal NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable (K : Type) [Field K] [NumberField K]

theorem
    exists_normOneIdele_same_normalizedCyclotomicZHatIdeleValue
    (a : IdeleGroup K) :
    ∃ b : IdeleGroup.normOneSubgroup (K := K),
      normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul (b : IdeleGroup K)) =
        normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a) := by
  let d := Module.finrank ℚ K
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  let r : ℝ≥0ˣ := IdeleGroup.absoluteNorm a
  have hrpos : 0 < (r : ℝ≥0) :=
    pos_iff_ne_zero.mpr r.ne_zero
  let s0 : ℝ≥0 := (r : ℝ≥0) ^ ((d : ℝ)⁻¹)
  have hs0pos : 0 < s0 := by
    exact NNReal.rpow_pos hrpos
  let s : ℝ≥0ˣ := Units.mk0 s0 hs0pos.ne'
  have hs_pow : s ^ d = r := by
    apply Units.ext
    change s0 ^ d = (r : ℝ≥0)
    exact NNReal.rpow_inv_natCast_pow (r : ℝ≥0) hd
  let c : IdeleGroup K :=
    relativeIdeleBaseChangeMulEquiv
      (K := ℚ) (L := K)
      (RelativeIdeleGroup.inclusion ℚ K
        (rationalPositiveArchimedeanIdele s))
  have hc_absoluteNorm :
      IdeleGroup.absoluteNorm c = r⁻¹ := by
    change
      IdeleGroup.absoluteNorm
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K)
            (RelativeIdeleGroup.inclusion ℚ K
              (rationalPositiveArchimedeanIdele s))) =
        r⁻¹
    rw [
      IdeleGroup.absoluteNorm_relativeIdeleBaseChange_inclusion_of_finite_eq_one
        (L := K) (rationalPositiveArchimedeanIdele s) rfl,
      rationalPositiveArchimedeanIdele_absoluteNorm,
      inv_pow, hs_pow]
  have hs_value :
      rationalCyclotomicZHatIdeleValue
          (rationalPositiveArchimedeanIdele s) =
        1 := by
    rw [rationalCyclotomicZHatIdeleValue_apply,
      rationalCyclotomicZHatGlobalArtin_rationalPositiveArchimedeanIdele,
      map_one]
  have hc_value :
      normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul c) =
        0 := by
    change
      normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul
            (relativeIdeleBaseChangeMulEquiv
              (K := ℚ) (L := K)
              (RelativeIdeleGroup.inclusion ℚ K
                (rationalPositiveArchimedeanIdele s)))) =
        0
    rw [normalizedCyclotomicZHatIdeleValue_baseIdeleInclusion,
      hs_value]
    simp
  refine ⟨⟨a * c, ?_⟩, ?_⟩
  · change IdeleGroup.absoluteNorm (a * c) = 1
    rw [map_mul, hc_absoluteNorm]
    simp [r]
  · change
      normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a + Additive.ofMul c) =
        normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a)
    rw [map_add, hc_value, add_zero]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicZHatRigidity
section
open scoped Classical NumberField IsMulCommutative
open NumberField ClassFormation

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

theorem
    rationalCyclotomicZHatGlobalArtin_sq_eq_one_of_character_reductions
    (a : IdeleGroup ℚ)
    (h :
      ∀ (p : Nat.Primes) (k : ℕ),
        Units.map (PadicInt.toZModPow k).toMonoidHom
              (KummerTheory.rationalCyclotomicCharacterPrimeProduct
                (infiniteGlobalArtinMonoidHom
                  ℚ KummerTheory.rationalCyclotomicField a) p) ^ 2 =
          1) :
    rationalCyclotomicZHatGlobalArtin a ^ 2 = 1 := by
  let σ :
      KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
        KummerTheory.rationalCyclotomicField :=
    infiniteGlobalArtinMonoidHom
      ℚ KummerTheory.rationalCyclotomicField a
  have hσ : σ ^ 2 = 1 :=
    rationalCyclotomicAutomorphism_sq_eq_one_of_character_reductions
      σ h
  rw [rationalCyclotomicZHatGlobalArtin_eq_fullRestriction]
  change (rationalCyclotomicFullRestrictionToZHat σ) ^ 2 = 1
  rw [← map_pow, hσ, map_one]

theorem
    rationalCyclotomicZHatIdeleValue_eq_one_of_character_reductions
    (a : IdeleGroup ℚ)
    (h :
      ∀ (p : Nat.Primes) (k : ℕ),
        Units.map (PadicInt.toZModPow k).toMonoidHom
              (KummerTheory.rationalCyclotomicCharacterPrimeProduct
                (infiniteGlobalArtinMonoidHom
                  ℚ KummerTheory.rationalCyclotomicField a) p) ^ 2 =
          1) :
    rationalCyclotomicZHatIdeleValue a = 1 := by
  have hArtin :
      rationalCyclotomicZHatGlobalArtin a ^ 2 = 1 :=
    rationalCyclotomicZHatGlobalArtin_sq_eq_one_of_character_reductions
      a h
  have hValue :
      rationalCyclotomicZHatIdeleValue a ^ 2 = 1 := by
    rw [rationalCyclotomicZHatIdeleValue_apply,
      ← map_pow, hArtin, map_one]
  exact
    sq_eq_one.mp hValue

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicIdeleValueTopology
section
noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation

noncomputable def rationalCyclotomicZHatIdeleValueContinuousAdd :
    Additive (IdeleGroup ℚ) →ₜ+ ZHat where
  __ :=
    rationalCyclotomicZHatIdeleValue.toMonoidHom.toAdditiveLeft
  continuous_toFun :=
    continuous_toAdd.comp
      (rationalCyclotomicZHatIdeleValue.continuous_toFun.comp
        continuous_toMul)

@[simp]
theorem rationalCyclotomicZHatIdeleValueContinuousAdd_apply
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValueContinuousAdd
        (Additive.ofMul a) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue a) :=
  rfl

theorem rationalCyclotomicZHatIdeleValueContinuousAdd_denseRange :
    DenseRange rationalCyclotomicZHatIdeleValueContinuousAdd := by
  have hToAdd :
      Function.Surjective
        (Multiplicative.toAdd :
          Multiplicative ZHat → ZHat) :=
    fun z => ⟨Multiplicative.ofAdd z, rfl⟩
  have hToMul :
      Function.Surjective
        (Additive.toMul :
          Additive (IdeleGroup ℚ) → IdeleGroup ℚ) :=
    fun a => ⟨Additive.ofMul a, rfl⟩
  have hAfterToAdd :
      DenseRange
        (fun a : IdeleGroup ℚ =>
          Multiplicative.toAdd
            (rationalCyclotomicZHatIdeleValue a)) :=
    hToAdd.denseRange.comp
      rationalCyclotomicZHatIdeleValue_denseRange
      continuous_toAdd
  change
    DenseRange
      (fun a : Additive (IdeleGroup ℚ) =>
        Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue
            (Additive.toMul a)))
  exact
    hAfterToAdd.comp hToMul.denseRange
      (continuous_toAdd.comp
        rationalCyclotomicZHatIdeleValue.continuous_toFun)

theorem rationalCyclotomicZHatIdeleValueContinuousAdd_isClosed_ker :
    IsClosed
      (((ContinuousAddMonoidHom.toAddMonoidHom
          rationalCyclotomicZHatIdeleValueContinuousAdd).ker :
        AddSubgroup (Additive (IdeleGroup ℚ))) :
        Set (Additive (IdeleGroup ℚ))) := by
  rw [show
    (((ContinuousAddMonoidHom.toAddMonoidHom
        rationalCyclotomicZHatIdeleValueContinuousAdd).ker :
      AddSubgroup (Additive (IdeleGroup ℚ))) :
      Set (Additive (IdeleGroup ℚ))) =
        rationalCyclotomicZHatIdeleValueContinuousAdd ⁻¹'
          ({0} : Set ZHat) by
    ext a
    simp]
  exact
    isClosed_singleton.preimage
      rationalCyclotomicZHatIdeleValueContinuousAdd.continuous_toFun

noncomputable def rationalCyclotomicZHatIdeleValueReduction
    (n : ℕ) (hn : 0 < n) :
    Additive (IdeleGroup ℚ) →ₜ+ ZMod n :=
  (zHatReduction n hn).comp
    rationalCyclotomicZHatIdeleValueContinuousAdd

@[simp]
theorem rationalCyclotomicZHatIdeleValueReduction_apply
    (n : ℕ) (hn : 0 < n) (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValueReduction n hn
        (Additive.ofMul a) =
      zHatReduction n hn
        (Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue a)) :=
  rfl

theorem rationalCyclotomicZHatIdeleValueReduction_surjective
    (n : ℕ) (hn : 0 < n) :
    Function.Surjective
      (rationalCyclotomicZHatIdeleValueReduction n hn) := by
  have hReductionSurjective :
      Function.Surjective (zHatReduction n hn) := by
    intro z
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(a : ZHat), zHatReduction_intCast n hn a⟩
  have hDense :
      DenseRange
        (rationalCyclotomicZHatIdeleValueReduction n hn) := by
    exact
      hReductionSurjective.denseRange.comp
        rationalCyclotomicZHatIdeleValueContinuousAdd_denseRange
        (zHatReduction n hn).continuous_toFun
  intro z
  have hz :
      z ∈ closure
        (Set.range
          (rationalCyclotomicZHatIdeleValueReduction n hn)) :=
    hDense z
  rw [closure_discrete] at hz
  exact hz

theorem rationalCyclotomicZHatIdeleValueReduction_isOpen_ker
    (n : ℕ) (hn : 0 < n) :
    IsOpen
      (((ContinuousAddMonoidHom.toAddMonoidHom
          (rationalCyclotomicZHatIdeleValueReduction n hn)).ker :
        AddSubgroup (Additive (IdeleGroup ℚ))) :
        Set (Additive (IdeleGroup ℚ))) := by
  rw [show
    (((ContinuousAddMonoidHom.toAddMonoidHom
        (rationalCyclotomicZHatIdeleValueReduction n hn)).ker :
      AddSubgroup (Additive (IdeleGroup ℚ))) :
      Set (Additive (IdeleGroup ℚ))) =
        rationalCyclotomicZHatIdeleValueReduction n hn ⁻¹'
          ({0} : Set (ZMod n)) by
    ext a
    simp]
  exact
    (isOpen_discrete ({0} : Set (ZMod n))).preimage
      (rationalCyclotomicZHatIdeleValueReduction n hn).continuous_toFun

variable (K : Type) [Field K] [NumberField K]

noncomputable def cyclotomicZHatNormCompositeContinuous :
    Additive (IdeleGroup K) →ₜ+ ZHat where
  __ := cyclotomicZHatNormComposite K
  continuous_toFun := by
    change
      Continuous
        (fun a : Additive (IdeleGroup K) =>
          Multiplicative.toAdd
            (rationalCyclotomicZHatIdeleValue
              (IdeleGroup.norm ℚ K (Additive.toMul a))))
    exact
      continuous_toAdd.comp
        (rationalCyclotomicZHatIdeleValue.continuous_toFun.comp
          ((IdeleGroup.norm_continuous ℚ K).comp
            continuous_toMul))

@[simp]
theorem cyclotomicZHatNormCompositeContinuous_apply
    (a : IdeleGroup K) :
    cyclotomicZHatNormCompositeContinuous K (Additive.ofMul a) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue
          (IdeleGroup.norm ℚ K a)) :=
  rfl

noncomputable def cyclotomicZHatNormCompositeInMulNatRangeContinuous :
    Additive (IdeleGroup K) →ₜ+
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range where
  __ := cyclotomicZHatNormCompositeInMulNatRange K
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (cyclotomicZHatNormCompositeContinuous K).continuous_toFun

@[simp]
theorem cyclotomicZHatNormCompositeInMulNatRangeContinuous_apply
    (a : Additive (IdeleGroup K)) :
    (cyclotomicZHatNormCompositeInMulNatRangeContinuous K a :
        ZHat) =
      cyclotomicZHatNormComposite K a :=
  rfl

noncomputable def normalizedCyclotomicZHatIdeleValueContinuous :
    Additive (IdeleGroup K) →ₜ+ ZHat :=
  (zHatDivide
      (cyclotomicZHatIntersectionDegree K)
      (cyclotomicZHatIntersectionDegree_pos K)).comp
    (cyclotomicZHatNormCompositeInMulNatRangeContinuous K)

@[simp]
theorem normalizedCyclotomicZHatIdeleValueContinuous_apply
    (a : Additive (IdeleGroup K)) :
    normalizedCyclotomicZHatIdeleValueContinuous K a =
      normalizedCyclotomicZHatIdeleValue K a :=
  rfl

noncomputable def normalizedCyclotomicZHatIdeleValueContinuousMul :
    IdeleGroup K →ₜ* Multiplicative ZHat where
  toMonoidHom :=
    AddMonoidHom.toMultiplicativeRight
      (normalizedCyclotomicZHatIdeleValueContinuous K).toAddMonoidHom
  continuous_toFun :=
    continuous_ofAdd.comp
      ((normalizedCyclotomicZHatIdeleValueContinuous K).continuous_toFun.comp
        continuous_toAdd)

@[simp]
theorem normalizedCyclotomicZHatIdeleValueContinuousMul_apply
    (a : IdeleGroup K) :
    normalizedCyclotomicZHatIdeleValueContinuousMul K a =
      Multiplicative.ofAdd
        (normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a)) :=
  rfl

theorem normalizedCyclotomicZHatIdeleValue_normOne_denseRange :
    DenseRange
      (fun b : IdeleGroup.normOneSubgroup (K := K) =>
        normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul (b : IdeleGroup K))) := by
  apply (normalizedCyclotomicZHatIdeleValue_denseRange K).mono
  rintro z ⟨a, rfl⟩
  obtain ⟨b, hb⟩ :=
    exists_normOneIdele_same_normalizedCyclotomicZHatIdeleValue
      K (Additive.toMul a)
  refine ⟨b, ?_⟩
  simpa using hb

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClassFieldRealization
section
noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology
open scoped IsMulCommutative

universe u v w

private theorem algEquiv_commutes_algebraMap_of_base_equiv
    {K : Type u} {K' : Type v} {L : Type w}
    [Field K] [Field K'] [Field L]
    [Algebra K L] [Algebra K' L]
    (e : K ≃+* K')
    (h : ∀ x : K,
      algebraMap K L x =
        algebraMap K' L (e x))
    (f : L ≃ₐ[K] L)
    (x : K') :
    f (algebraMap K' L x) =
      algebraMap K' L x := by
  have hbase :
      algebraMap K L (e.symm x) =
        algebraMap K' L x := by
    calc
      algebraMap K L (e.symm x) =
          algebraMap K' L (e (e.symm x)) :=
        h (e.symm x)
      _ = algebraMap K' L x :=
        congrArg (algebraMap K' L) (e.apply_symm_apply x)
  calc
    f (algebraMap K' L x) =
        f (algebraMap K L (e.symm x)) :=
      congrArg f hbase.symm
    _ = algebraMap K L (e.symm x) :=
      f.commutes (e.symm x)
    _ = algebraMap K' L x := hbase

theorem IsAbelianGalois.of_base_equiv
    {K : Type u} {K' : Type v} {L : Type w}
    [Field K] [Field K'] [Field L]
    [Algebra K L] [Algebra K' L]
    [IsGalois K L] [IsAbelianGalois K' L]
    (e : K ≃+* K')
    (h : ∀ x : K,
      algebraMap K L x =
        algebraMap K' L (e x)) :
    IsAbelianGalois K L := by
  refine
    { is_comm.comm := fun σ τ => ?_ }
  let σ' : L ≃ₐ[K'] L :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv)
      (algEquiv_commutes_algebraMap_of_base_equiv e h σ)
  let τ' : L ≃ₐ[K'] L :=
    AlgEquiv.ofRingEquiv (f := τ.toRingEquiv)
      (algEquiv_commutes_algebraMap_of_base_equiv e h τ)
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun (mul_comm σ' τ') x

variable
    {k Ω : Type}
    [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    {K : ClosedSubgroup (Gal(Ω / k))}

noncomputable instance
    finiteAbelianSubextensionAbstractRelativeFixedFieldFiniteDimensional
    [hKfinite : Finite
      ((baseField Gal(Ω / k)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(Ω / k)) K (le_baseField K))]
    (L : FiniteAbelianSubextension K) :
    FiniteDimensional
      (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω L.below) :=
  abstractRelativeFixedField_finiteDimensional
    k Ω K L.field L.below hKfinite L.finite

noncomputable instance
    finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois
    (L : FiniteAbelianSubextension K) :
    IsAbelianGalois
      (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω L.below) := by
  let F := abstractFixedField k Ω K
  let E := abstractRelativeFixedField k Ω L.below
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      k Ω K L.field L.below L.normal
  let e : L.extensionQuotient ≃* Gal(E / F) :=
    L.extensionQuotientMulEquiv.trans
      (abstractExtensionQuotientEquivGaloisGroup
        k Ω K L.field L.below L.normal)
  refine { is_comm.comm := fun σ τ ↦ ?_ }
  exact e.symm.injective (by
    simpa only [map_mul] using
      mul_comm (e.symm σ) (e.symm τ))

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.OnePlaceBaseNorm
section
open scoped BigOperators NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

noncomputable def finitePlaceBaseUnitExtension
    (v : HeightOneSpectrum (𝓞 L)) :
    ((finitePlaceBelow (K := K) v).adicCompletion K)ˣ →*
      (v.adicCompletion L)ˣ :=
  Units.map
    (finitePlaceAdicCompletionMap
      K L
      (finitePlaceBelow (K := K) v)
      ⟨v, rfl⟩).toMonoidHom

noncomputable def finitePlaceCompletionDegree
    (v : HeightOneSpectrum (𝓞 L)) : ℕ := by
  let q := finitePlaceBelow (K := K) v
  let W :
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = q} :=
    ⟨v, rfl⟩
  letI : Algebra (q.adicCompletion K) (v.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L q W).toAlgebra
  letI : Module.Finite (q.adicCompletion K) (v.adicCompletion L) :=
    finitePlaceAdicCompletionMap_moduleFinite K L q W
  exact Module.finrank (q.adicCompletion K) (v.adicCompletion L)

theorem finitePlaceCompletionDegree_pos
    (v : HeightOneSpectrum (𝓞 L)) :
    0 <
      finitePlaceCompletionDegree
        (K := K) (L := L) v := by
  let q := finitePlaceBelow (K := K) v
  let W :
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = q} :=
    ⟨v, rfl⟩
  let : Algebra (q.adicCompletion K) (v.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L q W).toAlgebra
  let : Module.Finite (q.adicCompletion K) (v.adicCompletion L) :=
    finitePlaceAdicCompletionMap_moduleFinite K L q W
  change
    0 <
      Module.finrank
        (q.adicCompletion K) (v.adicCompletion L)
  exact Module.finrank_pos

omit [FiniteDimensional K L] in

theorem norm_finitePlaceIdele_finitePlaceBaseUnitExtension
    (v : HeightOneSpectrum (𝓞 L))
    (x :
      ((finitePlaceBelow (K := K) v).adicCompletion K)ˣ) :
    norm K L
        (finitePlaceIdele v
          (finitePlaceBaseUnitExtension
            (K := K) (L := L) v x)) =
      finitePlaceIdele
        (finitePlaceBelow (K := K) v)
        (x ^ finitePlaceCompletionDegree
          (K := K) (L := L) v) := by
  classical
  let q := finitePlaceBelow (K := K) v
  let W₀ :
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = q} :=
    ⟨v, rfl⟩
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      infiniteComponent w
          (norm K L
            (finitePlaceIdele v
              (finitePlaceBaseUnitExtension
                (K := K) (L := L) v x))) =
        infiniteComponent w
          (finitePlaceIdele q
            (x ^ finitePlaceCompletionDegree
              (K := K) (L := L) v))
    rw [infiniteComponent_norm_eq_prod]
    rw [finitePlaceIdele_infiniteComponent]
    apply Finset.prod_eq_one
    intro W _
    rw [finitePlaceIdele_infiniteComponent]
    exact map_one _
  · apply Subtype.ext
    funext r
    change
      finiteComponent r
          (norm K L
            (finitePlaceIdele v
              (finitePlaceBaseUnitExtension
                (K := K) (L := L) v x))) =
        finiteComponent r
          (finitePlaceIdele q
            (x ^ finitePlaceCompletionDegree
              (K := K) (L := L) v))
    by_cases hr : r = q
    · subst r
      rw [finiteComponent_norm_eq_prod,
        finitePlaceIdele_finiteComponent_same]
      rw [Finset.prod_eq_single W₀]
      · rw [finitePlaceIdele_finiteComponent_same]
        let :
            Algebra (q.adicCompletion K) (v.adicCompletion L) :=
          (finitePlaceAdicCompletionMap K L q W₀).toAlgebra
        let : Module.Finite (q.adicCompletion K) (v.adicCompletion L) :=
          finitePlaceAdicCompletionMap_moduleFinite K L q W₀
        have hmap :
            algebraMap (q.adicCompletion K) (v.adicCompletion L) =
              finitePlaceAdicCompletionMap K L q W₀ :=
          RingHom.algebraMap_toAlgebra _
        change
          LocalFieldTheory.normUnits
              (q.adicCompletion K) (v.adicCompletion L)
              (Units.map
                (finitePlaceAdicCompletionMap K L q W₀).toMonoidHom x) =
            x ^ Module.finrank (q.adicCompletion K) (v.adicCompletion L)
        rw [← hmap]
        simpa [
          LocalFieldTheory.IsNonarchimedeanLocalField.mapBaseUnitsToExtensionUnits,
          MonoidHom.id_apply] using
          (LocalFieldTheory.IsNonarchimedeanLocalField.normUnits_algebraMap_base
            (K := q.adicCompletion K) (L := v.adicCompletion L) x)
      · intro W _ hW
        have hWv : W.1 ≠ v := by
          intro h
          apply hW
          exact Subtype.ext h
        rw [
          finitePlaceIdele_finiteComponent_of_ne
            v W.1
            (finitePlaceBaseUnitExtension
              (K := K) (L := L) v x)
            hWv,
          map_one]
      · simp
    · rw [
        finiteComponent_norm_eq_prod,
        finitePlaceIdele_finiteComponent_of_ne
          q r
          (x ^ finitePlaceCompletionDegree
            (K := K) (L := L) v)
          hr]
      apply Finset.prod_eq_one
      intro W _
      have hWv : W.1 ≠ v := by
        intro h
        apply hr
        calc
          r = finitePlaceBelow (K := K) W.1 :=
            W.2.symm
          _ = q := by rw [h]
      rw [
        finitePlaceIdele_finiteComponent_of_ne
          v W.1
          (finitePlaceBaseUnitExtension
            (K := K) (L := L) v x)
          hWv,
        map_one]

omit [FiniteDimensional K L] in

theorem norm_finitePlaceIdele_eq_finitePlaceIdele_normUnits
    (v : HeightOneSpectrum (𝓞 K))
    (W :
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v})
    (y : (W.1.adicCompletion L)ˣ) :
    letI :
        Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v W).toAlgebra
    norm K L (finitePlaceIdele W.1 y) =
      finitePlaceIdele v
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L) y) := by
  classical
  let :
      Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L v W).toAlgebra
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      infiniteComponent w
          (norm K L (finitePlaceIdele W.1 y)) =
        infiniteComponent w
          (finitePlaceIdele v
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.1.adicCompletion L) y))
    rw [infiniteComponent_norm_eq_prod]
    rw [finitePlaceIdele_infiniteComponent]
    apply Finset.prod_eq_one
    intro W' _
    rw [finitePlaceIdele_infiniteComponent]
    exact map_one _
  · apply Subtype.ext
    funext r
    change
      finiteComponent r
          (norm K L (finitePlaceIdele W.1 y)) =
        finiteComponent r
          (finitePlaceIdele v
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.1.adicCompletion L) y))
    by_cases hr : r = v
    · subst r
      rw [finiteComponent_norm_eq_prod,
        finitePlaceIdele_finiteComponent_same]
      rw [Finset.prod_eq_single W]
      · rw [finitePlaceIdele_finiteComponent_same]
      · intro W' _ hW'
        have hne : W'.1 ≠ W.1 := by
          intro h
          apply hW'
          exact Subtype.ext h
        rw [
          finitePlaceIdele_finiteComponent_of_ne W.1 W'.1 y hne,
          map_one]
      · simp
    · rw [
        finiteComponent_norm_eq_prod,
        finitePlaceIdele_finiteComponent_of_ne
          v r
          (LocalFieldTheory.normUnits
            (v.adicCompletion K) (W.1.adicCompletion L) y)
          hr]
      apply Finset.prod_eq_one
      intro W' _
      have hne : W'.1 ≠ W.1 := by
        intro h
        apply hr
        calc
          r = finitePlaceBelow (K := K) W'.1 :=
            W'.2.symm
          _ = v := by rw [h, W.2]
      rw [
        finitePlaceIdele_finiteComponent_of_ne W.1 W'.1 y hne,
        map_one]

omit [FiniteDimensional K L] in

theorem ideleClassNorm_finitePlaceIdeleClass_eq_normUnits
    (v : HeightOneSpectrum (𝓞 K))
    (W :
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v})
    (y : (W.1.adicCompletion L)ˣ) :
    letI :
        Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v W).toAlgebra
    OrdinaryIdeleClass.normToBase K L
        (finitePlaceIdeleClass W.1 y) =
      finitePlaceIdeleClass v
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L) y) := by
  classical
  let :
      Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L v W).toAlgebra
  rw [
    finitePlaceIdeleClass,
    MonoidHom.coe_comp,
    Function.comp_apply,
    ideleClassNorm_mk,
    norm_finitePlaceIdele_eq_finitePlaceIdele_normUnits]
  rfl

end IdeleGroup
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.Conductor
section
noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory

theorem fieldPrincipalUnits_antitone
    (K : Type) [Field K] [ValuativeRel K]
    {m n : ℕ} (hmn : m ≤ n) :
    LocalFieldTheory.fieldPrincipalUnits K n ≤ LocalFieldTheory.fieldPrincipalUnits K m :=
  Subgroup.map_mono (principalUnits_antitone K hmn)

theorem exists_fieldPrincipalUnits_le_normSubgroup
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ n : ℕ, LocalFieldTheory.fieldPrincipalUnits K n ≤ localNormSubgroup K L := by
  obtain ⟨n, _hn, hle⟩ :=
    LocalFieldTheory.exists_fieldPrincipalUnits_le_of_isOpen K (localNormSubgroup K L)
      (LocalClassFieldTheory.localNormSubgroup_isOpen K L)
  exact ⟨n, hle⟩

def localConductorExponent
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ℕ := by
  classical
  exact Nat.find (exists_fieldPrincipalUnits_le_normSubgroup K L)

theorem localConductorExponent_spec
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    LocalFieldTheory.fieldPrincipalUnits K (localConductorExponent K L) ≤
      localNormSubgroup K L := by
  classical
  exact Nat.find_spec (exists_fieldPrincipalUnits_le_normSubgroup K L)

theorem localConductorExponent_min
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {n : ℕ} (hn : LocalFieldTheory.fieldPrincipalUnits K n ≤ localNormSubgroup K L) :
    localConductorExponent K L ≤ n := by
  classical
  exact Nat.find_min' (exists_fieldPrincipalUnits_le_normSubgroup K L) hn

theorem localConductorExponent_le_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ) :
    localConductorExponent K L ≤ n ↔
      LocalFieldTheory.fieldPrincipalUnits K n ≤ localNormSubgroup K L := by
  constructor
  · intro hn
    exact (fieldPrincipalUnits_antitone K hn).trans
      (localConductorExponent_spec K L)
  · exact localConductorExponent_min K L

def localConductorIdeal
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Ideal 𝒪[K] :=
  𝓂[K] ^ localConductorExponent K L

theorem localConductorExponent_eq_zero_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localConductorExponent K L = 0 ↔
      LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L := by
  simpa using (localConductorExponent_le_iff K L 0)

theorem localConductorIdeal_eq_one_iff_exponent_eq_zero
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localConductorIdeal K L = 1 ↔ localConductorExponent K L = 0 := by
  simp [localConductorIdeal, Ideal.pow_eq_top_iff,
    (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top]

theorem localConductorIdeal_eq_one_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localConductorIdeal K L = 1 ↔
      LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L :=
  (localConductorIdeal_eq_one_iff_exponent_eq_zero K L).trans
    (localConductorExponent_eq_zero_iff K L)

end LocalClassFieldTheory
end
end


-- Catalan.Density.FrobeniusStabilizer
section
open NumberField
open scoped Pointwise
noncomputable section
namespace Catalan.A3

lemma preservesPrime_iff_mem_stabilizer
    (k L : Type*) [Field k] [Field L] [Algebra k L]
    (σ : L ≃ₐ[k] L) (P : Ideal (𝓞 L)) :
    PreservesPrime σ P ↔ σ ∈ MulAction.stabilizer (L ≃ₐ[k] L) P := by
  rw [MulAction.mem_stabilizer_iff]
  change (∀ x : 𝓞 L, σ • x ∈ P ↔ x ∈ P) ↔ σ • P = P
  constructor
  · intro h
    apply Ideal.ext
    intro x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    simpa only [smul_inv_smul] using (h (σ⁻¹ • x)).symm
  · intro h x
    have hx := Ideal.smul_mem_pointwise_smul_iff (a := σ) (S := P) (x := x)
    rwa [h] at hx

lemma preservesPrime_iff_mem_zpowers_of_arithmeticFrob
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ell : ℕ) (hell : ell.Prime) (P : Ideal (𝓞 L))
    (ρ : L ≃ₐ[ℚ] L) (hρ : IsArithmeticFrob ell P ρ)
    (τ : L ≃ₐ[ℚ] L) :
    PreservesPrime τ P ↔ τ ∈ Subgroup.zpowers ρ := by
  classical
  rcases hρ with ⟨hmax, hP0, hellP, hfinite, hinertia, hpresρ, hcong⟩
  have instPrimeEll : Fact ell.Prime := ⟨hell⟩
  have instMaxP : P.IsMaximal := hmax
  have hellInt : Prime (ell : ℤ) := Nat.prime_iff_prime_int.mp hell
  have instMaxEll : (Ideal.span {(ell : ℤ)}).IsMaximal := hellInt.isMaximal_span_singleton
  have instOver : P.LiesOver (Ideal.span {(ell : ℤ)}) :=
    (Ideal.liesOver_span_iff hmax.ne_top hellInt).mpr (by simpa using hellP)
  let instBaseField : Field (ℤ ⧸ Ideal.span {(ell : ℤ)}) := Ideal.Quotient.field _
  let instResidueField : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have instCharEll : CharP (ℤ ⧸ Ideal.span {(ell : ℤ)}) ell :=
    ringChar.of_eq (Int.ringChar_idealQuot ell)
  have instFiniteResidue : Finite (𝓞 L ⧸ P) := hfinite
  let D := MulAction.stabilizer (L ≃ₐ[ℚ] L) P
  let f : D →* ((𝓞 L ⧸ P) ≃ₐ[ℤ ⧸ Ideal.span {(ell : ℤ)}] (𝓞 L ⧸ P)) :=
    Ideal.Quotient.stabilizerHom P (Ideal.span {(ell : ℤ)}) (L ≃ₐ[ℚ] L)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro δ hδ
    apply Subtype.ext
    apply hinertia δ.val
    · exact (preservesPrime_iff_mem_stabilizer ℚ L δ.val P).mpr δ.property
    · intro x
      have hx := DFunLike.congr_fun hδ (Ideal.Quotient.mk P x)
      change Ideal.Quotient.mk P (integralAut δ.val x) = Ideal.Quotient.mk P x at hx
      exact Ideal.Quotient.eq.mp hx
  have hr : ρ ∈ D := (preservesPrime_iff_mem_stabilizer ℚ L ρ P).mp hpresρ
  let r : D := ⟨ρ, hr⟩
  have hfr (x : 𝓞 L ⧸ P) : f r x = x ^ ell := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P (integralAut ρ x) = (Ideal.Quotient.mk P x) ^ ell
    rw [← map_pow, Ideal.Quotient.eq]
    exact hcong x
  have hfrpow (i : ℕ) (x : 𝓞 L ⧸ P) : f (r ^ i) x = x ^ (ell ^ i) := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ', map_mul]
      change f r (f (r ^ i) x) = x ^ (ell ^ (i + 1))
      rw [hfr, hi, ← pow_mul, pow_succ]
  constructor
  · intro hτ
    let t : D := ⟨τ, (preservesPrime_iff_mem_stabilizer ℚ L τ P).mp hτ⟩
    obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow
      (ℤ ⧸ Ideal.span {(ell : ℤ)}) ell (𝓞 L ⧸ P) (f t)
    have heq : t = r ^ i := hf (by
      apply AlgEquiv.ext
      intro x
      rw [hi, Int.card_ideal_quot, hfrpow])
    have hval : τ = ρ ^ i := congrArg Subtype.val heq
    rw [hval]
    exact Subgroup.pow_mem (Subgroup.zpowers ρ) (Subgroup.mem_zpowers ρ) i
  · intro hτ
    apply (preservesPrime_iff_mem_stabilizer ℚ L τ P).mpr
    exact (Subgroup.zpowers_le.mpr hr) hτ

end Catalan.A3
end
end


-- Catalan.Density.RelativeFrobenius
section
open NumberField
open scoped Pointwise
noncomputable section
namespace Catalan.A3

theorem integerAutSMulCommClass (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    SMulCommClass (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) where
  smul_comm sigma a b := by
    apply RingOfIntegers.coe_injective
    change sigma (algebraMap K L (a : K) * (b : L)) =
      algebraMap K L (a : K) * sigma (b : L)
    rw [map_mul, sigma.commutes]

noncomputable local instance instanceRelativeFrobenius1IntegerAutSMulCommClass.{u_1, u_2} :
    ∀ (K : Type u_1) (L : Type u_2) [inst : Field K] [NumberField K] [inst_2 : Field L] [NumberField L] [inst_4 : Algebra K L], SMulCommClass Gal(L/K) (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) := @integerAutSMulCommClass


lemma preservesPrime_iff_mem_zpowers_of_canonicalFrob
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (P : Ideal (𝓞 L)) (hPmax : P.IsMaximal) (hPbot : P ≠ ⊥)
    (rho : L ≃ₐ[K] L) (hunram : InertiaTrivial K L P)
    (hfrob : IsArithFrobAt (𝓞 K) rho P) (tau : L ≃ₐ[K] L) :
    PreservesPrime tau P ↔ tau ∈ Subgroup.zpowers rho := by
  classical
  have instMaxP : P.IsMaximal := hPmax
  let instBaseField : Field (𝓞 K ⧸ P.under (𝓞 K)) := Ideal.Quotient.field _
  let instResidueField : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have instFiniteResidue : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hPbot
  have instFiniteBase : Finite (𝓞 K ⧸ P.under (𝓞 K)) :=
    Finite.of_injective _ Ideal.algebraMap_quotient_injective
  obtain ⟨ell, instCharEll⟩ := CharP.exists (𝓞 K ⧸ P.under (𝓞 K))
  have instPrimeEll : Fact ell.Prime := ⟨CharP.char_is_prime (𝓞 K ⧸ P.under (𝓞 K)) ell⟩
  let D := MulAction.stabilizer (L ≃ₐ[K] L) P
  let f : D →* ((𝓞 L ⧸ P) ≃ₐ[𝓞 K ⧸ P.under (𝓞 K)] (𝓞 L ⧸ P)) :=
    Ideal.Quotient.stabilizerHom P (P.under (𝓞 K)) (L ≃ₐ[K] L)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro delta hdelta
    apply Subtype.ext
    apply hunram delta.val
    · exact (preservesPrime_iff_mem_stabilizer K L delta.val P).mpr delta.property
    · intro x
      have hx := DFunLike.congr_fun hdelta (Ideal.Quotient.mk P x)
      change Ideal.Quotient.mk P (integralAut delta.val x) = Ideal.Quotient.mk P x at hx
      exact Ideal.Quotient.eq.mp hx
  have hr : rho ∈ D := hfrob.mem_stabilizer
  let r : D := ⟨rho, hr⟩
  let n : ℕ := Nat.card (𝓞 K ⧸ P.under (𝓞 K))
  have hfr (x : 𝓞 L ⧸ P) : f r x = x ^ n := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P (integralAut rho x) = (Ideal.Quotient.mk P x) ^ n
    rw [← map_pow, Ideal.Quotient.eq]
    exact hfrob x
  have hfrpow (i : ℕ) (x : 𝓞 L ⧸ P) : f (r ^ i) x = x ^ (n ^ i) := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ', map_mul]
      change f r (f (r ^ i) x) = x ^ (n ^ (i + 1))
      rw [hfr, hi, ← pow_mul, pow_succ]
  constructor
  · intro htau
    let t : D := ⟨tau, (preservesPrime_iff_mem_stabilizer K L tau P).mp htau⟩
    obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow
      (𝓞 K ⧸ P.under (𝓞 K)) ell (𝓞 L ⧸ P) (f t)
    have heq : t = r ^ i := hf (by
      apply AlgEquiv.ext
      intro x
      rw [hi, hfrpow])
    have hval : tau = rho ^ i := congrArg Subtype.val heq
    rw [hval]
    exact Subgroup.pow_mem (Subgroup.zpowers rho) (Subgroup.mem_zpowers rho) i
  · intro htau
    apply (preservesPrime_iff_mem_stabilizer K L tau P).mpr
    exact (Subgroup.zpowers_le.mpr hr) htau

end Catalan.A3
end
end


-- Catalan.Thaine.DvrDecomposition
section
noncomputable section
namespace Catalan.Thaine

lemma irreducible_of_addVal_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (pi : R) (hpi : IsDiscreteValuationRing.addVal R pi = 1) : Irreducible pi := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖval : IsDiscreteValuationRing.addVal R ϖ = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer hϖ
  have hassoc : Associated pi ϖ :=
    (IsDiscreteValuationRing.addVal_eq_iff_associated pi ϖ).mp (hpi.trans hϖval.symm)
  exact hassoc.symm.irreducible hϖ

lemma exists_unit_decomposition_of_addVal_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (pi alpha : R) (hpi : IsDiscreteValuationRing.addVal R pi = 1) (halpha : alpha ≠ 0) :
    ∃ (n : ℕ) (u : Rˣ), alpha = (u : R) * pi ^ n ∧
      IsDiscreteValuationRing.addVal R alpha = (n : ℕ∞) := by
  have hpiirr : Irreducible pi := irreducible_of_addVal_one R pi hpi
  obtain ⟨n, u, hdecomp⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible halpha hpiirr
  refine ⟨n, u, hdecomp, ?_⟩
  exact IsDiscreteValuationRing.addVal_def alpha u hpiirr n hdecomp

end Catalan.Thaine
end
end

