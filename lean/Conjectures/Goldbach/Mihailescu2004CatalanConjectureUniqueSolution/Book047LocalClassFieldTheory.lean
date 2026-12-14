import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book043Ramification
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book044LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book045LocalField

-- ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization
section
noncomputable section

universe u v

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

section LocalizationGalois

variable [IsGalois K L]
variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
  (w : AbsoluteValueExtension vK L)

local instance proposition98CompletionBaseAlgebra : Algebra K w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := K) w.1

local instance proposition98CompletionBaseSMul : SMul K w.1.Completion :=
  (AbsoluteValue.extensionCompletionAlgebra (K := K) w.1).toSMul

local instance proposition98CompletionAlgebra : Algebra vK.Completion w.1.Completion :=
  AbsoluteValue.completionAlgebra vK w.1 w.2

abbrev decompositionFieldLocalization : IntermediateField vK.Completion w.1.Completion :=
  AbsoluteValue.algebraicLocalization vK w.1 w.2

abbrev toDecompositionFieldLocalization : L →+* decompositionFieldLocalization vK w :=
  AbsoluteValue.toAlgebraicLocalization vK w.1 w.2

local instance proposition98LocalizationBaseAlgebra : Algebra K (decompositionFieldLocalization vK w) :=
  ((algebraMap vK.Completion (decompositionFieldLocalization vK w)).comp
    (algebraMap K vK.Completion)).toAlgebra

local instance proposition98LocalizationScalarTower :
    IsScalarTower K vK.Completion (decompositionFieldLocalization vK w) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)

def decompositionField_toLocalizationAlgHom :
    L →ₐ[K] decompositionFieldLocalization vK w where
  __ := toDecompositionFieldLocalization vK w
  commutes' x := AbsoluteValue.toAlgebraicLocalization_algebraMap vK w.1 w.2 x

omit [IsGalois K L] in

theorem decompositionField_localization_adjoin_range_eq_top :
    IntermediateField.adjoin vK.Completion
      (Set.range (toDecompositionFieldLocalization vK w)) = ⊤ := by
  let E := decompositionFieldLocalization vK w
  apply IntermediateField.lift_injective E
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  change IntermediateField.adjoin vK.Completion
      (Subtype.val '' Set.range (toDecompositionFieldLocalization vK w)) =
    AbsoluteValue.algebraicLocalization vK w.1 w.2
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨toDecompositionFieldLocalization vK w x, ⟨x, rfl⟩, rfl⟩

omit hvK in

theorem decompositionField_toLocalization_isSeparable (x : L) :
    IsSeparable vK.Completion (toDecompositionFieldLocalization vK w x) := by
  have hx : IsSeparable K
      (decompositionField_toLocalizationAlgHom vK w x) :=
    (Algebra.IsSeparable.isSeparable K x).map
      (decompositionField_toLocalizationAlgHom vK w)
      (decompositionField_toLocalizationAlgHom vK w).injective
  exact IsSeparable.tower_top vK.Completion hx

omit hvK in

theorem decompositionField_toLocalization_minpoly_splits (x : L) :
    ((minpoly vK.Completion (toDecompositionFieldLocalization vK w x)).map
      (algebraMap vK.Completion (decompositionFieldLocalization vK w))).Splits := by
  let i := decompositionField_toLocalizationAlgHom vK w
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hsK : ((minpoly K x).map
      (algebraMap K (decompositionFieldLocalization vK w))).Splits := by
    have hi : i.toRingHom.comp (algebraMap K L) =
        algebraMap K (decompositionFieldLocalization vK w) := i.comp_algebraMap
    have hs := (Normal.splits (F := K) (K := L) inferInstance x).map
      i.toRingHom
    simpa only [Polynomial.map_map, hi] using hs
  have hsTower : (((minpoly K x).map (algebraMap K vK.Completion)).map
      (algebraMap vK.Completion (decompositionFieldLocalization vK w))).Splits := by
    simpa only [Polynomial.map_map,
      IsScalarTower.algebraMap_eq K vK.Completion (decompositionFieldLocalization vK w)] using hsK
  have hdvd : minpoly vK.Completion (toDecompositionFieldLocalization vK w x) ∣
      (minpoly K x).map (algebraMap K vK.Completion) := by
    have h := minpoly.dvd_map_of_isScalarTower K vK.Completion
      (toDecompositionFieldLocalization vK w x)
    have hmin : minpoly K (toDecompositionFieldLocalization vK w x) = minpoly K x :=
      minpoly.algHom_eq i i.injective x
    rwa [hmin] at h
  exact hsTower.of_dvd
    (Polynomial.map_ne_zero
      (Polynomial.map_ne_zero (minpoly.ne_zero hxint)))
    ((Polynomial.map_dvd_map' _).mpr hdvd)

omit hvK in

theorem decompositionField_localization_normal :
    Normal vK.Completion (decompositionFieldLocalization vK w) := by
  let : Algebra.IsAlgebraic vK.Completion (decompositionFieldLocalization vK w) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.1 w.2
  rw [normal_iff]
  intro z
  refine ⟨Algebra.IsIntegral.isIntegral z, ?_⟩
  apply IntermediateField.splits_of_mem_adjoin
      (F := vK.Completion) (K := decompositionFieldLocalization vK w)
      (L := decompositionFieldLocalization vK w)
      (S := Set.range (toDecompositionFieldLocalization vK w))
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact ⟨(decompositionField_toLocalization_isSeparable vK w x).isIntegral,
      decompositionField_toLocalization_minpoly_splits vK w x⟩
  · rw [decompositionField_localization_adjoin_range_eq_top vK w]
    trivial

omit hvK in

theorem decompositionField_localization_separable :
    Algebra.IsSeparable vK.Completion (decompositionFieldLocalization vK w) := by
  let S := Set.range (toDecompositionFieldLocalization vK w)
  have hS : Algebra.IsSeparable vK.Completion
      (IntermediateField.adjoin vK.Completion S) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable
      (F := vK.Completion) (E := decompositionFieldLocalization vK w)).mpr fun y hy => by
      rcases hy with ⟨x, rfl⟩
      exact decompositionField_toLocalization_isSeparable vK w x
  let : Algebra.IsSeparable vK.Completion
      (IntermediateField.adjoin vK.Completion S) := hS
  refine ⟨fun z => ?_⟩
  have hz : z ∈ IntermediateField.adjoin vK.Completion S := by
    rw [decompositionField_localization_adjoin_range_eq_top vK w]
    trivial
  exact IntermediateField.isSeparable_of_mem_isSeparable vK.Completion
    (decompositionFieldLocalization vK w) hz

omit hvK in

theorem algebraicLocalization_isGalois :
    IsGalois vK.Completion (decompositionFieldLocalization vK w) :=
  isGalois_iff.mpr
    ⟨decompositionField_localization_separable vK w,
      decompositionField_localization_normal vK w⟩

abbrev decompositionField_completionImageSubfield :
    Subfield (decompositionFieldLocalization vK w) :=
  (algebraMap vK.Completion (decompositionFieldLocalization vK w)).fieldRange

include hvK

theorem decompositionField_decompositionField_eq_completionImage_comap :
    (decompositionField_completionImageSubfield vK w).comap
        (toDecompositionFieldLocalization vK w) =
      (absoluteValueDecompositionField K w.1).toSubfield := by
  let : IsGalois vK.Completion (decompositionFieldLocalization vK w) :=
    algebraicLocalization_isGalois vK w
  ext x
  change toDecompositionFieldLocalization vK w x ∈
      Set.range (algebraMap vK.Completion (decompositionFieldLocalization vK w)) ↔
    x ∈ absoluteValueDecompositionField K w.1
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed,
    mem_absoluteValueDecompositionField_iff]
  constructor
  · intro hfixed σ hσ
    let δ : absoluteValueDecompositionGroup K w.1 := ⟨σ, hσ⟩
    apply (toDecompositionFieldLocalization vK w).injective
    calc
      toDecompositionFieldLocalization vK w (σ x) =
          decompositionGroupEquivAlgebraicLocalizationAut vK hvK w δ
            (toDecompositionFieldLocalization vK w x) :=
        (localizationRamificationGroups_decompositionGroupEquiv_toLocalization
          vK hvK w δ x).symm
      _ = toDecompositionFieldLocalization vK w x := hfixed _
  · intro hZ τ
    let δ : absoluteValueDecompositionGroup K w.1 :=
      (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w).symm τ
    have hδ : ((δ : L ≃ₐ[K] L) x) = x := hZ δ δ.property
    calc
      τ (toDecompositionFieldLocalization vK w x) =
          decompositionGroupEquivAlgebraicLocalizationAut vK hvK w δ
            (toDecompositionFieldLocalization vK w x) := by
        rw [MulEquiv.apply_symm_apply]
      _ = toDecompositionFieldLocalization vK w ((δ : L ≃ₐ[K] L) x) :=
        localizationRamificationGroups_decompositionGroupEquiv_toLocalization
          vK hvK w δ x
      _ = toDecompositionFieldLocalization vK w x := congrArg (toDecompositionFieldLocalization vK w) hδ

theorem decompositionField_decompositionField_image_eq_intersection :
    (toDecompositionFieldLocalization vK w).fieldRange ⊓
        decompositionField_completionImageSubfield vK w =
      (absoluteValueDecompositionField K w.1).toSubfield.map
        (toDecompositionFieldLocalization vK w) := by
  calc
    (toDecompositionFieldLocalization vK w).fieldRange ⊓
        decompositionField_completionImageSubfield vK w =
      decompositionField_completionImageSubfield vK w ⊓
        (toDecompositionFieldLocalization vK w).fieldRange := by rw [inf_comm]
    _ = ((decompositionField_completionImageSubfield vK w).comap
        (toDecompositionFieldLocalization vK w)).map (toDecompositionFieldLocalization vK w) :=
      (Subfield.map_comap_eq (toDecompositionFieldLocalization vK w)
        (decompositionField_completionImageSubfield vK w)).symm
    _ = (absoluteValueDecompositionField K w.1).toSubfield.map
        (toDecompositionFieldLocalization vK w) := by
      rw [decompositionField_decompositionField_eq_completionImage_comap
        vK hvK w]

omit hvK

omit [IsGalois K L] in

theorem absoluteValueExtension_nonarchimedean_of_base
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1 := by
  rcases hv with ⟨C, hC⟩
  refine ⟨C, fun n => ?_⟩
  have hext := w.2 (n : K)
  simpa using hext.trans_le (hC n)

omit [IsGalois K L] in

theorem decompositionField_decompositionField_nonarchimedean
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1
        (absoluteValueDecompositionField K w.1)) := by
  rcases absoluteValueExtension_nonarchimedean_of_base vK w hv with ⟨C, hC⟩
  exact ⟨C, fun n => by simpa using hC n⟩

theorem decompositionField_completion_nonarchimedean
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (AbsoluteValue.completionAbsoluteValue vK) :=
  (AbsoluteValue.isNonarchimedean_iff_bounded_nat
    (AbsoluteValue.completionAbsoluteValue vK)).1
    (AbsoluteValue.completionAbsoluteValue_isNonarchimedean vK
      ((AbsoluteValue.isNonarchimedean_iff_bounded_nat vK).2 hv))

theorem decompositionField_completionAbsoluteValue_range_eq
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Set.range (AbsoluteValue.completionAbsoluteValue vK) = Set.range vK :=
  AbsoluteValue.completionAbsoluteValue_range_eq vK
    ((AbsoluteValue.isNonarchimedean_iff_bounded_nat vK).2 hv)

include hvK

theorem decompositionField_decompositionField_valueRange_eq
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Set.range
        (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1
          (absoluteValueDecompositionField K w.1)) =
      Set.range vK := by
  let Z := absoluteValueDecompositionField K w.1
  let wZ := AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1 Z
  let aE := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
  apply Set.Subset.antisymm
  · rintro r ⟨z, rfl⟩
    have hz : (z : L) ∈ Z.toSubfield := z.property
    rw [← decompositionField_decompositionField_eq_completionImage_comap
      vK hvK w] at hz
    rcases hz with ⟨y, hy⟩
    have hvalue : wZ z = AbsoluteValue.completionAbsoluteValue vK y := by
      calc
        wZ z = aE (toDecompositionFieldLocalization vK w (z : L)) :=
          (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 (z : L)).symm
        _ = aE (algebraMap vK.Completion (decompositionFieldLocalization vK w) y) := by
          rw [hy]
        _ = AbsoluteValue.completionAbsoluteValue vK y :=
          AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 y
    rw [hvalue]
    exact (Set.ext_iff.mp
      (decompositionField_completionAbsoluteValue_range_eq vK hv)
      (AbsoluteValue.completionAbsoluteValue vK y)).mp ⟨y, rfl⟩
  · rintro r ⟨x, rfl⟩
    refine ⟨algebraMap K Z x, ?_⟩
    change w.1 (algebraMap Z L (algebraMap K Z x)) = vK x
    rw [← IsScalarTower.algebraMap_apply K Z L, w.2 x]

omit hvK

abbrev decompositionField_baseValuationSubring
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    ValuationSubring K :=
  absoluteValueValuationSubring vK hv

abbrev decompositionField_decompositionFieldValuationSubring
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    ValuationSubring (absoluteValueDecompositionField K w.1) :=
  absoluteValueValuationSubring
    (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1
      (absoluteValueDecompositionField K w.1))
    (decompositionField_decompositionField_nonarchimedean vK w hv)

def decompositionField_decompositionField_integerMap
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    decompositionField_baseValuationSubring vK hv →+*
      decompositionField_decompositionFieldValuationSubring vK w hv := by
  let Z := absoluteValueDecompositionField K w.1
  let AK := decompositionField_baseValuationSubring vK hv
  let AZ := decompositionField_decompositionFieldValuationSubring vK w hv
  apply RingHom.codRestrict ((algebraMap K Z).comp AK.subtype) AZ
  intro x
  rw [mem_absoluteValueValuationSubring_iff]
  change w.1 (algebraMap Z L (algebraMap K Z x)) ≤ 1
  rw [← IsScalarTower.algebraMap_apply K Z L, w.2]
  exact (mem_absoluteValueValuationSubring_iff
    vK hv x).mp x.property

omit [IsGalois K L] in
@[simp] theorem decompositionField_decompositionField_integerMap_apply
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK)
    (x : decompositionField_baseValuationSubring vK hv) :
    ((decompositionField_decompositionField_integerMap vK w hv x :
        decompositionField_decompositionFieldValuationSubring vK w hv) :
      absoluteValueDecompositionField K w.1) =
      algebraMap K (absoluteValueDecompositionField K w.1) (x : K) :=
  rfl

instance decompositionField_decompositionField_integerMap_isLocalHom
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalHom (decompositionField_decompositionField_integerMap vK w hv) where
  map_nonunit x hx := by
    rw [← IsLocalRing.notMem_maximalIdeal] at hx ⊢
    intro hxmax
    apply hx
    have hxabs : vK (x : K) < 1 :=
      (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
        vK hv x).mp hxmax
    rw [absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one]
    rw [decompositionField_decompositionField_integerMap_apply]
    change w.1 (algebraMap
      (absoluteValueDecompositionField K w.1) L
      (algebraMap K (absoluteValueDecompositionField K w.1) (x : K))) < 1
    rw [← IsScalarTower.algebraMap_apply K
      (absoluteValueDecompositionField K w.1) L, w.2]
    exact hxabs

def decompositionField_decompositionField_residueMap
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalRing.ResidueField (decompositionField_baseValuationSubring vK hv) →+*
      IsLocalRing.ResidueField
        (decompositionField_decompositionFieldValuationSubring vK w hv) :=
  IsLocalRing.ResidueField.map
    (decompositionField_decompositionField_integerMap vK w hv)

include hvK

theorem decompositionField_decompositionField_residueMap_surjective
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Function.Surjective
      (decompositionField_decompositionField_residueMap vK w hv) := by
  let Z := absoluteValueDecompositionField K w.1
  let AK := decompositionField_baseValuationSubring vK hv
  let AZ := decompositionField_decompositionFieldValuationSubring vK w hv
  let f := decompositionField_decompositionField_integerMap vK w hv
  let aK := AbsoluteValue.completionAbsoluteValue vK
  let aE := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
  let vId : AbsoluteValueExtension vK K := ⟨vK, fun _ => rfl⟩
  intro q
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective q
  have hzmem : ((z : Z) : L) ∈ Z.toSubfield := (z : Z).property
  rw [← decompositionField_decompositionField_eq_completionImage_comap
    vK hvK w] at hzmem
  rcases hzmem with ⟨y, hy⟩
  have hzle :
      (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1 Z)
        (z : Z) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      _ (decompositionField_decompositionField_nonarchimedean vK w hv) _).mp
        z.property
  have hyle : aK y ≤ 1 := by
    calc
      aK y = aE (algebraMap vK.Completion (decompositionFieldLocalization vK w) y) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 y).symm
      _ = aE (toDecompositionFieldLocalization vK w ((z : Z) : L)) := by rw [hy]
      _ = w.1 ((z : Z) : L) :=
        AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 _
      _ ≤ 1 := hzle
  obtain ⟨x, hx⟩ :=
    (AbsoluteValue.denseRange_toCompletion vId.1).exists_dist_lt
      y (show (0 : ℝ) < 1 by norm_num)
  have hclose : aK (y - algebraMap K vK.Completion x) < 1 := by
    change ‖y - AbsoluteValue.toCompletion vId.1 x‖ < 1
    simpa only [dist_eq_norm] using hx
  have hstrong : LubinTate.Valuations.StrongTriangle aK :=
    LubinTate.Valuations.strong_triangle_of_nonarchimedean aK
      (decompositionField_completion_nonarchimedean vK hv)
  have hxle : aK (algebraMap K vK.Completion x) ≤ 1 := by
    calc
      aK (algebraMap K vK.Completion x) =
          aK (y + -(y - algebraMap K vK.Completion x)) := by
        congr 1
        ring
      _ ≤ max (aK y) (aK (-(y - algebraMap K vK.Completion x))) :=
        hstrong _ _
      _ = max (aK y) (aK (y - algebraMap K vK.Completion x)) := by
        rw [AbsoluteValue.map_neg]
      _ ≤ 1 := max_le hyle hclose.le
  have hxbase : vK x ≤ 1 := by
    rw [← AbsoluteValue.completionAbsoluteValue_coe vK x]
    exact hxle
  let xA : AK :=
    ⟨x, (mem_absoluteValueValuationSubring_iff
      vK hv x).mpr hxbase⟩
  refine ⟨IsLocalRing.residue AK xA, ?_⟩
  change IsLocalRing.ResidueField.map f (IsLocalRing.residue AK xA) =
    IsLocalRing.residue AZ z
  rw [IsLocalRing.ResidueField.map_residue]
  rw [ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
  rw [absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one]
  calc
    (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1 Z)
        (((f xA : AZ) : Z) - (z : Z)) =
      aE (toDecompositionFieldLocalization vK w
        ((((f xA : AZ) : Z) - (z : Z) : Z) : L)) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 _).symm
    _ = aE (algebraMap vK.Completion (decompositionFieldLocalization vK w)
        (algebraMap K vK.Completion x - y)) := by
      congr 1
      rw [map_sub (algebraMap vK.Completion (decompositionFieldLocalization vK w))]
      dsimp [f]
      dsimp [xA]
      rw [map_sub, AbsoluteValue.toAlgebraicLocalization_algebraMap, ← hy]
    _ = aK (algebraMap K vK.Completion x - y) :=
      AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 _
    _ = aK (y - algebraMap K vK.Completion x) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      ring
    _ < 1 := hclose

def decompositionField_decompositionField_residueFieldEquiv
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalRing.ResidueField (decompositionField_baseValuationSubring vK hv) ≃+*
      IsLocalRing.ResidueField
        (decompositionField_decompositionFieldValuationSubring vK w hv) :=
  ValuationTheory.DiscreteValuationField.ResidueField.ringEquivOfSurjective
    (decompositionField_decompositionField_integerMap vK w hv)
    (decompositionField_decompositionField_residueMap_surjective vK hvK w hv)

@[simp] theorem decompositionField_decompositionField_residueFieldEquiv_apply
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK)
    (x : IsLocalRing.ResidueField
      (decompositionField_baseValuationSubring vK hv)) :
    decompositionField_decompositionField_residueFieldEquiv vK hvK w hv x =
      decompositionField_decompositionField_residueMap vK w hv x :=
  rfl

omit hvK

end LocalizationGalois

end HilbertRamification
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.CompMulEquiv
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

universe uH uG uA

variable {H : Type uH} {G : Type uG} {A : Type uA}
    [Group H] [Fintype H] [Group G] [Fintype G]
    [CommGroup A] [MulDistribMulAction G A]

theorem tateNorm_compMulEquiv (e : H ≃* G) (a : A) :
    letI := MulDistribMulAction.compHom A e.toMonoidHom
    tateNorm H A a = tateNorm G A a := by
  let := MulDistribMulAction.compHom A e.toMonoidHom
  change (∏ h : H, e h • a) = ∏ g : G, g • a
  exact e.toEquiv.prod_comp fun g ↦ g • a

noncomputable def fixedSubgroupCompMulEquiv (e : H ≃* G) :
    letI := MulDistribMulAction.compHom A e.toMonoidHom
    fixedSubgroup H A ≃* fixedSubgroup G A := by
  letI := MulDistribMulAction.compHom A e.toMonoidHom
  exact
    { toFun := fun x ↦ ⟨x.1, fun g ↦ by
          have hx := x.2 (e.symm g)
          change e (e.symm g) • x.1 = x.1 at hx
          simpa using hx⟩
      invFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (e h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

noncomputable def normKernelCompMulEquiv (e : H ≃* G) :
    letI := MulDistribMulAction.compHom A e.toMonoidHom
    normKernelSubgroup H A ≃* normKernelSubgroup G A := by
  letI := MulDistribMulAction.compHom A e.toMonoidHom
  exact
    { toFun := fun x ↦ ⟨x.1, by
          change tateNorm G A x.1 = 1
          rw [← tateNorm_compMulEquiv e]
          exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by
          change tateNorm H A x.1 = 1
          rw [tateNorm_compMulEquiv e]
          exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

noncomputable def herbrandH0CompMulEquiv (e : H ≃* G) :
    letI := MulDistribMulAction.compHom A e.toMonoidHom
    HerbrandH0 H A ≃* HerbrandH0 G A := by
  letI := MulDistribMulAction.compHom A e.toMonoidHom
  let f := fixedSubgroupCompMulEquiv (A := A) e
  let N :=
    (tateNormSubgroup H A).subgroupOf (fixedSubgroup H A)
  let M :=
    (tateNormSubgroup G A).subgroupOf (fixedSubgroup G A)
  exact quotientMulEquivOfSplit N M
    f.toMonoidHom f.symm.toMonoidHom
    (fun y ↦ f.apply_symm_apply y)
    (fun x hx ↦ by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      rcases hx with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      change tateNorm G A a = x.1
      rw [← tateNorm_compMulEquiv e]
      exact ha)
    (fun y hy ↦ by
      rw [Subgroup.mem_subgroupOf] at hy ⊢
      rcases hy with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      change tateNorm H A a = y.1
      rw [tateNorm_compMulEquiv e]
      exact ha)
    (fun x hx ↦ by
      have hx1 : x = 1 := by
        apply f.injective
        simpa [f] using hx
      rw [hx1]
      exact N.one_mem)

noncomputable def herbrandHMinusOneCompMulEquiv
    (e : H ≃* G) (σ : H) :
    letI := MulDistribMulAction.compHom A e.toMonoidHom
    HerbrandHMinusOne H A σ ≃*
      HerbrandHMinusOne G A (e σ) := by
  letI := MulDistribMulAction.compHom A e.toMonoidHom
  let f := normKernelCompMulEquiv (A := A) e
  let N :=
    (augmentationSubgroup H A σ).subgroupOf
      (normKernelSubgroup H A)
  let M :=
    (augmentationSubgroup G A (e σ)).subgroupOf
      (normKernelSubgroup G A)
  exact quotientMulEquivOfSplit N M
    f.toMonoidHom f.symm.toMonoidHom
    (fun y ↦ f.apply_symm_apply y)
    (fun x hx ↦ by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      rcases hx with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      exact ha)
    (fun y hy ↦ by
      rw [Subgroup.mem_subgroupOf] at hy ⊢
      rcases hy with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      exact ha)
    (fun x hx ↦ by
      have hx1 : x = 1 := by
        apply f.injective
        simpa [f] using hx
      rw [hx1]
      exact N.one_mem)

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Algebra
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

universe u v

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]

noncomputable abbrev localizedCompletionBaseAlgebra
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :
    Algebra vK.Completion (LocalizedCompletion vK w) := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  exact inferInstance

theorem localizedCompletionFiniteDimensional
    [FiniteDimensional K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI : Algebra vK.Completion (LocalizedCompletion vK w) :=
      localizedCompletionBaseAlgebra vK w
    FiniteDimensional vK.Completion (LocalizedCompletion vK w) := by
  let _ := localizedCompletionBaseAlgebra vK w
  exact localizedCompletionModuleFinite vK hvK w

theorem localizedCompletionIsGalois
    [IsGalois K L]
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :
    letI : Algebra vK.Completion (LocalizedCompletion vK w) :=
      localizedCompletionBaseAlgebra vK w
    IsGalois vK.Completion (LocalizedCompletion vK w) := by
  let _ := localizedCompletionBaseAlgebra vK w
  exact HilbertRamification.algebraicLocalization_isGalois vK w

noncomputable abbrev localizedCompletionGlobalAlgebra
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :
    letI : Algebra vK.Completion (LocalizedCompletion vK w) :=
      localizedCompletionBaseAlgebra vK w
    Algebra K (LocalizedCompletion vK w) := by
  letI : Algebra vK.Completion (LocalizedCompletion vK w) :=
    localizedCompletionBaseAlgebra vK w
  exact
    ((algebraMap vK.Completion
        (LocalizedCompletion vK w)).comp
      (algebraMap K vK.Completion)).toAlgebra

theorem localizedCompletionIsScalarTower
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :
    letI : Algebra vK.Completion (LocalizedCompletion vK w) :=
      localizedCompletionBaseAlgebra vK w
    letI := localizedCompletionGlobalAlgebra vK w
    IsScalarTower K vK.Completion
      (LocalizedCompletion vK w) := by
  let _ : Algebra vK.Completion (LocalizedCompletion vK w) :=
    localizedCompletionBaseAlgebra vK w
  let _ := localizedCompletionGlobalAlgebra vK w
  exact IsScalarTower.of_algebraMap_eq' rfl

noncomputable def localizedCompletionToAlgHom
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :
    letI : Algebra vK.Completion (LocalizedCompletion vK w) :=
      localizedCompletionBaseAlgebra vK w
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    L →ₐ[K] LocalizedCompletion vK w := by
  letI : Algebra vK.Completion (LocalizedCompletion vK w) :=
    localizedCompletionBaseAlgebra vK w
  letI := localizedCompletionGlobalAlgebra vK w
  letI := localizedCompletionIsScalarTower vK w
  exact
    { __ := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
      commutes' := fun x ↦ by
        change
          AbsoluteValue.toAlgebraicLocalization
              vK w.1 w.2 (algebraMap K L x) =
            algebraMap vK.Completion
              (LocalizedCompletion vK w)
              (algebraMap K vK.Completion x)
        exact
          AbsoluteValue.toAlgebraicLocalization_algebraMap
            vK w.1 w.2 x }

theorem localizedCompletion_adjoin_range_eq_top
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    IntermediateField.adjoin vK.Completion
      (Set.range
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2)) = ⊤ := by
  let _ := localizedCompletionBaseAlgebra vK w
  let _ := localizedCompletionGlobalAlgebra vK w
  let _ := localizedCompletionIsScalarTower vK w
  exact
    HilbertRamification.decompositionField_localization_adjoin_range_eq_top
      vK w

theorem localizedCompletion_adjoin_image_eq_top_of_adjoin_eq_top
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) (β : L)
    (hβ : IntermediateField.adjoin K {β} = ⊤) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    IntermediateField.adjoin vK.Completion
      {AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 β} = ⊤ := by
  let _ := localizedCompletionBaseAlgebra vK w
  let _ := localizedCompletionGlobalAlgebra vK w
  let _ := localizedCompletionIsScalarTower vK w
  let toF := localizedCompletionToAlgHom vK w
  let βw := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 β
  have hfieldRange :
      toF.fieldRange = IntermediateField.adjoin K {βw} := by
    rw [AlgHom.fieldRange_eq_map, ← hβ,
      IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let R : IntermediateField vK.Completion (LocalizedCompletion vK w) :=
    IntermediateField.adjoin vK.Completion {βw}
  have hKAdjoin :
      IntermediateField.adjoin K {βw} ≤ R.restrictScalars K := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = βw := Set.mem_singleton_iff.mp hx
    subst x
    exact IntermediateField.subset_adjoin vK.Completion
      {βw} (Set.mem_singleton βw)
  have hrange :
      Set.range (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2) ⊆ R := by
    rintro _ ⟨x, rfl⟩
    change toF x ∈ R
    have hx : toF x ∈ toF.fieldRange := ⟨x, rfl⟩
    rw [hfieldRange] at hx
    exact hKAdjoin hx
  apply top_unique
  rw [← localizedCompletion_adjoin_range_eq_top vK w]
  exact IntermediateField.adjoin_le_iff.mpr hrange

variable [IsGalois K L]

theorem localizedCompletion_generator_isSeparable
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    IsSeparable vK.Completion
      (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) := by
  let _ := localizedCompletionBaseAlgebra vK w
  let _ := localizedCompletionGlobalAlgebra vK w
  let _ := localizedCompletionIsScalarTower vK w
  exact
    HilbertRamification.decompositionField_toLocalization_isSeparable
      vK w x

theorem localizedCompletion_generator_minpoly_splits
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    ((minpoly vK.Completion
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)).map
      (algebraMap vK.Completion
        (LocalizedCompletion vK w))).Splits := by
  let _ := localizedCompletionBaseAlgebra vK w
  let _ := localizedCompletionGlobalAlgebra vK w
  let _ := localizedCompletionIsScalarTower vK w
  exact
    HilbertRamification.decompositionField_toLocalization_minpoly_splits
      vK w x

open scoped IsMulCommutative in
omit [IsGalois K L] in

theorem localizedCompletion_isAbelianGalois
    [IsAbelianGalois K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    IsAbelianGalois vK.Completion
      (LocalizedCompletion vK w) := by
  let _ := localizedCompletionBaseAlgebra vK w
  let _ := localizedCompletionGlobalAlgebra vK w
  let _ := localizedCompletionIsScalarTower vK w
  let _ : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  let e :
      absoluteValueDecompositionGroup K w.1 ≃*
        (LocalizedCompletion vK w ≃ₐ[vK.Completion]
          LocalizedCompletion vK w) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  exact
    { is_comm.comm := fun σ τ => by
        apply e.symm.injective
        rw [map_mul, map_mul]
        apply Subtype.ext
        exact mul_comm _ _ }

theorem localizedCompletion_baseField_comap_eq_fixedField_decompositionGroup
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    ((algebraMap vK.Completion
        (LocalizedCompletion vK w)).fieldRange).comap
      (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2) =
        (IntermediateField.fixedField
          (absoluteValueDecompositionGroup K w.1)).toSubfield := by
  let _ := localizedCompletionBaseAlgebra vK w
  let _ := localizedCompletionGlobalAlgebra vK w
  let _ := localizedCompletionIsScalarTower vK w
  let _ : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  ext x
  change
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x ∈
        Set.range
          (algebraMap vK.Completion
            (LocalizedCompletion vK w)) ↔
      x ∈ IntermediateField.fixedField
        (absoluteValueDecompositionGroup K w.1)
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed,
    IntermediateField.mem_fixedField_iff]
  constructor
  · intro hfixed σ hσ
    let δ : absoluteValueDecompositionGroup K w.1 := ⟨σ, hσ⟩
    apply
      (AbsoluteValue.toAlgebraicLocalization
        vK w.1 w.2).injective
    calc
      AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 (σ x) =
        decompositionGroupEquivAlgebraicLocalizationAut
            vK hvK w δ
          (AbsoluteValue.toAlgebraicLocalization
            vK w.1 w.2 x) :=
        (localizationRamificationGroups_decompositionGroupEquiv_toLocalization
          vK hvK w δ x).symm
      _ = AbsoluteValue.toAlgebraicLocalization
            vK w.1 w.2 x :=
        hfixed _
  · intro hZ τ
    let δ : absoluteValueDecompositionGroup K w.1 :=
      (decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w).symm τ
    have hδ : ((δ : L ≃ₐ[K] L) x) = x :=
      hZ δ δ.property
    calc
      τ (AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 x) =
        decompositionGroupEquivAlgebraicLocalizationAut
            vK hvK w δ
          (AbsoluteValue.toAlgebraicLocalization
            vK w.1 w.2 x) := by
        rw [MulEquiv.apply_symm_apply]
      _ = AbsoluteValue.toAlgebraicLocalization
            vK w.1 w.2 ((δ : L ≃ₐ[K] L) x) :=
        localizationRamificationGroups_decompositionGroupEquiv_toLocalization
          vK hvK w δ x
      _ = AbsoluteValue.toAlgebraicLocalization
            vK w.1 w.2 x :=
        congrArg
          (AbsoluteValue.toAlgebraicLocalization
            vK w.1 w.2) hδ

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Generator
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

universe u v

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L]

noncomputable abbrev localizedCompletionDecompositionGroupFintype
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :
    Fintype (absoluteValueDecompositionGroup K w.1) :=
  Fintype.ofFinite _

noncomputable def localizedCompletionGaloisGenerator
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    LocalizedCompletion vK w ≃ₐ[vK.Completion]
      LocalizedCompletion vK w :=
  (decompositionGroupEquivAlgebraicLocalizationAut
    vK hvK w)
      (subgroupGeneratorOfGenerator
        (absoluteValueDecompositionGroup K w.1) σ hgen)

theorem localizedCompletionGaloisGenerator_generates
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    ∀ τ : LocalizedCompletion vK w ≃ₐ[vK.Completion]
        LocalizedCompletion vK w,
      τ ∈ Subgroup.zpowers
        (localizedCompletionGaloisGenerator
          vK hvK w σ hgen) := by
  let := localizedCompletionBaseAlgebra vK w
  let H := absoluteValueDecompositionGroup K w.1
  let e :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let δ :=
    subgroupGeneratorOfGenerator H σ hgen
  intro τ
  rw [show localizedCompletionGaloisGenerator
      vK hvK w σ hgen = e δ from rfl]
  change τ ∈ Subgroup.zpowers (e.toMonoidHom δ)
  rw [← MonoidHom.map_zpowers e.toMonoidHom δ]
  refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
  exact subgroupGeneratorOfGenerator_generates
    H σ hgen (e.symm τ)

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.HerbrandEquiv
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

noncomputable def localHerbrandH0EquivUnitsTateH0
    (vK : AbsoluteValue k ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK ell) :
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
    HerbrandH0 (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ ≃*
      Multiplicative
        (tateCohomology
          (Rep.ofAlgebraAutOnUnits vK.Completion
            (LocalizedCompletion vK w)) 0) := by
  letI := localizedCompletionBaseAlgebra vK w
  letI := localizedCompletionGlobalAlgebra vK w
  letI := localizedCompletionIsScalarTower vK w
  letI : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionFiniteDimensional vK hvK w
  letI : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  letI := localizedCompletionDecompositionGroupFintype vK w
  letI :
      MulDistribMulAction
        (LocalizedCompletion vK w ≃ₐ[vK.Completion]
          LocalizedCompletion vK w)
        (LocalizedCompletion vK w)ˣ :=
    galoisGroupFieldUnitsMulDistribMulAction
      vK.Completion (LocalizedCompletion vK w)
  let e :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let eTate :
      (unitsInvariantSubmodule vK.Completion
          (LocalizedCompletion vK w) ⧸
        unitsTateH0NormSubmodule vK.Completion
          (LocalizedCompletion vK w)) ≃+
        tateCohomology
          (Rep.ofAlgebraAutOnUnits vK.Completion
            (LocalizedCompletion vK w)) 0 :=
    (tateUnitsH0IsoInvariantsQuotient
      vK.Completion
      (LocalizedCompletion vK w)).symm.toLinearEquiv.toAddEquiv
  exact
    (herbrandH0CompMulEquiv
      (A := (LocalizedCompletion vK w)ˣ) e).trans
      ((herbrandH0MulEquivInvariantsNormQuotient
        vK.Completion (LocalizedCompletion vK w)).trans
          eTate.toMultiplicative)

noncomputable def localHerbrandHMinusOneEquivUnitsTateHminusOne
    (vK : AbsoluteValue k ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK ell)
    (σ : ell ≃ₐ[k] ell)
    (hgen : ∀ τ : ell ≃ₐ[k] ell,
      τ ∈ Subgroup.zpowers σ) :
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
    HerbrandHMinusOne
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.1) σ hgen) ≃
      tateCohomology
        (Rep.ofAlgebraAutOnUnits vK.Completion
          (LocalizedCompletion vK w)) (-1) := by
  letI := localizedCompletionBaseAlgebra vK w
  letI := localizedCompletionGlobalAlgebra vK w
  letI := localizedCompletionIsScalarTower vK w
  letI : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionFiniteDimensional vK hvK w
  letI : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  letI := localizedCompletionDecompositionGroupFintype vK w
  letI :
      MulDistribMulAction
        (LocalizedCompletion vK w ≃ₐ[vK.Completion]
          LocalizedCompletion vK w)
        (LocalizedCompletion vK w)ˣ :=
    galoisGroupFieldUnitsMulDistribMulAction
      vK.Completion (LocalizedCompletion vK w)
  let e :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let δ :=
    subgroupGeneratorOfGenerator
      (absoluteValueDecompositionGroup k w.1) σ hgen
  let g :=
    localizedCompletionGaloisGenerator
      vK hvK w σ hgen
  let hg :=
    localizedCompletionGaloisGenerator_generates
      vK hvK w σ hgen
  exact
    (herbrandHMinusOneCompMulEquiv
      (A := (LocalizedCompletion vK w)ˣ)
      e δ).toEquiv.trans
      (herbrandHminusOneEquivUnitsTateHminusOne
        vK.Completion (LocalizedCompletion vK w)
        g hg)

noncomputable def localHerbrandH0EquivNormQuotient
    (vK : AbsoluteValue k ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK ell) :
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
    HerbrandH0 (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ ≃*
      NormQuotient vK.Completion
        (LocalizedCompletion vK w) := by
  letI := localizedCompletionBaseAlgebra vK w
  letI := localizedCompletionGlobalAlgebra vK w
  letI := localizedCompletionIsScalarTower vK w
  letI : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionFiniteDimensional vK hvK w
  letI : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  letI := localizedCompletionDecompositionGroupFintype vK w
  let e0 :=
    localHerbrandH0EquivUnitsTateH0 vK hvK w
  let eAdd :
      tateCohomology
          (Rep.ofAlgebraAutOnUnits vK.Completion
            (LocalizedCompletion vK w)) 0 ≃+
        Additive
          (NormQuotient vK.Completion
            (LocalizedCompletion vK w)) :=
    (H0TateUnitsIsoNormQuotient
      vK.Completion
      (LocalizedCompletion vK w)).toLinearEquiv.toAddEquiv
  exact e0.trans <|
    eAdd.toMultiplicative.trans <|
      MulEquiv.multiplicativeAdditive
        (NormQuotient vK.Completion
          (LocalizedCompletion vK w))

end LocalTateComparison

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Finite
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

theorem localHerbrandH0Finite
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
    Finite
      (HerbrandH0 (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ) := by
  let := localizedCompletionBaseAlgebra vK w
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionFiniteDimensional vK hvK w
  let : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  let := localizedCompletionDecompositionGroupFintype vK w
  let g :=
    localizedCompletionGaloisGenerator
      vK hvK w σ hgen
  let hg :=
    localizedCompletionGaloisGenerator_generates
      vK hvK w σ hgen
  let hcard :=
    finiteExtensionUnits_tate_card_of_generator
      vK.Completion (LocalizedCompletion vK w)
      g hg
  let : Finite
      (tateCohomology
        (Rep.ofAlgebraAutOnUnits vK.Completion
          (LocalizedCompletion vK w)) 0) :=
    hcard.finiteH0
  exact Finite.of_equiv
    (Multiplicative
      (tateCohomology
        (Rep.ofAlgebraAutOnUnits vK.Completion
          (LocalizedCompletion vK w)) 0))
    (localHerbrandH0EquivUnitsTateH0
      vK hvK w).symm.toEquiv

theorem localHerbrandHMinusOneFinite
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
    Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.1)
          σ hgen)) := by
  let := localizedCompletionBaseAlgebra vK w
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionFiniteDimensional vK hvK w
  let : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  let := localizedCompletionDecompositionGroupFintype vK w
  let g :=
    localizedCompletionGaloisGenerator
      vK hvK w σ hgen
  let hg :=
    localizedCompletionGaloisGenerator_generates
      vK hvK w σ hgen
  let hcard :=
    finiteExtensionUnits_tate_card_of_generator
      vK.Completion (LocalizedCompletion vK w)
      g hg
  let : Finite
      (tateCohomology
        (Rep.ofAlgebraAutOnUnits vK.Completion
          (LocalizedCompletion vK w)) (-1)) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard.cardHminusOne]
    exact one_ne_zero
  exact Finite.of_equiv
    (tateCohomology
      (Rep.ofAlgebraAutOnUnits vK.Completion
        (LocalizedCompletion vK w)) (-1))
    (localHerbrandHMinusOneEquivUnitsTateHminusOne
      vK hvK w σ hgen).symm

end LocalTateComparison

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.H0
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

theorem localHerbrandH0_card_eq_localDegree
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
    Nat.card
        (HerbrandH0
          (absoluteValueDecompositionGroup k w.1)
          (LocalizedCompletion vK w)ˣ) =
      Module.finrank vK.Completion
        (LocalizedCompletion vK w) := by
  let := localizedCompletionBaseAlgebra vK w
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionFiniteDimensional vK hvK w
  let : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  let := localizedCompletionDecompositionGroupFintype vK w
  let :=
    decompositionGroupLocalUnitsAction vK hvK w
  let : Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ) :=
    localHerbrandH0Finite vK hvK w σ hgen
  let g :=
    localizedCompletionGaloisGenerator
      vK hvK w σ hgen
  let hg :=
    localizedCompletionGaloisGenerator_generates
      vK hvK w σ hgen
  let hcard :=
    finiteExtensionUnits_tate_card_of_generator
      vK.Completion (LocalizedCompletion vK w)
      g hg
  let : Finite
      (tateCohomology
        (Rep.ofAlgebraAutOnUnits vK.Completion
          (LocalizedCompletion vK w)) 0) :=
    hcard.finiteH0
  calc
    Nat.card
        (HerbrandH0
          (absoluteValueDecompositionGroup k w.1)
          (LocalizedCompletion vK w)ˣ) =
      Nat.card
        (Multiplicative
          (tateCohomology
            (Rep.ofAlgebraAutOnUnits vK.Completion
              (LocalizedCompletion vK w)) 0)) :=
      Nat.card_congr
        (localHerbrandH0EquivUnitsTateH0
          vK hvK w).toEquiv
    _ = Nat.card
        (tateCohomology
          (Rep.ofAlgebraAutOnUnits vK.Completion
            (LocalizedCompletion vK w)) 0) := rfl
    _ = Module.finrank vK.Completion
        (LocalizedCompletion vK w) :=
      hcard.cardH0

end LocalTateComparison

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.HMinusOne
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

theorem localHerbrandHMinusOne_card_eq_one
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
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup k w.1)
          (LocalizedCompletion vK w)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup k w.1)
            σ hgen)) :=
      localHerbrandHMinusOneFinite
        vK hvK w σ hgen
    Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup k w.1)
          (LocalizedCompletion vK w)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup k w.1)
            σ hgen)) = 1 := by
  let := localizedCompletionBaseAlgebra vK w
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionFiniteDimensional vK hvK w
  let : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionIsGalois vK w
  let := localizedCompletionDecompositionGroupFintype vK w
  let :=
    decompositionGroupLocalUnitsAction vK hvK w
  let : Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.1)
          σ hgen)) :=
    localHerbrandHMinusOneFinite
      vK hvK w σ hgen
  let g :=
    localizedCompletionGaloisGenerator
      vK hvK w σ hgen
  let hg :=
    localizedCompletionGaloisGenerator_generates
      vK hvK w σ hgen
  let hcard :=
    finiteExtensionUnits_tate_card_of_generator
      vK.Completion (LocalizedCompletion vK w)
      g hg
  calc
    Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup k w.1)
          (LocalizedCompletion vK w)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup k w.1)
            σ hgen)) =
      Nat.card
        (tateCohomology
          (Rep.ofAlgebraAutOnUnits vK.Completion
            (LocalizedCompletion vK w)) (-1)) :=
      Nat.card_congr
        (localHerbrandHMinusOneEquivUnitsTateHminusOne
          vK hvK w σ hgen)
    _ = 1 := hcard.cardHminusOne

end LocalTateComparison

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.Trivial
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

theorem localHerbrandHMinusOne_eq_one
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
    ∀ c : HerbrandHMinusOne
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.1)
          σ hgen),
      c = 1 := by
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
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.1)
          σ hgen)) :=
    localHerbrandHMinusOneFinite
      vK hvK w σ hgen
  have hcard :
      Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup k w.1)
          (LocalizedCompletion vK w)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup k w.1)
            σ hgen)) = 1 := by
    exact localHerbrandHMinusOne_card_eq_one
      vK hvK w σ hgen
  let _ : Subsingleton
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup k w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.1)
          σ hgen)) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  intro c
  exact Subsingleton.elim c 1

end LocalTateComparison

end LocalClassFieldTheory
end
end


-- ValuedFieldTheory.Valuation.Topology.AdicCompletionInverseLimit
section
noncomputable section

namespace LubinTate
namespace Valuations

universe u v

open ValuationTheory.DiscreteValuationField
open ValuationTheory.Valuations
open Filter Set Topology
open scoped Valued

def adicCompletionUnitsEquiv
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    Rˣ ≃* (AdicCompletion I R)ˣ :=
  Units.mapEquiv (adicCompletionAlgEquiv I).toRingEquiv.toMulEquiv

theorem adicCompletionUnitsEquiv_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (u : Rˣ) :
    (adicCompletionUnitsEquiv I u :
      AdicCompletion I R) =
      adicCompletionAlgEquiv I (u : R) :=
  rfl

theorem adicCompletion_units_coordinates_injective
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    {u v : Rˣ}
    (h : ∀ n : ℕ,
      unitReduction (I ^ n) u = unitReduction (I ^ n) v) :
    u = v := by
  apply Units.ext
  apply adicCompletion_coordinates_injective I
  intro n
  exact congrArg Units.val (h n)

theorem adicCompletion_units_coordinates_surjective
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (z : (AdicCompletion I R)ˣ) :
    ∃ u : Rˣ,
      adicCompletionUnitsEquiv I u = z ∧
        ∀ n : ℕ,
          unitReduction (I ^ n) u =
            Units.map (AdicCompletion.evalₐ I n).toMonoidHom z := by
  refine ⟨(adicCompletionUnitsEquiv I).symm z, ?_, ?_⟩
  · simp
  · intro n
    ext
    simp [unitReduction]
    have hval :
        (((adicCompletionUnitsEquiv I).symm z : Rˣ) : R) =
          (adicCompletionAlgEquiv I).symm
            (z : AdicCompletion I R) := rfl
    rw [hval]
    simp [adicCompletionAlgEquiv]

noncomputable def unitsModIdealEquivQuotientUnits
    {R : Type*} [CommRing R] (I : Ideal R)
    [IsLocalHom (Ideal.Quotient.mk I)] :
    Rˣ ⧸ (unitReduction I).ker ≃* (R ⧸ I)ˣ :=
  QuotientGroup.quotientKerEquivOfSurjective (unitReduction I)
    (unitReduction_surjective_of_isLocalHom I)

theorem unitsModIdealEquivQuotientUnits_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    [IsLocalHom (Ideal.Quotient.mk I)] (u : Rˣ) :
    unitsModIdealEquivQuotientUnits I (QuotientGroup.mk u) =
      unitReduction I u := by
  unfold unitsModIdealEquivQuotientUnits
    QuotientGroup.quotientKerEquivOfSurjective
    QuotientGroup.quotientKerEquivOfRightInverse
  exact QuotientGroup.kerLift_mk (unitReduction I) u

theorem isLocalHom_quotient_maximalIdeal_pow
    {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    IsLocalHom (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ n)) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hn)
  have hpow_le :
      (IsLocalRing.maximalIdeal R) ^ n ≤ IsLocalRing.maximalIdeal R :=
    Ideal.pow_le_self hn0
  exact
    isLocalHom_of_le_jacobson_bot
      ((IsLocalRing.maximalIdeal R) ^ n)
      (hpow_le.trans
        (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)))

noncomputable def unitsModMaximalIdealPowEquiv
    {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Rˣ ⧸ (unitReduction ((IsLocalRing.maximalIdeal R) ^ n)).ker ≃*
      (R ⧸ (IsLocalRing.maximalIdeal R) ^ n)ˣ := by
  letI : IsLocalHom
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ n)) :=
    isLocalHom_quotient_maximalIdeal_pow hn
  exact unitsModIdealEquivQuotientUnits
    ((IsLocalRing.maximalIdeal R) ^ n)

theorem unitsModMaximalIdealPowEquiv_mk
    {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (hn : 1 ≤ n) (u : Rˣ) :
    unitsModMaximalIdealPowEquiv (R := R) hn
        (QuotientGroup.mk u) =
      unitReduction ((IsLocalRing.maximalIdeal R) ^ n) u := by
  let : IsLocalHom
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ n)) :=
    isLocalHom_quotient_maximalIdeal_pow hn
  exact unitsModIdealEquivQuotientUnits_mk
    ((IsLocalRing.maximalIdeal R) ^ n) u

def adicUnitInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) : Type _ :=
  compatibleGroupFamilies (fun n : ℕ => (R ⧸ I ^ n)ˣ)
    (fun {_ _} hmn =>
      Units.map (Ideal.Quotient.factorPow I hmn).toMonoidHom)

def adicUnitInverseLimitCompatibleFamiliesEquiv
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicUnitInverseLimit I ≃
      compatibleGroupFamilies (fun n : ℕ => (R ⧸ I ^ n)ˣ)
        (fun {_ _} hmn =>
          Units.map (Ideal.Quotient.factorPow I hmn).toMonoidHom) := by
  unfold adicUnitInverseLimit
  exact Equiv.refl _

instance adicUnitInverseLimit.instCommGroup
    {R : Type*} [CommRing R] (I : Ideal R) :
    CommGroup (adicUnitInverseLimit I) :=
  (adicUnitInverseLimitCompatibleFamiliesEquiv I).commGroup

def adicUnitInverseLimitRepresentation
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicUnitInverseLimit I ≃*
      compatibleGroupFamilies (fun n : ℕ => (R ⧸ I ^ n)ˣ)
        (fun {_ _} hmn =>
          Units.map (Ideal.Quotient.factorPow I hmn).toMonoidHom) :=
  (adicUnitInverseLimitCompatibleFamiliesEquiv I).mulEquiv

def adicUnitInverseLimit_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, (R ⧸ I ^ n)ˣ)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Units.map (Ideal.Quotient.factorPow I hmn).toMonoidHom (x n) = x m) :
    adicUnitInverseLimit I :=
  (adicUnitInverseLimitCompatibleFamiliesEquiv I).symm ⟨x, compatible⟩

def adicUnitInverseLimit_eval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicUnitInverseLimit I →* (R ⧸ I ^ n)ˣ where
  toFun x := (adicUnitInverseLimitCompatibleFamiliesEquiv I x).1 n
  map_one' := by rfl
  map_mul' _ _ := by rfl

@[simp]
theorem adicUnitInverseLimit_eval_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, (R ⧸ I ^ n)ˣ)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Units.map (Ideal.Quotient.factorPow I hmn).toMonoidHom (x n) = x m)
    (n : ℕ) :
    adicUnitInverseLimit_eval I n (adicUnitInverseLimit_mk I x compatible) =
      x n := by
  rfl

theorem adicUnitInverseLimit_ext
    {R : Type*} [CommRing R] (I : Ideal R)
    {x y : adicUnitInverseLimit I}
    (h : ∀ n : ℕ, adicUnitInverseLimit_eval I n x =
      adicUnitInverseLimit_eval I n y) :
    x = y := by
  apply (adicUnitInverseLimitCompatibleFamiliesEquiv I).injective
  apply Subtype.ext
  funext n
  exact h n

theorem adicUnitInverseLimit_eval_transition
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n) (x : adicUnitInverseLimit I) :
    Units.map (Ideal.Quotient.factorPow I hmn).toMonoidHom
        (adicUnitInverseLimit_eval I n x) =
      adicUnitInverseLimit_eval I m x :=
  (adicUnitInverseLimitCompatibleFamiliesEquiv I x).2 hmn

def adicQuotientInverseLimitUnitsEquiv
    {R : Type*} [CommRing R] (I : Ideal R) :
    (adicQuotientInverseLimit I)ˣ ≃*
      adicUnitInverseLimit I where
  toFun u := adicUnitInverseLimit_mk I
    (fun n => Units.map (adicQuotientInverseLimit_eval I n).toMonoidHom u)
    (fun hmn => by
      ext
      exact adicQuotientInverseLimit_eval_factorPow I hmn
        (u : adicQuotientInverseLimit I))
  invFun u :=
    { val := adicQuotientInverseLimit_mk I
        (fun n => (adicUnitInverseLimit_eval I n u : R ⧸ I ^ n))
        (fun hmn => congrArg Units.val
          (adicUnitInverseLimit_eval_transition I hmn u))
      inv := adicQuotientInverseLimit_mk I
        (fun n =>
          (((adicUnitInverseLimit_eval I n u)⁻¹ : (R ⧸ I ^ n)ˣ) :
            R ⧸ I ^ n))
        (fun hmn => by
          have h := congrArg Units.val
            (congrArg Inv.inv
              (adicUnitInverseLimit_eval_transition I hmn u))
          simpa using h)
      val_inv := by
        apply adicQuotientInverseLimit_ext _; intro n
        exact Units.mul_inv (adicUnitInverseLimit_eval I n u)
      inv_val := by
        apply adicQuotientInverseLimit_ext _; intro n
        exact Units.inv_mul (adicUnitInverseLimit_eval I n u) }
  left_inv u := by
    ext n
    rfl
  right_inv u := by
    apply adicUnitInverseLimit_ext _; intro n
    rfl
  map_mul' u v := by
    apply adicUnitInverseLimit_ext _; intro n
    rfl

def adicCompletionUnitsEquivUnitInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) :
    (AdicCompletion I R)ˣ ≃* adicUnitInverseLimit I :=
  (Units.mapEquiv
      (adicCompletion_equiv_quotientInverseLimit I).toMulEquiv).trans
    (adicQuotientInverseLimitUnitsEquiv I)

def unitsEquivUnitInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    Rˣ ≃* adicUnitInverseLimit I :=
  (adicCompletionUnitsEquiv I).trans
    (adicCompletionUnitsEquivUnitInverseLimit I)

theorem unitsEquivUnitInverseLimit_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (u : Rˣ) (n : ℕ) :
    adicUnitInverseLimit_eval I n (unitsEquivUnitInverseLimit I u) =
      unitReduction (I ^ n) u := by
  ext
  rfl

def adicPositiveUnitInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) : Type _ :=
  compatibleGroupFamilies (fun n : ℕ => (R ⧸ I ^ (n + 1))ˣ)
    (fun {_ _} hmn =>
      Units.map
        (Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)).toMonoidHom)

def adicPositiveUnitInverseLimitCompatibleFamiliesEquiv
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveUnitInverseLimit I ≃
      compatibleGroupFamilies (fun n : ℕ => (R ⧸ I ^ (n + 1))ˣ)
        (fun {_ _} hmn =>
          Units.map
            (Ideal.Quotient.factorPow I
              (Nat.succ_le_succ hmn)).toMonoidHom) := by
  unfold adicPositiveUnitInverseLimit
  exact Equiv.refl _

instance adicPositiveUnitInverseLimit.instCommGroup
    {R : Type*} [CommRing R] (I : Ideal R) :
    CommGroup (adicPositiveUnitInverseLimit I) :=
  (adicPositiveUnitInverseLimitCompatibleFamiliesEquiv I).commGroup

def adicPositiveUnitInverseLimitRepresentation
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveUnitInverseLimit I ≃*
      compatibleGroupFamilies (fun n : ℕ => (R ⧸ I ^ (n + 1))ˣ)
        (fun {_ _} hmn =>
          Units.map
            (Ideal.Quotient.factorPow I
              (Nat.succ_le_succ hmn)).toMonoidHom) :=
  (adicPositiveUnitInverseLimitCompatibleFamiliesEquiv I).mulEquiv

def adicPositiveUnitInverseLimit_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, (R ⧸ I ^ (n + 1))ˣ)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Units.map
          (Ideal.Quotient.factorPow I
            (Nat.succ_le_succ hmn)).toMonoidHom (x n) = x m) :
    adicPositiveUnitInverseLimit I :=
  (adicPositiveUnitInverseLimitCompatibleFamiliesEquiv I).symm
    ⟨x, compatible⟩

def adicPositiveUnitInverseLimit_eval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicPositiveUnitInverseLimit I →* (R ⧸ I ^ (n + 1))ˣ where
  toFun x :=
    (adicPositiveUnitInverseLimitCompatibleFamiliesEquiv I x).1 n
  map_one' := by rfl
  map_mul' _ _ := by rfl

@[simp]
theorem adicPositiveUnitInverseLimit_eval_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, (R ⧸ I ^ (n + 1))ˣ)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Units.map
          (Ideal.Quotient.factorPow I
            (Nat.succ_le_succ hmn)).toMonoidHom (x n) = x m)
    (n : ℕ) :
    adicPositiveUnitInverseLimit_eval I n
        (adicPositiveUnitInverseLimit_mk I x compatible) = x n := by
  rfl

theorem adicPositiveUnitInverseLimit_ext
    {R : Type*} [CommRing R] (I : Ideal R)
    {x y : adicPositiveUnitInverseLimit I}
    (h : ∀ n : ℕ, adicPositiveUnitInverseLimit_eval I n x =
      adicPositiveUnitInverseLimit_eval I n y) :
    x = y := by
  apply (adicPositiveUnitInverseLimitCompatibleFamiliesEquiv I).injective
  apply Subtype.ext
  funext n
  exact h n

theorem adicPositiveUnitInverseLimit_eval_transition
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n) (x : adicPositiveUnitInverseLimit I) :
    Units.map
        (Ideal.Quotient.factorPow I
          (Nat.succ_le_succ hmn)).toMonoidHom
        (adicPositiveUnitInverseLimit_eval I n x) =
      adicPositiveUnitInverseLimit_eval I m x :=
  (adicPositiveUnitInverseLimitCompatibleFamiliesEquiv I x).2 hmn

def adicUnitInverseLimit_toPositive
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicUnitInverseLimit I →
      adicPositiveUnitInverseLimit I :=
  fun u =>
    adicPositiveUnitInverseLimit_mk I
      (fun n => adicUnitInverseLimit_eval I (n + 1) u)
      (fun hmn => adicUnitInverseLimit_eval_transition I
        (Nat.succ_le_succ hmn) u)

def adicPositiveUnitInverseLimit_toAll
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveUnitInverseLimit I →
      adicUnitInverseLimit I :=
  fun u =>
    adicUnitInverseLimit_mk I (fun n => match n with
      | 0 => 1
      | k + 1 => adicPositiveUnitInverseLimit_eval I k u)
    (by
      intro m n hmn
      cases m with
      | zero =>
          ext
          have : Subsingleton (R ⧸ I ^ 0) := by
            simpa only [pow_zero, Ideal.one_eq_top] using
              (inferInstance : Subsingleton (R ⧸ (⊤ : Ideal R)))
          exact Subsingleton.elim _ _
      | succ m =>
          cases n with
          | zero => cases hmn
          | succ n =>
              exact adicPositiveUnitInverseLimit_eval_transition I
                (Nat.succ_le_succ_iff.mp hmn) u)

theorem adicPositiveUnitInverseLimit_toPositive_toAll
    {R : Type*} [CommRing R] (I : Ideal R)
    (u : adicPositiveUnitInverseLimit I) :
    adicUnitInverseLimit_toPositive I
        (adicPositiveUnitInverseLimit_toAll I u) = u := by
  apply adicPositiveUnitInverseLimit_ext _; intro n
  rfl

theorem adicUnitInverseLimit_toAll_toPositive
    {R : Type*} [CommRing R] (I : Ideal R)
    (u : adicUnitInverseLimit I) :
    adicPositiveUnitInverseLimit_toAll I
        (adicUnitInverseLimit_toPositive I u) = u := by
  apply adicUnitInverseLimit_ext _; intro n
  cases n with
  | zero =>
      have : Subsingleton (R ⧸ I ^ 0) := by
        simpa only [pow_zero, Ideal.one_eq_top] using
          (inferInstance : Subsingleton (R ⧸ (⊤ : Ideal R)))
      exact Subsingleton.elim _ _
  | succ n =>
      rfl

def adicUnitInverseLimitEquivPositive
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicUnitInverseLimit I ≃*
      adicPositiveUnitInverseLimit I where
  toFun := adicUnitInverseLimit_toPositive I
  invFun := adicPositiveUnitInverseLimit_toAll I
  left_inv := adicUnitInverseLimit_toAll_toPositive I
  right_inv := adicPositiveUnitInverseLimit_toPositive_toAll I
  map_mul' u v := by
    apply adicPositiveUnitInverseLimit_ext _; intro n
    rfl

def unitsEquivPositiveUnitInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    Rˣ ≃* adicPositiveUnitInverseLimit I :=
  (unitsEquivUnitInverseLimit I).trans
    (adicUnitInverseLimitEquivPositive I)

theorem unitsEquivPositiveUnitInverseLimit_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (u : Rˣ) (n : ℕ) :
    adicPositiveUnitInverseLimit_eval I n
        (unitsEquivPositiveUnitInverseLimit I u) =
      unitReduction (I ^ (n + 1)) u := by
  exact unitsEquivUnitInverseLimit_apply I u (n + 1)

theorem dvrPowerIdeal_one_pow
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    (uniformizerPowerIdeal π 1) ^ n = uniformizerPowerIdeal π n := by
  simp [uniformizerPowerIdeal, Ideal.span_singleton_pow]

theorem dvrPowerIdeal_le_of_le
    {O : Type*} [CommRing O] (π : O) {m n : ℕ} (hmn : m ≤ n) :
    uniformizerPowerIdeal π n ≤ uniformizerPowerIdeal π m := by
  rw [← dvrPowerIdeal_one_pow π m,
    ← dvrPowerIdeal_one_pow π n]
  exact Ideal.pow_le_pow_right hmn

def dvrPowerIdealUnitTransition
    {O : Type*} [CommRing O] (π : O) {m n : ℕ} (hmn : m ≤ n) :
    O ⧸ uniformizerPowerIdeal π (n + 1) →+*
      O ⧸ uniformizerPowerIdeal π (m + 1) :=
  Ideal.Quotient.factor
    (dvrPowerIdeal_le_of_le π (Nat.succ_le_succ hmn))

def dvrPowerIdealUnitInverseLimit
    {O : Type*} [CommRing O] (π : O) : Type _ :=
  compatibleGroupFamilies
    (fun n : ℕ => (O ⧸ uniformizerPowerIdeal π (n + 1))ˣ)
    (fun {_ _} hmn =>
      Units.map
        (dvrPowerIdealUnitTransition π hmn).toMonoidHom)

def dvrPowerIdealUnitInverseLimitCompatibleFamiliesEquiv
    {O : Type*} [CommRing O] (π : O) :
    dvrPowerIdealUnitInverseLimit π ≃
      compatibleGroupFamilies
        (fun n : ℕ => (O ⧸ uniformizerPowerIdeal π (n + 1))ˣ)
        (fun {_ _} hmn =>
          Units.map
            (dvrPowerIdealUnitTransition π hmn).toMonoidHom) := by
  unfold dvrPowerIdealUnitInverseLimit
  exact Equiv.refl _

instance dvrPowerIdealUnitInverseLimit.instCommGroup
    {O : Type*} [CommRing O] (π : O) :
    CommGroup (dvrPowerIdealUnitInverseLimit π) :=
  (dvrPowerIdealUnitInverseLimitCompatibleFamiliesEquiv π).commGroup

def dvrPowerIdealUnitInverseLimitRepresentation
    {O : Type*} [CommRing O] (π : O) :
    dvrPowerIdealUnitInverseLimit π ≃*
      compatibleGroupFamilies
        (fun n : ℕ => (O ⧸ uniformizerPowerIdeal π (n + 1))ˣ)
        (fun {_ _} hmn =>
          Units.map
            (dvrPowerIdealUnitTransition π hmn).toMonoidHom) :=
  (dvrPowerIdealUnitInverseLimitCompatibleFamiliesEquiv π).mulEquiv

def dvrPowerIdealUnitInverseLimit_mk
    {O : Type*} [CommRing O] (π : O)
    (x : ∀ n : ℕ, (O ⧸ uniformizerPowerIdeal π (n + 1))ˣ)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Units.map (dvrPowerIdealUnitTransition π hmn).toMonoidHom (x n) = x m) :
    dvrPowerIdealUnitInverseLimit π :=
  (dvrPowerIdealUnitInverseLimitCompatibleFamiliesEquiv π).symm
    ⟨x, compatible⟩

def dvrPowerIdealUnitInverseLimit_eval
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    dvrPowerIdealUnitInverseLimit π →*
      (O ⧸ uniformizerPowerIdeal π (n + 1))ˣ where
  toFun x :=
    (dvrPowerIdealUnitInverseLimitCompatibleFamiliesEquiv π x).1 n
  map_one' := by rfl
  map_mul' _ _ := by rfl

theorem dvrPowerIdealUnitInverseLimit_ext
    {O : Type*} [CommRing O] (π : O)
    {x y : dvrPowerIdealUnitInverseLimit π}
    (h : ∀ n : ℕ, dvrPowerIdealUnitInverseLimit_eval π n x =
      dvrPowerIdealUnitInverseLimit_eval π n y) :
    x = y := by
  apply (dvrPowerIdealUnitInverseLimitCompatibleFamiliesEquiv π).injective
  apply Subtype.ext
  funext n
  exact h n

def powerIdealStageEquiv
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    (O ⧸ (uniformizerPowerIdeal π 1) ^ (n + 1))ˣ ≃*
      (O ⧸ uniformizerPowerIdeal π (n + 1))ˣ :=
  Units.mapEquiv
    (Ideal.quotientEquivAlgOfEq O
      (dvrPowerIdeal_one_pow π (n + 1))).toRingEquiv.toMulEquiv

theorem powerIdealStageEquiv_apply
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (u : (O ⧸ (uniformizerPowerIdeal π 1) ^ (n + 1))ˣ) :
    (powerIdealStageEquiv π n u :
      O ⧸ uniformizerPowerIdeal π (n + 1)) =
      (Ideal.quotientEquivAlgOfEq O
        (dvrPowerIdeal_one_pow π (n + 1))) (u : _) :=
  rfl

theorem powerIdealStageEquiv_factorPow
    {O : Type*} [CommRing O] (π : O) {m n : ℕ} (hmn : m ≤ n)
    (x : O ⧸ (uniformizerPowerIdeal π 1) ^ (n + 1)) :
    (Ideal.quotientEquivAlgOfEq O
      (dvrPowerIdeal_one_pow π (m + 1)))
        (Ideal.Quotient.factorPow (uniformizerPowerIdeal π 1)
          (Nat.succ_le_succ hmn) x) =
      dvrPowerIdealUnitTransition π hmn
        ((Ideal.quotientEquivAlgOfEq O
          (dvrPowerIdeal_one_pow π (n + 1))) x) := by
  refine Quotient.inductionOn' x ?_
  intro r
  change (Ideal.quotientEquivAlgOfEq O
      (dvrPowerIdeal_one_pow π (m + 1)))
        (Ideal.Quotient.factorPow (uniformizerPowerIdeal π 1)
          (Nat.succ_le_succ hmn)
          (Ideal.Quotient.mk ((uniformizerPowerIdeal π 1) ^ (n + 1)) r)) =
      dvrPowerIdealUnitTransition π hmn
        ((Ideal.quotientEquivAlgOfEq O
          (dvrPowerIdeal_one_pow π (n + 1)))
            (Ideal.Quotient.mk ((uniformizerPowerIdeal π 1) ^ (n + 1)) r))
  rw [Ideal.quotientEquivAlgOfEq_mk]
  simp [dvrPowerIdealUnitTransition, Ideal.Quotient.factorPow]

def adicPositiveUnitInverseLimitEquivDVRPowerIdealUnitInverseLimit
    {O : Type*} [CommRing O] (π : O) :
    adicPositiveUnitInverseLimit (uniformizerPowerIdeal π 1) ≃*
      dvrPowerIdealUnitInverseLimit π :=
  (adicPositiveUnitInverseLimitRepresentation
      (uniformizerPowerIdeal π 1)).trans
    ((compatibleGroupFamiliesMulEquiv
      (fun n : ℕ => (O ⧸ (uniformizerPowerIdeal π 1) ^ (n + 1))ˣ)
      (fun n : ℕ => (O ⧸ uniformizerPowerIdeal π (n + 1))ˣ)
      (fun {_ _} hmn =>
        Units.map
          (Ideal.Quotient.factorPow (uniformizerPowerIdeal π 1)
            (Nat.succ_le_succ hmn)).toMonoidHom)
      (fun {_ _} hmn =>
        Units.map
          (dvrPowerIdealUnitTransition π hmn).toMonoidHom)
      (fun n => powerIdealStageEquiv π n)
      (by
        intro m n hmn u
        apply Units.ext
        exact (powerIdealStageEquiv_factorPow π hmn (u : _)).symm)).trans
      (dvrPowerIdealUnitInverseLimitRepresentation π).symm)

def dvrHigherUnitQuotientTransition
    {O : Type*} [CommRing O] (π : O) {m n : ℕ} (hmn : m ≤ n) :
    Oˣ ⧸ higherUnitSubgroup π (n + 1) →*
      Oˣ ⧸ higherUnitSubgroup π (m + 1) :=
  QuotientGroup.map _ _ (MonoidHom.id Oˣ) <| by
    intro u hu
    exact higherUnitSubgroup_le_of_le π (Nat.succ_le_succ hmn) hu

theorem dvrHigherUnitQuotientTransition_mk
    {O : Type*} [CommRing O] (π : O) {m n : ℕ} (hmn : m ≤ n) (u : Oˣ) :
    dvrHigherUnitQuotientTransition π hmn
        (u : Oˣ ⧸ higherUnitSubgroup π (n + 1)) =
      (u : Oˣ ⧸ higherUnitSubgroup π (m + 1)) := by
  have hmap :
      higherUnitSubgroup π (n + 1) ≤
        (higherUnitSubgroup π (m + 1)).comap (MonoidHom.id Oˣ) := by
    intro x hx
    exact higherUnitSubgroup_le_of_le π (Nat.succ_le_succ hmn) hx
  unfold dvrHigherUnitQuotientTransition
  exact QuotientGroup.map_mk
    (N := higherUnitSubgroup π (n + 1))
    (higherUnitSubgroup π (m + 1)) (MonoidHom.id Oˣ) hmap u

structure DiscreteHigherUnitQuotient
    {O : Type*} [CommRing O] (π : O) (n : ℕ) where

  val : Oˣ ⧸ higherUnitSubgroup π n

namespace DiscreteHigherUnitQuotient

def equiv {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    DiscreteHigherUnitQuotient π n ≃
      Oˣ ⧸ higherUnitSubgroup π n where
  toFun := val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

instance {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    CommGroup (DiscreteHigherUnitQuotient π n) :=
  (equiv π n).commGroup

instance {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    TopologicalSpace (DiscreteHigherUnitQuotient π n) := ⊥

instance {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    DiscreteTopology (DiscreteHigherUnitQuotient π n) :=
  ⟨rfl⟩

def of {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (x : Oˣ ⧸ higherUnitSubgroup π n) :
    DiscreteHigherUnitQuotient π n :=
  ⟨x⟩

@[simp]
theorem val_of {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (x : Oˣ ⧸ higherUnitSubgroup π n) : (of π n x).val = x :=
  rfl

def homeomorph {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    @Homeomorph (DiscreteHigherUnitQuotient π n)
      (Oˣ ⧸ higherUnitSubgroup π n)
      (inferInstance : TopologicalSpace
        (DiscreteHigherUnitQuotient π n))
      (⊥ : TopologicalSpace (Oˣ ⧸ higherUnitSubgroup π n)) := by
  letI : TopologicalSpace (Oˣ ⧸ higherUnitSubgroup π n) := ⊥
  letI : DiscreteTopology (Oˣ ⧸ higherUnitSubgroup π n) := ⟨rfl⟩
  exact
    { toEquiv := equiv π n
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem homeomorph_apply {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (x : DiscreteHigherUnitQuotient π n) : homeomorph π n x = x.val :=
  rfl

@[simp]
theorem equiv_symm_apply {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (x : Oˣ ⧸ higherUnitSubgroup π n) :
    (equiv π n).symm x = of π n x :=
  rfl

end DiscreteHigherUnitQuotient

def dvrHigherUnitQuotientInverseLimit
    {O : Type*} [CommRing O] (π : O) : Type _ :=
  compatibleGroupFamilies
    (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
    (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn)

def dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv
    {O : Type*} [CommRing O] (π : O) :
    dvrHigherUnitQuotientInverseLimit π ≃
      compatibleGroupFamilies
        (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
        (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn) := by
  unfold dvrHigherUnitQuotientInverseLimit
  exact Equiv.refl _

instance dvrHigherUnitQuotientInverseLimit.instCommGroup
    {O : Type*} [CommRing O] (π : O) :
    CommGroup (dvrHigherUnitQuotientInverseLimit π) :=
  (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π).commGroup

def dvrHigherUnitQuotientInverseLimitRepresentation
    {O : Type*} [CommRing O] (π : O) :
    dvrHigherUnitQuotientInverseLimit π ≃*
      compatibleGroupFamilies
        (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
        (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn) :=
  (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π).mulEquiv

def dvrHigherUnitQuotientInverseLimit_mk
    {O : Type*} [CommRing O] (π : O)
    (x : ∀ n : ℕ, Oˣ ⧸ higherUnitSubgroup π (n + 1))
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      dvrHigherUnitQuotientTransition π hmn (x n) = x m) :
    dvrHigherUnitQuotientInverseLimit π :=
  (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π).symm
    ⟨x, compatible⟩

def dvrHigherUnitQuotientInverseLimit_eval
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    dvrHigherUnitQuotientInverseLimit π →*
      Oˣ ⧸ higherUnitSubgroup π (n + 1) where
  toFun x :=
    (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π x).1 n
  map_one' := by rfl
  map_mul' _ _ := by rfl

@[simp]
theorem dvrHigherUnitQuotientInverseLimit_eval_mk
    {O : Type*} [CommRing O] (π : O)
    (x : ∀ n : ℕ, Oˣ ⧸ higherUnitSubgroup π (n + 1))
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      dvrHigherUnitQuotientTransition π hmn (x n) = x m)
    (n : ℕ) :
    dvrHigherUnitQuotientInverseLimit_eval π n
        (dvrHigherUnitQuotientInverseLimit_mk π x compatible) = x n := by
  rfl

theorem dvrHigherUnitQuotientInverseLimit_ext
    {O : Type*} [CommRing O] (π : O)
    {x y : dvrHigherUnitQuotientInverseLimit π}
    (h : ∀ n : ℕ, dvrHigherUnitQuotientInverseLimit_eval π n x =
      dvrHigherUnitQuotientInverseLimit_eval π n y) :
    x = y := by
  apply (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π).injective
  apply Subtype.ext
  funext n
  exact h n

theorem dvrHigherUnitQuotientInverseLimit_eval_transition
    {O : Type*} [CommRing O] (π : O)
    {m n : ℕ} (hmn : m ≤ n)
    (x : dvrHigherUnitQuotientInverseLimit π) :
    dvrHigherUnitQuotientTransition π hmn
        (dvrHigherUnitQuotientInverseLimit_eval π n x) =
      dvrHigherUnitQuotientInverseLimit_eval π m x :=
  (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π x).2 hmn

noncomputable instance dvrHigherUnitQuotientInverseLimit.instTopologicalSpace
    {O : Type*} [CommRing O] (π : O) :
    TopologicalSpace (dvrHigherUnitQuotientInverseLimit π) := by
  letI : (n : ℕ) → TopologicalSpace
      (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⊥
  exact
    (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π).topologicalSpace

noncomputable def
    dvrHigherUnitQuotientInverseLimitRepresentationHomeomorph
    {O : Type*} [CommRing O] (π : O) :
    letI : (n : ℕ) → TopologicalSpace
      (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⊥
    dvrHigherUnitQuotientInverseLimit π ≃ₜ
      compatibleGroupFamilies
        (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
        (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn) := by
  letI : (n : ℕ) → TopologicalSpace
      (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⊥
  exact
    (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π).homeomorph

def dvrHigherUnitQuotientInverseLimit_discreteEval
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    dvrHigherUnitQuotientInverseLimit π →
      DiscreteHigherUnitQuotient π (n + 1) :=
  fun x => DiscreteHigherUnitQuotient.of π (n + 1)
    (dvrHigherUnitQuotientInverseLimit_eval π n x)

theorem dvrHigherUnitQuotientInverseLimit_discreteEval_continuous
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    Continuous (dvrHigherUnitQuotientInverseLimit_discreteEval π n) := by
  let : (n : ℕ) → TopologicalSpace
      (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⊥
  let representation :=
    dvrHigherUnitQuotientInverseLimitRepresentationHomeomorph π
  have hraw : Continuous fun x : dvrHigherUnitQuotientInverseLimit π =>
      (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π x).1 n :=
    (continuous_apply n).comp
      (continuous_subtype_val.comp representation.continuous)
  have hmodel :=
    (DiscreteHigherUnitQuotient.homeomorph π (n + 1)).symm.continuous.comp
      hraw
  change Continuous (fun x : dvrHigherUnitQuotientInverseLimit π =>
    (DiscreteHigherUnitQuotient.equiv π (n + 1)).symm
      ((dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π x).1 n)) at hmodel
  change Continuous (fun x : dvrHigherUnitQuotientInverseLimit π =>
    (DiscreteHigherUnitQuotient.equiv π (n + 1)).symm
      ((dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π x).1 n))
  exact hmodel

theorem dvrHigherUnitQuotientInverseLimit_continuous_iff
    {O : Type*} [CommRing O] {α : Type*} [TopologicalSpace α]
    (π : O) (f : α → dvrHigherUnitQuotientInverseLimit π) :
    Continuous f ↔
      ∀ n : ℕ, Continuous fun x =>
        dvrHigherUnitQuotientInverseLimit_discreteEval π n (f x) := by
  constructor
  · intro hf n
    exact
      (dvrHigherUnitQuotientInverseLimit_discreteEval_continuous π n).comp hf
  · intro h
    let : (n : ℕ) → TopologicalSpace
        (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⊥
    let : (n : ℕ) → DiscreteTopology
        (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⟨rfl⟩
    let representation :=
      dvrHigherUnitQuotientInverseLimitRepresentationHomeomorph π
    have hrepresentation : Continuous fun x => representation (f x) :=
      Continuous.subtype_mk
        (continuous_pi fun n => by
          have hraw :=
            (DiscreteHigherUnitQuotient.homeomorph π (n + 1)).continuous.comp
              (h n)
          change Continuous fun x =>
            dvrHigherUnitQuotientInverseLimit_eval π n (f x)
          exact hraw)
        (fun x => by
          change ∀ {i j : ℕ} (hij : i ≤ j),
            dvrHigherUnitQuotientTransition π hij
                ((dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π
                  (f x)).1 j) =
              (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π
                (f x)).1 i
          exact
            (dvrHigherUnitQuotientInverseLimitCompatibleFamiliesEquiv π
              (f x)).2)
    have hback := representation.symm.continuous.comp hrepresentation
    exact hback.congr fun x => representation.symm_apply_apply (f x)

def unitsToHigherUnitQuotientInverseLimit
    {O : Type*} [CommRing O] (π : O) :
    Oˣ →* dvrHigherUnitQuotientInverseLimit π where
  toFun u := dvrHigherUnitQuotientInverseLimit_mk π
    (fun _ => QuotientGroup.mk u)
    (fun {m n} hmn =>
      dvrHigherUnitQuotientTransition_mk π (m := m) (n := n) hmn u)
  map_one' := by apply dvrHigherUnitQuotientInverseLimit_ext _; intro n; rfl
  map_mul' u v := by apply dvrHigherUnitQuotientInverseLimit_ext _; intro n; rfl

theorem higherUnitQuotient_finiteStage_compat
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {m n : ℕ} (hmn : m ≤ n)
    (q : Oˣ ⧸ higherUnitSubgroup π (n + 1)) :
    units_quotient_equiv hπ
        (Nat.succ_pos m)
        (dvrHigherUnitQuotientTransition π hmn q) =
      Units.map (dvrPowerIdealUnitTransition π hmn).toMonoidHom
        (units_quotient_equiv hπ
          (Nat.succ_pos n) q) := by
  refine QuotientGroup.induction_on q ?_
  intro u
  rw [dvrHigherUnitQuotientTransition_mk]
  ext
  simp [units_quotient_equiv_mk,
    dvrPowerIdealUnitTransition, unitReduction]

def higherUnitQuotientInverseLimitEquivPowerIdealUnitInverseLimit
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) :
    dvrHigherUnitQuotientInverseLimit π ≃*
      dvrPowerIdealUnitInverseLimit π :=
  (dvrHigherUnitQuotientInverseLimitRepresentation π).trans
    ((compatibleGroupFamiliesMulEquiv
      (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
      (fun n : ℕ => (O ⧸ uniformizerPowerIdeal π (n + 1))ˣ)
      (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn)
      (fun {_ _} hmn =>
        Units.map
          (dvrPowerIdealUnitTransition π hmn).toMonoidHom)
      (fun n => units_quotient_equiv hπ
        (Nat.succ_pos n))
      (by
        intro m n hmn q
        exact (higherUnitQuotient_finiteStage_compat
          hπ hmn q).symm)).trans
      (dvrPowerIdealUnitInverseLimitRepresentation π).symm)

def dvrUnitsEquivHigherUnitQuotientInverseLimit
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) [IsAdicComplete (uniformizerPowerIdeal π 1) O] :
    Oˣ ≃* dvrHigherUnitQuotientInverseLimit π :=
  ((unitsEquivPositiveUnitInverseLimit (uniformizerPowerIdeal π 1)).trans
    (adicPositiveUnitInverseLimitEquivDVRPowerIdealUnitInverseLimit π)).trans
    (higherUnitQuotientInverseLimitEquivPowerIdealUnitInverseLimit hπ).symm

theorem dvrUnitsEquivHigherUnitQuotientInverseLimit_apply
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) [IsAdicComplete (uniformizerPowerIdeal π 1) O]
    (u : Oˣ) (n : ℕ) :
    dvrHigherUnitQuotientInverseLimit_eval π n
        (dvrUnitsEquivHigherUnitQuotientInverseLimit hπ u) =
      QuotientGroup.mk u := by
  apply
    (units_quotient_equiv hπ
      (Nat.succ_pos n)).injective
  change units_quotient_equiv hπ (Nat.succ_pos n)
      (dvrHigherUnitQuotientInverseLimit_eval π n
        (dvrUnitsEquivHigherUnitQuotientInverseLimit hπ u)) =
    units_quotient_equiv hπ (Nat.succ_pos n)
      (QuotientGroup.mk u)
  rw [units_quotient_equiv_mk]
  change dvrPowerIdealUnitInverseLimit_eval π n
      ((higherUnitQuotientInverseLimitEquivPowerIdealUnitInverseLimit hπ)
        (dvrUnitsEquivHigherUnitQuotientInverseLimit hπ u)) =
    unitReduction (uniformizerPowerIdeal π (n + 1)) u
  simp [dvrUnitsEquivHigherUnitQuotientInverseLimit,
    adicPositiveUnitInverseLimitEquivDVRPowerIdealUnitInverseLimit,
    unitReduction]
  ext
  change (Ideal.quotientEquivAlgOfEq O
      (dvrPowerIdeal_one_pow π (n + 1)))
        (Ideal.Quotient.mk ((uniformizerPowerIdeal π 1) ^ (n + 1)) (u : O)) =
    Ideal.Quotient.mk (uniformizerPowerIdeal π (n + 1)) (u : O)
  rw [Ideal.quotientEquivAlgOfEq_mk]

theorem higherUnitQuotient_mk_eq_mk_iff_sub_mem
    {O : Type*} [CommRing O] (π : O) (n : ℕ) (u v : Oˣ) :
    (QuotientGroup.mk v : Oˣ ⧸ higherUnitSubgroup π n) =
        QuotientGroup.mk u ↔
      (v : O) - (u : O) ∈ uniformizerPowerIdeal π n := by
  constructor
  · intro h
    have hdiv : v / u ∈ higherUnitSubgroup π n := by
      exact (QuotientGroup.eq_iff_div_mem
        (N := higherUnitSubgroup π n) (x := v) (y := u)).1 h
    have hmem :
        ((v / u : Oˣ) : O) - 1 ∈ uniformizerPowerIdeal π n :=
      (mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal
        (π := π) (n := n) (u := v / u)).1 hdiv
    have hmul :
        (((v / u : Oˣ) : O) - 1) * (u : O) ∈
          uniformizerPowerIdeal π n :=
      (uniformizerPowerIdeal π n).mul_mem_right (u : O) hmem
    have hcalc :
        (((v / u : Oˣ) : O) - 1) * (u : O) = (v : O) - (u : O) := by
      calc
        (((v / u : Oˣ) : O) - 1) * (u : O)
            = ((v : O) * ((u⁻¹ : Oˣ) : O) - 1) * (u : O) := rfl
        _ = (v : O) * (((u⁻¹ : Oˣ) : O) * (u : O)) - (u : O) := by ring
        _ = (v : O) - (u : O) := by simp
    simpa [hcalc] using hmul
  · intro hsub
    have hmem :
        ((v / u : Oˣ) : O) - 1 ∈ uniformizerPowerIdeal π n := by
      have hmul :
          ((v : O) - (u : O)) * ((u⁻¹ : Oˣ) : O) ∈
            uniformizerPowerIdeal π n :=
        (uniformizerPowerIdeal π n).mul_mem_right ((u⁻¹ : Oˣ) : O) hsub
      convert hmul using 1
      calc
        ((v / u : Oˣ) : O) - 1
            = (v : O) * ((u⁻¹ : Oˣ) : O) - 1 := rfl
        _ = (v : O) * ((u⁻¹ : Oˣ) : O) -
              (u : O) * ((u⁻¹ : Oˣ) : O) := by simp
        _ = ((v : O) - (u : O)) * ((u⁻¹ : Oˣ) : O) := by ring
    have hdiv : v / u ∈ higherUnitSubgroup π n :=
      (mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal
        (π := π) (n := n) (u := v / u)).2 hmem
    exact (QuotientGroup.eq_iff_div_mem
      (N := higherUnitSubgroup π n) (x := v) (y := u)).2 hdiv

noncomputable abbrev adicUnitsTopology
    {O : Type*} [CommRing O] (I : Ideal O) : TopologicalSpace Oˣ := by
  letI : TopologicalSpace O := I.adicTopology
  exact inferInstance

theorem higherUnitQuotient_mk_continuous_adic_raw
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    @Continuous Oˣ (Oˣ ⧸ higherUnitSubgroup π n)
      (adicUnitsTopology (uniformizerPowerIdeal π 1))
      (⊥ : TopologicalSpace (Oˣ ⧸ higherUnitSubgroup π n))
      (fun u : Oˣ =>
        (QuotientGroup.mk u : Oˣ ⧸ higherUnitSubgroup π n)) := by
  let : TopologicalSpace O := (uniformizerPowerIdeal π 1).adicTopology
  let : TopologicalSpace (Oˣ ⧸ higherUnitSubgroup π n) := ⊥
  let : DiscreteTopology (Oˣ ⧸ higherUnitSubgroup π n) := ⟨rfl⟩
  rw [continuous_iff_continuousAt]
  intro u
  change Filter.Tendsto
    (fun v : Oˣ => (QuotientGroup.mk v :
      Oˣ ⧸ higherUnitSubgroup π n)) (𝓝 u)
    (𝓝 (QuotientGroup.mk u : Oˣ ⧸ higherUnitSubgroup π n))
  rw [@nhds_discrete (Oˣ ⧸ higherUnitSubgroup π n) _ _]
  rw [Filter.tendsto_def]
  intro s hs
  rw [mem_pure] at hs
  let ball : Set O :=
    (fun y => (u : O) + y) ''
      (((uniformizerPowerIdeal π 1) ^ n : Ideal O) : Set O)
  have hball : ball ∈ 𝓝 (u : O) :=
    (Ideal.hasBasis_nhds_adic (uniformizerPowerIdeal π 1) (u : O)).mem_iff.mpr
      ⟨n, trivial, subset_rfl⟩
  have hpre : {v : Oˣ | (v : O) ∈ ball} ∈ 𝓝 u :=
    Units.continuous_val.continuousAt hball
  exact mem_of_superset hpre (by
    intro v hv
    rcases hv with ⟨z, hz, hzv⟩
    have hsub : (v : O) - (u : O) ∈ uniformizerPowerIdeal π n := by
      rw [← dvrPowerIdeal_one_pow π n]
      have hz_eq : (v : O) - (u : O) = z := by
        rw [← hzv]
        ring
      simpa [hz_eq] using hz
    have hq :
        (QuotientGroup.mk v : Oˣ ⧸ higherUnitSubgroup π n) =
          QuotientGroup.mk u :=
      (higherUnitQuotient_mk_eq_mk_iff_sub_mem
        π n u v).2 hsub
    simpa [hq] using hs)

theorem higherUnitQuotient_mk_continuous_adic
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    Continuous fun u : WithTopology Oˣ
        (adicUnitsTopology (uniformizerPowerIdeal π 1)) =>
      DiscreteHigherUnitQuotient.of π n
        (QuotientGroup.mk u.ofTopology : Oˣ ⧸ higherUnitSubgroup π n) := by
  let : TopologicalSpace O := (uniformizerPowerIdeal π 1).adicTopology
  let : TopologicalSpace (Oˣ ⧸ higherUnitSubgroup π n) := ⊥
  let : DiscreteTopology (Oˣ ⧸ higherUnitSubgroup π n) := ⟨rfl⟩
  have hraw := higherUnitQuotient_mk_continuous_adic_raw π n
  have hunderlying : Continuous fun u :
      WithTopology Oˣ
      (adicUnitsTopology (uniformizerPowerIdeal π 1)) =>
        (QuotientGroup.mk u.ofTopology : Oˣ ⧸ higherUnitSubgroup π n) :=
    hraw.comp (WithTopology.continuous_ofTopology
      (adicUnitsTopology (uniformizerPowerIdeal π 1)))
  have hmodel :=
    (DiscreteHigherUnitQuotient.homeomorph π n).symm.continuous.comp
      hunderlying
  change Continuous (fun u : WithTopology Oˣ
      (adicUnitsTopology (uniformizerPowerIdeal π 1)) =>
    (DiscreteHigherUnitQuotient.equiv π n).symm
      (QuotientGroup.mk u.ofTopology : Oˣ ⧸ higherUnitSubgroup π n)) at hmodel
  simpa only [DiscreteHigherUnitQuotient.equiv_symm_apply] using hmodel

noncomputable def unitsCompatibleFamiliesHomeomorph
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) [IsAdicComplete (uniformizerPowerIdeal π 1) O] :
    letI : TopologicalSpace O := (uniformizerPowerIdeal π 1).adicTopology
    letI : (n : ℕ) →
      TopologicalSpace (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⊥
    Oˣ ≃ₜ compatibleGroupFamilies
      (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
      (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn) := by
  letI : TopologicalSpace O := (uniformizerPowerIdeal π 1).adicTopology
  letI : (n : ℕ) →
      TopologicalSpace (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⊥
  letI : (n : ℕ) →
      DiscreteTopology (Oˣ ⧸ higherUnitSubgroup π (n + 1)) :=
    fun _ => ⟨rfl⟩
  let e := (dvrUnitsEquivHigherUnitQuotientInverseLimit hπ).trans
    (dvrHigherUnitQuotientInverseLimitRepresentation π)
  let c := (dvrHigherUnitQuotientInverseLimitRepresentation π).toMonoidHom.comp
    (unitsToHigherUnitQuotientInverseLimit π)
  refine
    { toFun := fun u => c u
      invFun := fun q => e.symm q
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro u
    have hc : c u = e u := by
      ext n
      exact (dvrUnitsEquivHigherUnitQuotientInverseLimit_apply
        hπ u n).symm
    change e.symm (c u) = u
    rw [hc]
    exact e.left_inv u
  · intro q
    ext n
    change (QuotientGroup.mk (e.symm q) :
        Oˣ ⧸ higherUnitSubgroup π (n + 1)) = q.1 n
    calc
      (QuotientGroup.mk (e.symm q) :
          Oˣ ⧸ higherUnitSubgroup π (n + 1)) =
          (e (e.symm q)).1 n :=
        (dvrUnitsEquivHigherUnitQuotientInverseLimit_apply
          hπ (e.symm q) n).symm
      _ = q.1 n := by simp [e.apply_symm_apply q]
  · change Continuous fun u : Oˣ => c u
    exact Continuous.subtype_mk
      (continuous_pi fun n => by
        simpa [c, unitsToHigherUnitQuotientInverseLimit] using
          (higherUnitQuotient_mk_continuous_adic_raw π (n + 1)))
      (by
        intro u m n hmn
        exact dvrHigherUnitQuotientTransition_mk π hmn u)
  · apply Units.continuous_iff.mpr
    constructor
    · rw [continuous_iff_continuousAt]
      intro q
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      rcases (Ideal.hasBasis_nhds_adic (uniformizerPowerIdeal π 1)
          ((e.symm q : Oˣ) : O)).mem_iff.mp hs with
        ⟨n, _hn, hns⟩
      let cylinder : Set (compatibleGroupFamilies
          (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
          (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn)) :=
        {q' | q'.1 n = q.1 n}
      have hcont_coord :
          Continuous fun q' : compatibleGroupFamilies
              (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
              (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn) =>
            q'.1 n := by
        exact (continuous_apply n).comp continuous_subtype_val
      have hcyl_open : IsOpen cylinder := by
        exact
          (isOpen_discrete
            ({q.1 n} : Set (Oˣ ⧸ higherUnitSubgroup π (n + 1)))).preimage
              hcont_coord
      have hqmem : q ∈ cylinder := rfl
      exact mem_of_superset (hcyl_open.mem_nhds hqmem) (by
        intro q' hq'
        apply hns
        have hmk :
            (QuotientGroup.mk (e.symm q') :
                Oˣ ⧸ higherUnitSubgroup π (n + 1)) =
              QuotientGroup.mk (e.symm q) := by
          calc
            (QuotientGroup.mk (e.symm q') :
                Oˣ ⧸ higherUnitSubgroup π (n + 1)) =
                (e (e.symm q')).1 n :=
              (dvrUnitsEquivHigherUnitQuotientInverseLimit_apply
                hπ (e.symm q') n).symm
            _ = q'.1 n := by simp [e.apply_symm_apply q']
            _ = q.1 n := hq'
            _ = (e (e.symm q)).1 n := by simp [e.apply_symm_apply q]
            _ = QuotientGroup.mk (e.symm q) :=
              dvrUnitsEquivHigherUnitQuotientInverseLimit_apply
                hπ (e.symm q) n
        have hsub_succ :
            ((e.symm q' : Oˣ) : O) - ((e.symm q : Oˣ) : O) ∈
              uniformizerPowerIdeal π (n + 1) :=
          (higherUnitQuotient_mk_eq_mk_iff_sub_mem
            π (n + 1) (e.symm q) (e.symm q')).1 hmk
        have hsub :
            ((e.symm q' : Oˣ) : O) - ((e.symm q : Oˣ) : O) ∈
              (uniformizerPowerIdeal π 1) ^ n := by
          rw [dvrPowerIdeal_one_pow π n]
          exact dvrPowerIdeal_le_of_le π (Nat.le_succ n) hsub_succ
        refine ⟨((e.symm q' : Oˣ) : O) - ((e.symm q : Oˣ) : O), hsub, ?_⟩
        change ((e.symm q : Oˣ) : O) +
            (((e.symm q' : Oˣ) : O) - ((e.symm q : Oˣ) : O)) =
          ((e.symm q' : Oˣ) : O)
        ring)
    · rw [continuous_iff_continuousAt]
      intro q
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      rcases (Ideal.hasBasis_nhds_adic (uniformizerPowerIdeal π 1)
          (((e.symm q)⁻¹ : Oˣ) : O)).mem_iff.mp hs with
        ⟨n, _hn, hns⟩
      let cylinder : Set (compatibleGroupFamilies
          (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
          (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn)) :=
        {q' | q'.1 n = q.1 n}
      have hcont_coord :
          Continuous fun q' : compatibleGroupFamilies
              (fun n : ℕ => Oˣ ⧸ higherUnitSubgroup π (n + 1))
              (fun {_ _} hmn => dvrHigherUnitQuotientTransition π hmn) =>
            q'.1 n := by
        exact (continuous_apply n).comp continuous_subtype_val
      have hcyl_open : IsOpen cylinder := by
        exact
          (isOpen_discrete
            ({q.1 n} : Set (Oˣ ⧸ higherUnitSubgroup π (n + 1)))).preimage
              hcont_coord
      have hqmem : q ∈ cylinder := rfl
      exact mem_of_superset (hcyl_open.mem_nhds hqmem) (by
        intro q' hq'
        apply hns
        have hmk :
            (QuotientGroup.mk (e.symm q') :
                Oˣ ⧸ higherUnitSubgroup π (n + 1)) =
              QuotientGroup.mk (e.symm q) := by
          calc
            (QuotientGroup.mk (e.symm q') :
                Oˣ ⧸ higherUnitSubgroup π (n + 1)) =
                (e (e.symm q')).1 n :=
              (dvrUnitsEquivHigherUnitQuotientInverseLimit_apply
                hπ (e.symm q') n).symm
            _ = q'.1 n := by simp [e.apply_symm_apply q']
            _ = q.1 n := hq'
            _ = (e (e.symm q)).1 n := by simp [e.apply_symm_apply q]
            _ = QuotientGroup.mk (e.symm q) :=
              dvrUnitsEquivHigherUnitQuotientInverseLimit_apply
                hπ (e.symm q) n
        have hinv_mk :
            (QuotientGroup.mk ((e.symm q')⁻¹ : Oˣ) :
                Oˣ ⧸ higherUnitSubgroup π (n + 1)) =
              QuotientGroup.mk ((e.symm q)⁻¹ : Oˣ) := by
          simpa using congrArg Inv.inv hmk
        have hinv_sub_succ :
            (((e.symm q')⁻¹ : Oˣ) : O) - (((e.symm q)⁻¹ : Oˣ) : O) ∈
              uniformizerPowerIdeal π (n + 1) :=
          (higherUnitQuotient_mk_eq_mk_iff_sub_mem
            π (n + 1) ((e.symm q)⁻¹ : Oˣ) ((e.symm q')⁻¹ : Oˣ)).1 hinv_mk
        have hinv_sub :
            (((e.symm q')⁻¹ : Oˣ) : O) - (((e.symm q)⁻¹ : Oˣ) : O) ∈
              (uniformizerPowerIdeal π 1) ^ n := by
          rw [dvrPowerIdeal_one_pow π n]
          exact dvrPowerIdeal_le_of_le π (Nat.le_succ n)
            hinv_sub_succ
        refine
          ⟨(((e.symm q')⁻¹ : Oˣ) : O) - (((e.symm q)⁻¹ : Oˣ) : O),
            hinv_sub, ?_⟩
        change (((e.symm q)⁻¹ : Oˣ) : O) +
            ((((e.symm q')⁻¹ : Oˣ) : O) - (((e.symm q)⁻¹ : Oˣ) : O)) =
          (((e.symm q')⁻¹ : Oˣ) : O)
        ring)

noncomputable def unitsEquivHigherUnitQuotientInverseLimitHomeomorph
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π)
    [IsAdicComplete (uniformizerPowerIdeal π 1) O] :
    WithTopology Oˣ
        (adicUnitsTopology (uniformizerPowerIdeal π 1)) ≃ₜ
      dvrHigherUnitQuotientInverseLimit π := by
  letI : TopologicalSpace O := (uniformizerPowerIdeal π 1).adicTopology
  letI : (n : ℕ) → TopologicalSpace
      (Oˣ ⧸ higherUnitSubgroup π (n + 1)) := fun _ => ⊥
  let source := WithTopology.homeomorph
    (α := Oˣ)
    (topology := adicUnitsTopology (uniformizerPowerIdeal π 1))
  let algebraic := unitsCompatibleFamiliesHomeomorph hπ
  let target := dvrHigherUnitQuotientInverseLimitRepresentationHomeomorph π
  exact source.trans (algebraic.trans target.symm)

def completeDVF_valuationSubring_adicCompletionAlgEquiv
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) :
    F.valuationSubring ≃ₐ[F.valuationSubring]
      AdicCompletion F.maximalIdeal F.valuationSubring :=
  adicCompletionAlgEquiv F.maximalIdeal

def completeDVF_valuationSubring_quotientInverseLimitEquiv
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) :
    F.valuationSubring ≃+*
      adicQuotientInverseLimit F.maximalIdeal :=
  adicQuotientInverseLimitEquiv F.maximalIdeal

theorem completeDVF_valuationSubring_quotientInverseLimitEquiv_apply
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    (x : F.valuationSubring) (n : ℕ) :
    adicQuotientInverseLimit_eval F.maximalIdeal n
        (completeDVF_valuationSubring_quotientInverseLimitEquiv F x) =
      Ideal.Quotient.mk (F.maximalIdeal ^ n) x := by
  exact adicQuotientInverseLimitEquiv_apply F.maximalIdeal x n

def completeDVF_units_adicCompletionUnitsEquiv
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) :
    F.valuationSubringˣ ≃*
      (AdicCompletion F.maximalIdeal F.valuationSubring)ˣ :=
  adicCompletionUnitsEquiv F.maximalIdeal

theorem completeDVF_units_adicCompletionUnitsEquiv_apply
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    (u : F.valuationSubringˣ) :
    (completeDVF_units_adicCompletionUnitsEquiv F u :
      AdicCompletion F.maximalIdeal F.valuationSubring) =
      completeDVF_valuationSubring_adicCompletionAlgEquiv F
        (u : F.valuationSubring) := by
  rfl

theorem completeDVF_units_coordinates_injective
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {u₁ u₂ : F.valuationSubringˣ}
    (h :
      ∀ n : ℕ,
        unitReduction (F.maximalIdeal ^ n) u₁ =
          unitReduction (F.maximalIdeal ^ n) u₂) :
    u₁ = u₂ := by
  exact adicCompletion_units_coordinates_injective
    F.maximalIdeal h

theorem completeDVF_units_coordinates_surjective
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    (z : (AdicCompletion F.maximalIdeal F.valuationSubring)ˣ) :
    ∃ u : F.valuationSubringˣ,
      completeDVF_units_adicCompletionUnitsEquiv F u = z ∧
        ∀ n : ℕ,
          unitReduction (F.maximalIdeal ^ n) u =
            Units.map (AdicCompletion.evalₐ F.maximalIdeal n).toMonoidHom z := by
  exact adicCompletion_units_coordinates_surjective F.maximalIdeal z

def completeDVF_unitsEquivUnitInverseLimit
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) :
    F.valuationSubringˣ ≃*
      adicUnitInverseLimit F.maximalIdeal :=
  unitsEquivUnitInverseLimit F.maximalIdeal

theorem completeDVF_unitsEquivUnitInverseLimit_apply
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    (u : F.valuationSubringˣ) (n : ℕ) :
    adicUnitInverseLimit_eval F.maximalIdeal n
        (completeDVF_unitsEquivUnitInverseLimit F u) =
      unitReduction (F.maximalIdeal ^ n) u := by
  exact unitsEquivUnitInverseLimit_apply F.maximalIdeal u n

noncomputable def completeDVF_unitsModMaximalIdealPowEquiv
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {n : ℕ} (hn : 1 ≤ n) :
    F.valuationSubringˣ ⧸
        (unitReduction (F.maximalIdeal ^ n)).ker ≃*
      (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ := by
  exact unitsModMaximalIdealPowEquiv
    (R := F.valuationSubring) hn

theorem completeDVF_unitsModMaximalIdealPowEquiv_mk
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {n : ℕ} (hn : 1 ≤ n) (u : F.valuationSubringˣ) :
    completeDVF_unitsModMaximalIdealPowEquiv F hn
        (QuotientGroup.mk u) =
      unitReduction (F.maximalIdeal ^ n) u := by
  exact unitsModMaximalIdealPowEquiv_mk
    (R := F.valuationSubring) hn u

theorem completeDVF_valuationSubring_quotient_coordinates_injective
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {x y : F.valuationSubring}
    (h :
      ∀ n : ℕ,
        Ideal.Quotient.mk (F.maximalIdeal ^ n) x =
          Ideal.Quotient.mk (F.maximalIdeal ^ n) y) :
    x = y := by
  have hsub :
      ∀ n : ℕ, x - y ∈ F.maximalIdeal ^ n := by
    intro n
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ n)
        (x := x) (y := y)).1 (h n)
  exact sub_eq_zero.mp (F.eq_zero_of_mem_maximalIdeal_pow_all hsub)

theorem completeDVF_units_quotient_coordinates_injective
    {K : Type u} [Field K]
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {u₁ u₂ : F.valuationSubringˣ}
    (h :
      ∀ n : ℕ,
        Ideal.Quotient.mk (F.maximalIdeal ^ n) (u₁ : F.valuationSubring) =
          Ideal.Quotient.mk (F.maximalIdeal ^ n) (u₂ : F.valuationSubring)) :
    u₁ = u₂ := by
  exact F.unit_eq_of_idealQuotient_eq_all h

def completeValuedField_valuationSubringEquivPositiveQuotientInverseLimit
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K] :
    let val := (Valued.v : Valuation K Gamma)
    let O := val.valuationSubring
    let m := IsLocalRing.maximalIdeal O
    O ≃+* adicPositiveQuotientInverseLimit m := by
  dsimp only
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K :=
    completeDVFOfCompleteValuedField (K := K) (Gamma := Gamma)
  exact
    (completeDVF_valuationSubring_quotientInverseLimitEquiv F).trans
      (adicQuotientInverseLimitEquivPositive F.maximalIdeal)

theorem completeValuedField_valuationSubringEquivPositiveQuotientInverseLimit_apply
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K]
    (x : (Valued.v : Valuation K Gamma).valuationSubring) (n : ℕ) :
    adicPositiveQuotientInverseLimit_eval
        (IsLocalRing.maximalIdeal
          (Valued.v : Valuation K Gamma).valuationSubring) n
        (completeValuedField_valuationSubringEquivPositiveQuotientInverseLimit
          (K := K) (Gamma := Gamma) x) =
      Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal
          (Valued.v : Valuation K Gamma).valuationSubring) ^ (n + 1)) x := by
  let val := (Valued.v : Valuation K Gamma)
  let O := val.valuationSubring
  let m := IsLocalRing.maximalIdeal O
  let : IsAdicComplete m O :=
    rankOneDiscreteValuationSubring_isAdicComplete
      (K := K) (Gamma := Gamma)
  change
    adicPositiveQuotientInverseLimit_eval m n
        (adicPositiveQuotientInverseLimitEquiv m x) =
      Ideal.Quotient.mk (m ^ (n + 1)) x
  exact adicPositiveQuotientInverseLimitEquiv_apply m x n

def completeValuedField_valuationSubringPositiveQuotientInverseLimitHomeomorph
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K] :
    let val := (Valued.v : Valuation K Gamma)
    let O := val.valuationSubring
    let m := IsLocalRing.maximalIdeal O
    O ≃ₜ adicPositiveQuotientInverseLimit m := by
  dsimp only
  let val := (Valued.v : Valuation K Gamma)
  let O := val.valuationSubring
  let m := IsLocalRing.maximalIdeal O
  letI : IsAdicComplete m O :=
    rankOneDiscreteValuationSubring_isAdicComplete
      (K := K) (Gamma := Gamma)
  have hadic : IsAdic m :=
    rankOneDiscreteValuationSubring_isAdic
      (K := K) (Gamma := Gamma)
  let hAdic := adicPositiveQuotientInverseLimitHomeomorph m
  let hNative := hadic.symm ▸ hAdic
  exact
    (WithTopology.homeomorph
      (α := O)
      (topology := (inferInstance : TopologicalSpace O))).symm.trans hNative

theorem completeValuedField_uniformizer_irreducible
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K]
    {pi : (Valued.v : Valuation K Gamma).valuationSubring}
    (hpi : (Valued.v : Valuation K Gamma).IsUniformizer (pi : K)) :
    Irreducible pi := by
  let val := (Valued.v : Valuation K Gamma)
  let F : ValuationTheory.DiscreteValuationField.DVF.{u, v} K :=
    { ValueGroup := Gamma
      valuation := val }
  let : IsDiscreteValuationRing val.valuationSubring :=
    rankOneDiscreteValuationSubring_isDiscreteValuationRing
      (K := K) (Gamma := Gamma)
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer pi).2
    (F.maximalIdeal_eq_span_uniformizer hpi)

theorem completeValuedField_uniformizerPowerIdeal_one_eq_maximalIdeal
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K]
    {pi : (Valued.v : Valuation K Gamma).valuationSubring}
    (hpi : (Valued.v : Valuation K Gamma).IsUniformizer (pi : K)) :
    uniformizerPowerIdeal pi 1 =
      IsLocalRing.maximalIdeal
        (Valued.v : Valuation K Gamma).valuationSubring := by
  let val := (Valued.v : Valuation K Gamma)
  let F : ValuationTheory.DiscreteValuationField.DVF.{u, v} K :=
    { ValueGroup := Gamma
      valuation := val }
  rw [uniformizerPowerIdeal, pow_one]
  change Ideal.span {pi} =
    IsLocalRing.maximalIdeal
      (Valued.v : Valuation K Gamma).valuationSubring
  have h := F.maximalIdeal_eq_span_uniformizer hpi
  change IsLocalRing.maximalIdeal
      (Valued.v : Valuation K Gamma).valuationSubring =
    Ideal.span {pi} at h
  exact h.symm

theorem completeValuedField_uniformizerIdeal_isAdicComplete
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K]
    {pi : (Valued.v : Valuation K Gamma).valuationSubring}
    (hpi : (Valued.v : Valuation K Gamma).IsUniformizer (pi : K)) :
    IsAdicComplete (uniformizerPowerIdeal pi 1)
      (Valued.v : Valuation K Gamma).valuationSubring := by
  rw [completeValuedField_uniformizerPowerIdeal_one_eq_maximalIdeal hpi]
  exact rankOneDiscreteValuationSubring_isAdicComplete
    (K := K) (Gamma := Gamma)

theorem completeValuedField_uniformizerIdeal_isAdic
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K]
    {pi : (Valued.v : Valuation K Gamma).valuationSubring}
    (hpi : (Valued.v : Valuation K Gamma).IsUniformizer (pi : K)) :
    IsAdic (uniformizerPowerIdeal pi 1) := by
  rw [completeValuedField_uniformizerPowerIdeal_one_eq_maximalIdeal hpi]
  exact rankOneDiscreteValuationSubring_isAdic
    (K := K) (Gamma := Gamma)

def completeValuedField_unitsEquivHigherUnitQuotientInverseLimit
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K]
    {pi : (Valued.v : Valuation K Gamma).valuationSubring}
    (hpi : (Valued.v : Valuation K Gamma).IsUniformizer (pi : K)) :
    (Valued.v : Valuation K Gamma).valuationSubringˣ ≃*
      dvrHigherUnitQuotientInverseLimit pi := by
  let O := (Valued.v : Valuation K Gamma).valuationSubring
  letI : IsDiscreteValuationRing O :=
    rankOneDiscreteValuationSubring_isDiscreteValuationRing
      (K := K) (Gamma := Gamma)
  letI : IsAdicComplete (uniformizerPowerIdeal pi 1) O :=
    completeValuedField_uniformizerIdeal_isAdicComplete hpi
  exact dvrUnitsEquivHigherUnitQuotientInverseLimit
    (completeValuedField_uniformizer_irreducible hpi)

theorem completeValuedField_unitsEquivHigherUnitQuotientInverseLimit_apply
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K]
    {pi : (Valued.v : Valuation K Gamma).valuationSubring}
    (hpi : (Valued.v : Valuation K Gamma).IsUniformizer (pi : K))
    (u : (Valued.v : Valuation K Gamma).valuationSubringˣ) (n : ℕ) :
    dvrHigherUnitQuotientInverseLimit_eval pi n
      (completeValuedField_unitsEquivHigherUnitQuotientInverseLimit
        hpi u) = QuotientGroup.mk u := by
  let O := (Valued.v : Valuation K Gamma).valuationSubring
  let : IsDiscreteValuationRing O :=
    rankOneDiscreteValuationSubring_isDiscreteValuationRing
      (K := K) (Gamma := Gamma)
  let : IsAdicComplete (uniformizerPowerIdeal pi 1) O :=
    completeValuedField_uniformizerIdeal_isAdicComplete hpi
  exact dvrUnitsEquivHigherUnitQuotientInverseLimit_apply
    (completeValuedField_uniformizer_irreducible hpi) u n

def completeValuedField_unitsHigherUnitQuotientInverseLimitHomeomorph
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K]
    {pi : (Valued.v : Valuation K Gamma).valuationSubring}
    (hpi : (Valued.v : Valuation K Gamma).IsUniformizer (pi : K)) :
    let O := (Valued.v : Valuation K Gamma).valuationSubring
    Oˣ ≃ₜ dvrHigherUnitQuotientInverseLimit pi := by
  dsimp only
  let O := (Valued.v : Valuation K Gamma).valuationSubring
  letI : IsDiscreteValuationRing O :=
    rankOneDiscreteValuationSubring_isDiscreteValuationRing
      (K := K) (Gamma := Gamma)
  letI : IsAdicComplete (uniformizerPowerIdeal pi 1) O :=
    completeValuedField_uniformizerIdeal_isAdicComplete hpi
  have hadic : IsAdic (uniformizerPowerIdeal pi 1) :=
    completeValuedField_uniformizerIdeal_isAdic hpi
  let hirr := completeValuedField_uniformizer_irreducible hpi
  let hAdic :
      WithTopology Oˣ
          (adicUnitsTopology (uniformizerPowerIdeal pi 1)) ≃ₜ
        dvrHigherUnitQuotientInverseLimit pi :=
    unitsEquivHigherUnitQuotientInverseLimitHomeomorph hirr
  have hUnitsTopology :
      (inferInstance : TopologicalSpace Oˣ) =
        adicUnitsTopology (uniformizerPowerIdeal pi 1) := by
    unfold adicUnitsTopology
    rw [← hadic]
  let hNative :
      WithTopology Oˣ
          (inferInstance : TopologicalSpace Oˣ) ≃ₜ
        dvrHigherUnitQuotientInverseLimit pi :=
    hUnitsTopology.symm ▸ hAdic
  exact
    (WithTopology.homeomorph
      (α := Oˣ)
      (topology := (inferInstance : TopologicalSpace Oˣ))).symm.trans hNative

end Valuations
end LubinTate
end
end

