import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book027Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book028Valuation

-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaIntegralClosure
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open scoped Polynomial

theorem normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    {x : L} (hx : finiteExtensionNormFormulaValue v x ≤ 1) :
    IsIntegral
      (absoluteValueValuationSubring v hnonarch) x := by
  let V := absoluteValueValuationSubring v hnonarch
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hconst : v ((minpoly K x).coeff 0) ≤ 1 :=
    (normFormula_finiteExtensionNormFormulaValue_le_one_iff_minpoly_coeff_zero_le_one
      v x).1 hx
  have hcoeff : ∀ i : ℕ, v ((minpoly K x).coeff i) ≤ 1 :=
    normFormula_monic_coeff_abs_le_one_of_const_abs_le_one_of_henselFactorization
      v hnonarch hv (minpoly.irreducible hxint) (minpoly.monic hxint) hconst
  rcases
      exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
        v hnonarch (minpoly K x) hcoeff with
    ⟨F, hFmap, hFdegree, _hcoeff⟩
  have hφinj : Function.Injective (algebraMap V K) := by
    intro a b hab
    exact Subtype.ext hab
  have hFmonic : F.Monic := by
    apply Polynomial.monic_of_injective hφinj
    rw [hFmap]
    exact minpoly.monic hxint
  have hFdegree_ne : F.natDegree ≠ 0 := by
    rw [hFdegree]
    exact Nat.ne_of_gt (minpoly.natDegree_pos hxint)
  have hroot : (Polynomial.aeval x) F = 0 := by
    have hmaproot :
        (Polynomial.aeval x) (F.map (algebraMap V K)) = 0 := by
      rw [hFmap]
      exact minpoly.aeval K x
    rwa [Polynomial.aeval_map_algebraMap K x F] at hmaproot
  exact IsIntegral.of_aeval_monic hFmonic hFdegree_ne (by
    rw [hroot]
    exact isIntegral_zero)

theorem normFormula_finite_integralClosure_mem_or_inv_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : L) :
    x ∈ (integralClosure
        (absoluteValueValuationSubring v hnonarch) L).toSubring ∨
      x⁻¹ ∈ (integralClosure
        (absoluteValueValuationSubring v hnonarch) L).toSubring := by
  by_cases hx : finiteExtensionNormFormulaValue v x ≤ 1
  · left
    exact
      normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv hx
  · right
    have hx_gt : 1 < finiteExtensionNormFormulaValue v x :=
      lt_of_not_ge hx
    have hx_pos : 0 < finiteExtensionNormFormulaValue v x :=
      zero_lt_one.trans hx_gt
    have hinv : finiteExtensionNormFormulaValue v x⁻¹ ≤ 1 := by
      rw [normFormula_finiteExtensionNormFormulaValue_inv]
      exact (inv_le_one₀ hx_pos).2 hx_gt.le
    exact
      normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv hinv

theorem normFormula_algebraic_integralClosure_mem_or_inv_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : L) :
    x ∈ (integralClosure
        (absoluteValueValuationSubring v hnonarch) L).toSubring ∨
      x⁻¹ ∈ (integralClosure
        (absoluteValueValuationSubring v hnonarch) L).toSubring := by
  let V := absoluteValueValuationSubring v hnonarch
  let E := IntermediateField.adjoin K ({x} : Set L)
  let xE : E :=
    ⟨x, IntermediateField.subset_adjoin K ({x} : Set L)
      (Set.mem_singleton x)⟩
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional hxint
  have hfinite :=
    normFormula_finite_integralClosure_mem_or_inv_of_henselFactorization
      (K := K) (L := E) v hnonarch hv xE
  rcases hfinite with hxE | hxEinv
  · left
    have hxEint : IsIntegral V xE := hxE
    have hmap := hxEint.map
      ((IntermediateField.val E).restrictScalars V)
    have hxintV : IsIntegral V x := by
      simpa [E, xE] using hmap
    exact (mem_integralClosure_iff (R := V) (A := L)).2 hxintV
  · right
    have hxEinvint : IsIntegral V xE⁻¹ := hxEinv
    have hmap := hxEinvint.map
      ((IntermediateField.val E).restrictScalars V)
    have hxinvintV : IsIntegral V x⁻¹ := by
      simpa [E, xE] using hmap
    exact (mem_integralClosure_iff (R := V) (A := L)).2 hxinvintV

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaAbsoluteValue
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

theorem normFormula_finiteExtensionNormFormulaValue_add_le_one_of_le_one_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    {x y : L}
    (hx : finiteExtensionNormFormulaValue v x ≤ 1)
    (hy : finiteExtensionNormFormulaValue v y ≤ 1) :
    finiteExtensionNormFormulaValue v (x + y) ≤ 1 := by
  exact normFormula_finiteExtensionNormFormulaValue_le_one_of_isIntegral
    v hnonarch
    (IsIntegral.add
      (normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv hx)
      (normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv hy))

theorem normFormula_finiteExtensionNormFormulaValue_strong_triangle_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x y : L) :
    finiteExtensionNormFormulaValue v (x + y) ≤
      max (finiteExtensionNormFormulaValue v x)
        (finiteExtensionNormFormulaValue v y) := by
  have hle_left :
      ∀ {x y : L},
        finiteExtensionNormFormulaValue v y ≤
          finiteExtensionNormFormulaValue v x →
        finiteExtensionNormFormulaValue v (x + y) ≤
          finiteExtensionNormFormulaValue v x := by
    intro x y hyx
    by_cases hx0 : x = 0
    · rw [hx0, zero_add]
      simpa [hx0,
        (normFormula_finiteExtensionNormFormulaValue_eq_zero_iff v
          (0 : L)).2 rfl] using hyx
    · have hxne :
          finiteExtensionNormFormulaValue v x ≠ 0 := by
        intro hxzero
        exact hx0
          ((normFormula_finiteExtensionNormFormulaValue_eq_zero_iff v x).1
            hxzero)
      have hxpos : 0 < finiteExtensionNormFormulaValue v x :=
        lt_of_le_of_ne
          (finiteExtensionNormFormulaValue_nonneg v x)
          (fun h => hxne h.symm)
      have hone :
          finiteExtensionNormFormulaValue v (1 : L) ≤ 1 := by
        rw [← (show algebraMap K L (1 : K) = (1 : L) by simp),
          normFormula_finiteExtensionNormFormulaValue_algebraMap]
        simp
      have hydiv :
          finiteExtensionNormFormulaValue v (y / x) ≤ 1 := by
        rw [normFormula_finiteExtensionNormFormulaValue_div]
        exact (div_le_one hxpos).2 hyx
      have hadd :
          finiteExtensionNormFormulaValue v (1 + y / x) ≤ 1 :=
        normFormula_finiteExtensionNormFormulaValue_add_le_one_of_le_one_of_henselFactorization
          v hnonarch hv hone hydiv
      have hdecomp : x + y = x * (1 + y / x) := by
        rw [mul_add, mul_one, mul_div_cancel₀ y hx0]
      calc
        finiteExtensionNormFormulaValue v (x + y)
            = finiteExtensionNormFormulaValue v (x * (1 + y / x)) := by
              rw [hdecomp]
        _ = finiteExtensionNormFormulaValue v x *
              finiteExtensionNormFormulaValue v (1 + y / x) := by
              rw [normFormula_finiteExtensionNormFormulaValue_mul]
        _ ≤ finiteExtensionNormFormulaValue v x * 1 :=
              mul_le_mul_of_nonneg_left hadd
                (finiteExtensionNormFormulaValue_nonneg v x)
        _ = finiteExtensionNormFormulaValue v x := by simp
  rcases le_total (finiteExtensionNormFormulaValue v y)
      (finiteExtensionNormFormulaValue v x) with hyx | hxy
  · exact (hle_left hyx).trans
      (le_max_left (finiteExtensionNormFormulaValue v x)
        (finiteExtensionNormFormulaValue v y))
  · have hyx_add :
        finiteExtensionNormFormulaValue v (y + x) ≤
          finiteExtensionNormFormulaValue v y :=
      hle_left hxy
    calc
      finiteExtensionNormFormulaValue v (x + y)
          = finiteExtensionNormFormulaValue v (y + x) := by rw [add_comm]
      _ ≤ finiteExtensionNormFormulaValue v y := hyx_add
      _ ≤ max (finiteExtensionNormFormulaValue v x)
            (finiteExtensionNormFormulaValue v y) :=
          le_max_right _ _

noncomputable def normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch)) :
    AbsoluteValue L ℝ := by
  refine
    { toFun :=
        finiteExtensionNormFormulaValue v
      map_mul' := ?proofMapmul, nonneg' := ?proofNonneg, eq_zero' := ?proofEqzero, add_le' := ?proofAddle }
  case proofMapmul =>
    intro x y
    exact normFormula_finiteExtensionNormFormulaValue_mul v x y
  case proofNonneg =>
    intro x
    exact finiteExtensionNormFormulaValue_nonneg v x
  case proofEqzero =>
    intro x
    exact normFormula_finiteExtensionNormFormulaValue_eq_zero_iff v x
  case proofAddle =>
    intro x y
    have hstrong :=
      normFormula_finiteExtensionNormFormulaValue_strong_triangle_of_henselFactorization
        v hnonarch hv x y
    have hx_nonneg : 0 ≤ finiteExtensionNormFormulaValue v x :=
      finiteExtensionNormFormulaValue_nonneg v x
    have hy_nonneg : 0 ≤ finiteExtensionNormFormulaValue v y :=
      finiteExtensionNormFormulaValue_nonneg v y
    exact hstrong.trans
      (max_le
        (le_add_of_nonneg_right hy_nonneg)
        (le_add_of_nonneg_left hx_nonneg))

theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : L) :
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv x =
      finiteExtensionNormFormulaValue v x :=
  rfl

theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_extends_base
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : K) :
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv (algebraMap K L x) = v x :=
  normFormula_finiteExtensionNormFormulaValue_algebraMap v x

theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch)) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv) := by
  refine LubinTate.Valuations.nonarchimedean_of_strong_triangle
    (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
      (K := K) (L := L) v hnonarch hv) ?_
  intro x y
  exact
    normFormula_finiteExtensionNormFormulaValue_strong_triangle_of_henselFactorization
      v hnonarch hv x y

theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_mem_valuationSubring_iff_isIntegral
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : L) :
    x ∈ absoluteValueValuationSubring
        (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
          (K := K) (L := L) v hnonarch hv)
        (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
          (K := K) (L := L) v hnonarch hv) ↔
      IsIntegral
        (absoluteValueValuationSubring v hnonarch) x := by
  rw [mem_absoluteValueValuationSubring_iff,
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_apply]
  constructor
  · exact
      normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv
  · exact normFormula_finiteExtensionNormFormulaValue_le_one_of_isIntegral
      v hnonarch

theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_valuationSubring_eq_integralClosure
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch)) :
    (absoluteValueValuationSubring
        (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
          (K := K) (L := L) v hnonarch hv)
        (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
          (K := K) (L := L) v hnonarch hv)).toSubring =
      (integralClosure
        (R := absoluteValueValuationSubring
          v hnonarch) L).toSubring := by
  ext x
  exact
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_mem_valuationSubring_iff_isIntegral
      (K := K) (L := L) v hnonarch hv x

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaExtension
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselianValuation_iff_henselFactorization
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
        (absoluteValueValuationSubring
          v hnonarch).valuation ↔
      ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
        (absoluteValueValuationSubring v hnonarch) := by
  simp only [ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization,
    ValuationSubring.valuationSubring_valuation]

theorem normFormula_algebraic_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation) :
    let V := absoluteValueValuationSubring v hnonarch
    ∃! W : ValuationSubring L,
      V.valuation.HasExtension W.valuation ∧
        W.toSubring = (integralClosure V L).toSubring := by
  let V := absoluteValueValuationSubring v hnonarch
  have hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty V :=
    (henselianValuation_iff_henselFactorization v hnonarch).1 hhens
  have hvalV :
      ∀ z : L,
        z ∈ (integralClosure V L).toSubring ∨
          z⁻¹ ∈ (integralClosure V L).toSubring :=
    normFormula_algebraic_integralClosure_mem_or_inv_of_henselFactorization
      v hnonarch hv
  have hval :
      ∀ z : L,
        z ∈ (integralClosure V.valuation.valuationSubring L).toSubring ∨
          z⁻¹ ∈
            (integralClosure V.valuation.valuationSubring L).toSubring := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact hvalV
  let B : ValuationSubring L :=
    ValuationTheory.DiscreteValuationField.Valuation.integralClosureValuationSubringOfMemOrInv
      (L := L) V.valuation hval
  have hBext : V.valuation.HasExtension B.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) V.valuation hval
  have hBclosure : B.toSubring = (integralClosure V L).toSubring := by
    change
      (integralClosure V.valuation.valuationSubring L).toSubring =
        (integralClosure V L).toSubring
    rw [ValuationSubring.valuationSubring_valuation]
  refine ⟨B, ⟨hBext, hBclosure⟩, ?_⟩
  intro W hW
  let : V.valuation.HasExtension W.valuation := hW.1
  simpa only [ValuationSubring.valuationSubring_valuation] using
    DiscreteValuationField.Valuation.normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
      (K := K) (L := L) V hval W.valuation

theorem absoluteValueValuation_hasExtension_of_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w)
    (hext : ∀ a : K, w (algebraMap K L a) = v a) :
    let V := absoluteValueValuationSubring v hv
    let W := absoluteValueValuationSubring w hw
    V.valuation.HasExtension W.valuation := by
  let V := absoluteValueValuationSubring v hv
  let W := absoluteValueValuationSubring w hw
  apply Valuation.HasExtension.ofComapInteger
  rw [ValuationSubring.integer_valuation, ValuationSubring.integer_valuation]
  have hcomap :=
    comap_absoluteValueUnitBallSubring_eq_of_extends
      v w hv hw hext
  ext x
  change algebraMap K L x ∈ absoluteValueUnitBallSubring w hw ↔
    x ∈ absoluteValueUnitBallSubring v hv
  constructor
  · intro hx
    have hx' : x ∈ Subring.comap (algebraMap K L)
        (absoluteValueUnitBallSubring w hw) := hx
    rw [hcomap] at hx'
    exact hx'
  · intro hx
    have hx' : x ∈ Subring.comap (algebraMap K L)
        (absoluteValueUnitBallSubring w hw) := by
      rw [hcomap]
      exact hx
    exact hx'

theorem normFormula_finite_normFormulaAbsoluteValue_eq_of_valuationSubring_eq_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (w : AbsoluteValue L ℝ) (hwnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue w)
    (hw_ext : ∀ a : K, w (algebraMap K L a) = v a)
    (hsub :
      absoluteValueValuationSubring w hwnonarch =
        absoluteValueValuationSubring
          (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
            (K := K) (L := L) v hnonarch hv)
          (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
            (K := K) (L := L) v hnonarch hv)) :
    w =
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv := by
  ext x
  let rAbs :=
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
      (K := K) (L := L) v hnonarch hv
  let hrnonarch :=
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
      (K := K) (L := L) v hnonarch hv
  by_cases hx : x = 0
  · simp [hx]
  · let n := Module.finrank K L
    have hn_pos : 0 < n := Module.finrank_pos (R := K) (M := L)
    have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
    have hnorm_ne : Algebra.norm K x ≠ 0 :=
      (Algebra.norm_ne_zero_iff).2 hx
    have hbase_norm_ne : algebraMap K L (Algebra.norm K x) ≠ 0 :=
      (map_ne_zero (algebraMap K L)).2 hnorm_ne
    have hxpow_ne : x ^ n ≠ 0 := pow_ne_zero n hx
    let z := x ^ n / algebraMap K L (Algebra.norm K x)
    have hz_ne : z ≠ 0 := by
      dsimp [z]
      exact div_ne_zero hxpow_ne hbase_norm_ne
    have hvnorm_ne : v (Algebra.norm K x) ≠ 0 := by
      intro hzero
      exact hnorm_ne ((v.eq_zero).1 hzero)
    have hr_pow : rAbs x ^ n = v (Algebra.norm K x) := by
      simp [rAbs,
        normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_apply,
        normFormula_finiteExtensionNormFormulaValue_pow_finrank_eq_norm,
        n]
    have hrz : rAbs z = 1 := by
      dsimp [z]
      rw [map_div₀, AbsoluteValue.map_pow]
      rw [hr_pow]
      rw [show rAbs (algebraMap K L (Algebra.norm K x)) =
          v (Algebra.norm K x) from by
        simpa [rAbs] using
          normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_extends_base
            (K := K) (L := L) v hnonarch hv (Algebra.norm K x)]
      exact div_self hvnorm_ne
    have hrzinv : rAbs z⁻¹ = 1 := by
      rw [map_inv₀, hrz]
      simp
    have hzR :
        z ∈ absoluteValueValuationSubring
          rAbs hrnonarch := by
      rw [mem_absoluteValueValuationSubring_iff]
      exact le_of_eq hrz
    have hzinvR :
        z⁻¹ ∈ absoluteValueValuationSubring
          rAbs hrnonarch := by
      rw [mem_absoluteValueValuationSubring_iff]
      exact le_of_eq hrzinv
    have hzW :
        z ∈ absoluteValueValuationSubring
          w hwnonarch := by
      simpa [rAbs, hrnonarch, hsub] using hzR
    have hzinvW :
        z⁻¹ ∈ absoluteValueValuationSubring
          w hwnonarch := by
      simpa [rAbs, hrnonarch, hsub] using hzinvR
    have hwz_le : w z ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        w hwnonarch z).1 hzW
    have hwzinv_le : w z⁻¹ ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        w hwnonarch z⁻¹).1 hzinvW
    have hwz_pos : 0 < w z := by
      exact lt_of_le_of_ne (w.nonneg z) (by
        intro hzero
        exact hz_ne ((w.eq_zero).1 hzero.symm))
    have hwz_ge : 1 ≤ w z := by
      have hwinv : (w z)⁻¹ ≤ 1 := by
        simpa [map_inv₀] using hwzinv_le
      exact (inv_le_one₀ hwz_pos).1 hwinv
    have hwz_eq : w z = 1 := le_antisymm hwz_le hwz_ge
    have hwz_value :
        w z = w x ^ n / v (Algebra.norm K x) := by
      dsimp [z]
      rw [map_div₀, AbsoluteValue.map_pow, hw_ext]
    have hw_pow : w x ^ n = v (Algebra.norm K x) :=
      (div_eq_one_iff_eq hvnorm_ne).1 (hwz_value ▸ hwz_eq)
    have hpow_eq : w x ^ n = rAbs x ^ n :=
      hw_pow.trans hr_pow.symm
    exact (pow_left_inj₀ (w.nonneg x) (rAbs.nonneg x) hn_ne).1 hpow_eq

theorem normFormula_finite_extension_norm_formula
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation) :
    let hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
        (absoluteValueValuationSubring v hnonarch) :=
      (henselianValuation_iff_henselFactorization v hnonarch).1 hhens
    let extended :=
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv
    LubinTate.Valuations.NonarchimedeanAbsoluteValue extended ∧
      (∀ a : K, extended (algebraMap K L a) = v a) ∧
        (∀ x : L, extended x =
          v (Algebra.norm K x) ^ (1 / (Module.finrank K L : ℝ))) ∧
          ∀ w : AbsoluteValue L ℝ,
            LubinTate.Valuations.NonarchimedeanAbsoluteValue w →
              (∀ a : K, w (algebraMap K L a) = v a) →
                w = extended := by
  let V := absoluteValueValuationSubring v hnonarch
  let hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty V :=
    (henselianValuation_iff_henselFactorization v hnonarch).1 hhens
  let extended :=
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
      (K := K) (L := L) v hnonarch hv
  let hextendedNonarch :=
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
      (K := K) (L := L) v hnonarch hv
  refine ⟨hextendedNonarch, ?_, ?_, ?_⟩
  · exact
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_extends_base
        (K := K) (L := L) v hnonarch hv
  · intro x
    exact
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_apply
        (K := K) (L := L) v hnonarch hv x
  · intro w hwnonarch hw_ext
    let W := absoluteValueValuationSubring w hwnonarch
    let R := absoluteValueValuationSubring
      extended hextendedNonarch
    let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have hvalV :
        ∀ z : L,
          z ∈ (integralClosure V L).toSubring ∨
            z⁻¹ ∈ (integralClosure V L).toSubring :=
      normFormula_algebraic_integralClosure_mem_or_inv_of_henselFactorization
        v hnonarch hv
    have hval :
        ∀ z : L,
          z ∈ (integralClosure V.valuation.valuationSubring L).toSubring ∨
            z⁻¹ ∈
              (integralClosure V.valuation.valuationSubring L).toSubring := by
      rw [ValuationSubring.valuationSubring_valuation]
      exact hvalV
    let : V.valuation.HasExtension W.valuation :=
      absoluteValueValuation_hasExtension_of_extends
        v w hnonarch hwnonarch hw_ext
    have hW :=
      DiscreteValuationField.Valuation.normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
        (K := K) (L := L) V hval W.valuation
    have hextendedBase : ∀ a : K, extended (algebraMap K L a) = v a :=
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_extends_base
        (K := K) (L := L) v hnonarch hv
    let : V.valuation.HasExtension R.valuation :=
      absoluteValueValuation_hasExtension_of_extends
        v extended hnonarch hextendedNonarch hextendedBase
    have hR :=
      DiscreteValuationField.Valuation.normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
        (K := K) (L := L) V hval R.valuation
    have hsub : W = R := by
      simpa only [ValuationSubring.valuationSubring_valuation] using
        hW.trans hR.symm
    exact
      normFormula_finite_normFormulaAbsoluteValue_eq_of_valuationSubring_eq_of_henselFactorization
        (K := K) (L := L) v hnonarch hv w hwnonarch hw_ext
        (by simpa [W, R, extended, hextendedNonarch] using hsub)

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.Core
section
noncomputable section

namespace AbsoluteValue

private abbrev algebraicExtension_standardRealAbsoluteValue : AbsoluteValue ℝ ℝ :=
  NormedField.toAbsoluteValue ℝ

private abbrev algebraicExtension_standardComplexAbsoluteValue : AbsoluteValue ℂ ℝ :=
  NormedField.toAbsoluteValue ℂ

noncomputable def rpow
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) : AbsoluteValue F ℝ := by
  refine
    { toFun :=
        fun x => v x ^ s
      map_mul' := ?proofMapmul, nonneg' := ?proofNonneg, eq_zero' := ?proofEqzero, add_le' := ?proofAddle }
  case proofMapmul =>
    intro x y
    rw [v.map_mul, Real.mul_rpow (v.nonneg x) (v.nonneg y)]
  case proofNonneg =>
    intro x
    exact Real.rpow_nonneg (v.nonneg x) s
  case proofEqzero =>
    intro x
    rw [Real.rpow_eq_zero (v.nonneg x) hs0.ne']
    exact v.eq_zero
  case proofAddle =>
    intro x y
    calc
      v (x + y) ^ s ≤ (v x + v y) ^ s :=
        Real.rpow_le_rpow (v.nonneg _) (v.add_le x y) hs0.le
      _ ≤ v x ^ s + v y ^ s :=
        Real.rpow_add_le_add_rpow (v.nonneg x) (v.nonneg y) hs0.le hs1

@[simp]
theorem rpow_apply
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (x : F) :
    rpow v s hs0 hs1 x = v x ^ s :=
  rfl

noncomputable def nonarchimedeanRpow
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean (v : F → ℝ))
    (s : ℝ) (hs : 0 < s) : AbsoluteValue F ℝ := by
  refine
    { toFun :=
        fun x => v x ^ s
      map_mul' := ?proofMapmul, nonneg' := ?proofNonneg, eq_zero' := ?proofEqzero, add_le' := ?proofAddle }
  case proofMapmul =>
    intro x y
    rw [v.map_mul, Real.mul_rpow (v.nonneg x) (v.nonneg y)]
  case proofNonneg =>
    intro x
    exact Real.rpow_nonneg (v.nonneg x) s
  case proofEqzero =>
    intro x
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  case proofAddle =>
    intro x y
    rcases le_total (v x) (v y) with hxy | hyx
    · calc
        v (x + y) ^ s ≤ v y ^ s := by
          apply Real.rpow_le_rpow (v.nonneg _)
          · simpa [max_eq_right hxy] using hv x y
          · exact hs.le
        _ ≤ v x ^ s + v y ^ s :=
          le_add_of_nonneg_left (Real.rpow_nonneg (v.nonneg x) s)
    · calc
        v (x + y) ^ s ≤ v x ^ s := by
          apply Real.rpow_le_rpow (v.nonneg _)
          · simpa [max_eq_left hyx] using hv x y
          · exact hs.le
        _ ≤ v x ^ s + v y ^ s :=
          le_add_of_nonneg_right (Real.rpow_nonneg (v.nonneg y) s)

@[simp]
theorem nonarchimedeanRpow_apply
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean (v : F → ℝ))
    (s : ℝ) (hs : 0 < s) (x : F) :
    nonarchimedeanRpow v hv s hs x = v x ^ s :=
  rfl

theorem isEquiv_nonarchimedeanRpow
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean (v : F → ℝ))
    (s : ℝ) (hs : 0 < s) :
    v.IsEquiv (nonarchimedeanRpow v hv s hs) := by
  rw [AbsoluteValue.isEquiv_iff_exists_rpow_eq]
  exact ⟨s, hs, rfl⟩

private theorem algebraicExtension_standardComplexAbsoluteValue_extends_standardReal
    (x : ℝ) :
    algebraicExtension_standardComplexAbsoluteValue (algebraMap ℝ ℂ x) =
      algebraicExtension_standardRealAbsoluteValue x := by
  change ‖(algebraMap ℝ ℂ x)‖ = ‖x‖
  simp

noncomputable def compAlgEquiv
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ) : AbsoluteValue L ℝ :=
  w.comp (f := e.toRingHom) e.injective

@[simp]
theorem compAlgEquiv_apply
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ) (x : L) :
    compAlgEquiv e w x = w (e x) :=
  rfl

@[simp]
theorem compAlgEquiv_extends_apply
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ) (v : AbsoluteValue K ℝ)
    (hw : ∀ x : K, w (algebraMap K E x) = v x)
    (x : K) :
    compAlgEquiv e w (algebraMap K L x) =
      v x := by
  change w (e (algebraMap K L x)) = v x
  rw [AlgEquiv.commutes, hw]

theorem compAlgEquiv_extends
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ) (v : AbsoluteValue K ℝ)
    (hw : Extends v w) :
    Extends v (compAlgEquiv e w) :=
  compAlgEquiv_extends_apply e w v hw

theorem compAlgEquiv_complete
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ)
    (hwcomplete : CompleteSpace (WithAbs w)) :
    CompleteSpace (WithAbs (compAlgEquiv e w)) := by
  let e' : WithAbs (compAlgEquiv e w) ≃ WithAbs w :=
    (WithAbs.congr (compAlgEquiv e w) w e.toRingEquiv).toEquiv
  have he' : Isometry e' := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    dsimp only [e']
    rw [WithAbs.ofAbs_sub, WithAbs.ofAbs_sub]
    change w (e x.ofAbs - e y.ofAbs) =
      w (e (x.ofAbs - y.ofAbs))
    exact congrArg w (map_sub e x.ofAbs y.ofAbs).symm
  exact (completeSpace_congr he'.isUniformEmbedding).2 hwcomplete

private theorem algebraicExtension_real_algEquiv_real_unique_rpow_extension
    {L : Type*} [Field L] [Algebra ℝ L] (e : L ≃ₐ[ℝ] ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ x : ℝ, w (algebraMap ℝ L x) =
      algebraicExtension_standardRealAbsoluteValue x ^ s) :
    w = rpow
      (compAlgEquiv
        e algebraicExtension_standardRealAbsoluteValue)
      s hs0 hs1 := by
  ext x
  have hx : x = algebraMap ℝ L (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℝ L (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx, hw]
  exact congrArg (fun t : ℝ => t ^ s)
    (compAlgEquiv_extends_apply e
      algebraicExtension_standardRealAbsoluteValue algebraicExtension_standardRealAbsoluteValue
      (fun x => rfl) (e x)).symm

private theorem algebraicExtension_real_algEquiv_complex_unique_rpow_extension
    {L : Type*} [Field L] [Algebra ℝ L] (e : L ≃ₐ[ℝ] ℂ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ x : ℝ, w (algebraMap ℝ L x) =
      algebraicExtension_standardRealAbsoluteValue x ^ s) :
    w = rpow
      (compAlgEquiv
        e algebraicExtension_standardComplexAbsoluteValue)
      s hs0 hs1 := by
  let e' : WithAbs w ≃ₐ[ℝ] ℂ :=
    (WithAbs.algEquiv ℝ w).trans e
  have hnorm :
      ∀ r : ℝ, ‖algebraMap ℝ (WithAbs w) r‖ = ‖r‖ ^ s := by
    intro r
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.algebraMap_right_apply]
    change w (algebraMap ℝ L r) =
      algebraicExtension_standardRealAbsoluteValue r ^ s
    exact hw r
  ext x
  let y : WithAbs w := WithAbs.toAbs w x
  change w x = ‖e x‖ ^ s
  calc
    w x = ‖y‖ := by
      simp [y, WithAbs.norm_eq_apply_ofAbs]
    _ = ‖e'.symm (e' y)‖ := by simp
    _ = ‖e' y‖ ^ s :=
      AlgEquiv.norm_symm_apply_eq_norm_rpow
        (F := WithAbs w) (s := s) hs0 hnorm e' (e' y)
    _ = ‖e x‖ ^ s := by simp [y, e']

private theorem algebraicExtension_complex_algEquiv_complex_unique_rpow_extension
    {L : Type*} [Field L] [Algebra ℂ L] (e : L ≃ₐ[ℂ] ℂ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ z : ℂ, w (algebraMap ℂ L z) =
      algebraicExtension_standardComplexAbsoluteValue z ^ s) :
    w = rpow
      (compAlgEquiv
        e algebraicExtension_standardComplexAbsoluteValue)
      s hs0 hs1 := by
  ext x
  have hx : x = algebraMap ℂ L (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℂ L (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx, hw]
  exact congrArg (fun t : ℝ => t ^ s)
    (compAlgEquiv_extends_apply e
      algebraicExtension_standardComplexAbsoluteValue algebraicExtension_standardComplexAbsoluteValue
      (fun z => rfl) (e x)).symm

structure UniqueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) where

  extension : AbsoluteValue L ℝ

  isExtension : Extends v extension

  unique :
    ∀ w : AbsoluteValue L ℝ,
      Extends v w → w = extension

private noncomputable def algebraicExtension_realRpow
    {L : Type*} [Field L] [Algebra ℝ L] [Algebra.IsAlgebraic ℝ L]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    UniqueExtension (K := ℝ) (L := L)
      (rpow
        algebraicExtension_standardRealAbsoluteValue s hs0 hs1) :=
  Classical.choice <| by
    rcases Real.nonempty_algEquiv_or L with hreal | hcomplex
    · rcases hreal with ⟨e⟩
      exact ⟨
        { extension :=
            rpow
              (compAlgEquiv
                e algebraicExtension_standardRealAbsoluteValue)
              s hs0 hs1
          isExtension := by
            intro x
            simp only [rpow_apply]
            rw [compAlgEquiv_extends_apply e
              algebraicExtension_standardRealAbsoluteValue
              algebraicExtension_standardRealAbsoluteValue (fun x => rfl) x]
          unique :=
            algebraicExtension_real_algEquiv_real_unique_rpow_extension
              e s hs0 hs1 }⟩
    · rcases hcomplex with ⟨e⟩
      exact ⟨
        { extension :=
            rpow
              (compAlgEquiv
                e algebraicExtension_standardComplexAbsoluteValue)
              s hs0 hs1
          isExtension := by
            intro x
            simp only [rpow_apply]
            rw [compAlgEquiv_extends_apply e
              algebraicExtension_standardComplexAbsoluteValue
              algebraicExtension_standardRealAbsoluteValue
              algebraicExtension_standardComplexAbsoluteValue_extends_standardReal x]
          unique :=
            algebraicExtension_real_algEquiv_complex_unique_rpow_extension
              e s hs0 hs1 }⟩

private noncomputable def algebraicExtension_complexRpow
    {L : Type*} [Field L] [Algebra ℂ L] [Algebra.IsAlgebraic ℂ L]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    UniqueExtension (K := ℂ) (L := L)
      (rpow
        algebraicExtension_standardComplexAbsoluteValue s hs0 hs1) := by
  letI : Algebra.IsIntegral ℂ L := Algebra.IsAlgebraic.isIntegral
  let e0 : ℂ ≃ₐ[ℂ] L :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ L)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L))
  let e : L ≃ₐ[ℂ] ℂ := e0.symm
  exact
    { extension :=
        rpow
          (compAlgEquiv
            e algebraicExtension_standardComplexAbsoluteValue)
          s hs0 hs1
      isExtension := by
        intro z
        simp only [rpow_apply]
        rw [compAlgEquiv_extends_apply e
          algebraicExtension_standardComplexAbsoluteValue
          algebraicExtension_standardComplexAbsoluteValue (fun z => rfl) z]
      unique :=
        algebraicExtension_complex_algEquiv_complex_unique_rpow_extension
          e s hs0 hs1 }

private theorem algebraicExtension_isAlgebraic_of_base_ringEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (σ : K ≃+* E) :
    letI : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
    letI : Algebra E L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    Algebra.IsAlgebraic E L := by
  let : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
  let : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  have : IsScalarTower E K L :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      simp [RingHom.algebraMap_toAlgebra])
  let e : K ≃ₐ[E] E := AlgEquiv.ofRingEquiv (f := σ) (by
    intro r
    simp [RingHom.algebraMap_toAlgebra])
  have : Algebra.IsAlgebraic E K := e.symm.isAlgebraic
  exact Algebra.IsAlgebraic.trans E K L

private noncomputable def algebraicExtension_baseRingEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    (σ : K ≃+* E) (vK : AbsoluteValue K ℝ) (vE : AbsoluteValue E ℝ)
    (hvσ : ∀ x : K, vE (σ x) = vK x)
    (R :
      letI : Algebra E L :=
        RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
      UniqueExtension (K := E) (L := L) vE) :
    UniqueExtension (K := K) (L := L) vK := by
  letI : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  exact
    { extension := R.extension
      isExtension := by
        intro x
        have hbase := R.isExtension (σ x)
        have hmap :
            algebraMap E L (σ x) = algebraMap K L x := by
          simp [RingHom.algebraMap_toAlgebra]
        calc
          R.extension (algebraMap K L x)
              = R.extension (algebraMap E L (σ x)) := by rw [hmap]
          _ = vE (σ x) := hbase
          _ = vK x := hvσ x
      unique := by
        intro w hw
        apply R.unique w
        intro z
        have hmap :
            algebraMap E L z = algebraMap K L (σ.symm z) := by
          simp [RingHom.algebraMap_toAlgebra]
        calc
          w (algebraMap E L z)
              = w (algebraMap K L (σ.symm z)) := by rw [hmap]
          _ = vK (σ.symm z) := hw (σ.symm z)
          _ = vE z := by
            simpa using (hvσ (σ.symm z)).symm }

noncomputable def algebraicExtension_archimedean
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (harch : ¬ IsNonarchimedean (v : K → ℝ)) :
    UniqueExtension (K := K) (L := L) v :=
  Classical.choice <| by
  classical
  let : CharZero K := AbsoluteValue.charZero_of_not_isNonarchimedean v harch
  rcases AbsoluteValue.ostrowski_of_complete v hcomplete harch with
    ⟨s, hs0, hs1, hbranch⟩
  rcases hbranch with hreal | hcomplex
  · rcases hreal with ⟨σ, hσ⟩
    let : Algebra ℝ K := RingHom.toAlgebra σ.symm.toRingHom
    let : Algebra ℝ L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    have : Algebra.IsAlgebraic ℝ L :=
      algebraicExtension_isAlgebraic_of_base_ringEquiv (K := K) (E := ℝ)
        (L := L) σ
    let R :=
      algebraicExtension_realRpow
        (L := L) s hs0 hs1
    exact ⟨
      algebraicExtension_baseRingEquiv
        (K := K) (E := ℝ) (L := L) σ v
        (rpow
          algebraicExtension_standardRealAbsoluteValue s hs0 hs1)
        (fun x => (hσ x).symm) R⟩
  · rcases hcomplex with ⟨σ, hσ⟩
    let : Algebra ℂ K := RingHom.toAlgebra σ.symm.toRingHom
    let : Algebra ℂ L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    have : Algebra.IsAlgebraic ℂ L :=
      algebraicExtension_isAlgebraic_of_base_ringEquiv (K := K) (E := ℂ)
        (L := L) σ
    let R :=
      algebraicExtension_complexRpow
        (L := L) s hs0 hs1
    exact ⟨
      algebraicExtension_baseRingEquiv
        (K := K) (E := ℂ) (L := L) σ v
        (rpow
          algebraicExtension_standardComplexAbsoluteValue s hs0 hs1)
        (fun x => (hσ x).symm) R⟩

noncomputable def algebraicExtension_nonarchimedean
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) :
    UniqueExtension (K := K) (L := L) v where
  extension :=
    spectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv
  isExtension :=
    spectralExtension_extends
      (K := K) (L := L) v hcomplete hnonarch hv
  unique :=
    eq_spectralExtension_of_extends
      (K := K) (L := L) v hcomplete hnonarch hv

noncomputable def uniqueAlgebraicExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hv : v.IsNontrivial) :
    UniqueExtension (K := K) (L := L) v := by
  by_cases hnonarch : IsNonarchimedean (v : K → ℝ)
  · exact algebraicExtension_nonarchimedean
      v hcomplete hnonarch hv
  · exact algebraicExtension_archimedean
      v hcomplete hnonarch

theorem existsUnique_extends_of_isAlgebraic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hv : v.IsNontrivial) :
    ∃! w : AbsoluteValue L ℝ, Extends v w := by
  let R := uniqueAlgebraicExtension (K := K) (L := L) v hcomplete hv
  exact ⟨R.extension, R.isExtension, fun w hw => R.unique w hw⟩

end AbsoluteValue

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.UniqueExtensionCoefficients
section
noncomputable section

open Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

def IsUniqueNonarchimedeanAbsoluteValueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ) : Prop :=
  LubinTate.Valuations.NonarchimedeanAbsoluteValue w ∧ AbsoluteValue.Extends v w ∧
    ∀ u : AbsoluteValue L ℝ,
      LubinTate.Valuations.NonarchimedeanAbsoluteValue u → AbsoluteValue.Extends v u → u = w

theorem uniqueNonarchimedeanAbsoluteValueExtension_map_algEquiv_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ}
    (huniq : IsUniqueNonarchimedeanAbsoluteValueExtension v w)
    (σ : L ≃ₐ[K] L) (x : L) :
    w (σ x) = w x := by
  let u : AbsoluteValue L ℝ := w.comp (f := σ.toRingHom) σ.injective
  have hu_nonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue u := by
    rcases huniq.1 with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro n
    change w (σ (n : L)) ≤ C
    simpa using hC n
  have hu_extends : AbsoluteValue.Extends v u := by
    intro a
    change w (σ (algebraMap K L a)) = v a
    rw [σ.commutes]
    exact huniq.2.1 a
  have hueq : u = w := huniq.2.2 u hu_nonarch hu_extends
  exact congrArg (fun z : AbsoluteValue L ℝ => z x) hueq

theorem uniqueNonarchimedeanAbsoluteValueExtension_eq_on_roots_of_irreducible
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ}
    (huniq : IsUniqueNonarchimedeanAbsoluteValueExtension v w)
    {p : Polynomial K} (hp : Irreducible p)
    {α β : L}
    (hα : α ∈ (p.map (algebraMap K L)).roots)
    (hβ : β ∈ (p.map (algebraMap K L)).roots) :
    w α = w β := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hmap0 : p.map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hp0
  have hαeval : (aeval α) p = 0 := by
    simpa [aeval_def] using (Polynomial.mem_roots hmap0).1 hα
  have hβeval : (aeval β) p = 0 := by
    simpa [aeval_def] using (Polynomial.mem_roots hmap0).1 hβ
  have hmin : minpoly K α = minpoly K β := by
    rw [← minpoly.eq_of_irreducible hp hαeval,
      ← minpoly.eq_of_irreducible hp hβeval]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hmin
  rw [← hσ]
  exact uniqueNonarchimedeanAbsoluteValueExtension_map_algEquiv_eq huniq σ β

theorem abs_coeff_prod_X_sub_C_le_pow_card
    {L : Type*} [Field L]
    (w : AbsoluteValue L ℝ) (hstrong : LubinTate.Valuations.StrongTriangle w)
    (B : ℝ) (hB : 1 ≤ B) (s : Multiset L)
    (hs : ∀ α ∈ s, w α ≤ B) (i : ℕ) :
    w (((s.map (fun α => X - C α)).prod).coeff i) ≤ B ^ s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
      cases i <;> simp [Polynomial.coeff_one]
  | @cons α s ih =>
      have hα : w α ≤ B := hs α (by simp)
      have hs' : ∀ β ∈ s, w β ≤ B := by
        intro β hβ
        exact hs β (by simp [hβ])
      have hB0 : 0 ≤ B := zero_le_one.trans hB
      have hpow_step : B ^ s.card ≤ B ^ (s.card + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg hB0 _) hB
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      cases i with
      | zero =>
          have hq := ih hs' 0
          calc
            w (((X - C α) * (s.map (fun β => X - C β)).prod).coeff 0) =
                w α * w (((s.map (fun β => X - C β)).prod).coeff 0) := by
              simp [Polynomial.coeff_zero_eq_eval_zero]
            _ ≤ B * B ^ s.card :=
              mul_le_mul hα hq (w.nonneg _) hB0
            _ = B ^ (s.card + 1) := by
              rw [pow_succ]
              ac_rfl
      | succ j =>
          rw [Polynomial.coeff_X_sub_C_mul]
          have hqj := ih hs' j
          have hqsucc := ih hs' (j + 1)
          have hterm :
              w (α * ((s.map (fun β => X - C β)).prod).coeff (j + 1)) ≤
                B ^ (s.card + 1) := by
            rw [w.map_mul]
            calc
              w α * w (((s.map (fun β => X - C β)).prod).coeff (j + 1)) ≤
                  B * B ^ s.card :=
                mul_le_mul hα hqsucc (w.nonneg _) hB0
              _ = B ^ (s.card + 1) := by
                rw [pow_succ]
                ac_rfl
          have hsum := hstrong
            (((s.map (fun β => X - C β)).prod).coeff j)
            (-α * ((s.map (fun β => X - C β)).prod).coeff (j + 1))
          calc
            w (((s.map (fun β => X - C β)).prod).coeff j -
                α * ((s.map (fun β => X - C β)).prod).coeff (j + 1)) ≤
                max
                  (w (((s.map (fun β => X - C β)).prod).coeff j))
                  (w (α * ((s.map (fun β => X - C β)).prod).coeff (j + 1))) := by
              simpa [sub_eq_add_neg] using hsum
            _ ≤ B ^ (s.card + 1) :=
              max_le (hqj.trans hpow_step) hterm

theorem abs_multiset_prod_eq_pow_card_of_eq
    {L : Type*} [Field L] (w : AbsoluteValue L ℝ)
    (t : ℝ) (s : Multiset L) (hs : ∀ α ∈ s, w α = t) :
    w s.prod = t ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons α s ih =>
      have hα : w α = t := hs α (by simp)
      have hs' : ∀ β ∈ s, w β = t := by
        intro β hβ
        exact hs β (by simp [hβ])
      simp only [Multiset.prod_cons, Multiset.card_cons, w.map_mul, hα, ih hs', pow_succ]
      ac_rfl

theorem uniqueExtensionCoefficients_coeff_abs_le_endpoint_max_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (f : Polynomial K) [IsSplittingField K L f]
    (huniq : IsUniqueNonarchimedeanAbsoluteValueExtension v w)
    (hirr : Irreducible f) :
    ∀ i : ℕ, v (f.coeff i) ≤ max (v (f.coeff 0)) (v f.leadingCoeff) := by
  let : Normal K L := Normal.of_isSplittingField f
  have hsplit : (f.map (algebraMap K L)).Splits :=
    IsSplittingField.splits L f
  have hmap0 : f.map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hirr.ne_zero
  have hroots_ne : (f.map (algebraMap K L)).roots ≠ 0 := by
    intro hz
    have hcard := hsplit.natDegree_eq_card_roots
    rw [hz] at hcard
    have hdeg : f.natDegree = 0 := by
      simpa using hcard
    exact hirr.natDegree_pos.ne' hdeg
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  let t : ℝ := w α
  have hall : ∀ β ∈ (f.map (algebraMap K L)).roots, w β = t := by
    intro β hβ
    exact uniqueNonarchimedeanAbsoluteValueExtension_eq_on_roots_of_irreducible
      huniq hirr hβ hα
  have ht0 : 0 ≤ t := w.nonneg α
  have hstrong : LubinTate.Valuations.StrongTriangle w :=
    LubinTate.Valuations.strong_triangle_of_nonarchimedean w huniq.1
  have hlead : w (algebraMap K L f.leadingCoeff) = v f.leadingCoeff :=
    huniq.2.1 f.leadingCoeff
  have hconst :
      v (f.coeff 0) =
        v f.leadingCoeff * t ^ (f.map (algebraMap K L)).roots.card := by
    calc
      v (f.coeff 0) = w (algebraMap K L (f.coeff 0)) :=
        (huniq.2.1 (f.coeff 0)).symm
      _ = w ((f.map (algebraMap K L)).coeff 0) := by
        rw [Polynomial.coeff_map]
      _ = w (((-1) ^ (f.map (algebraMap K L)).natDegree) *
          (f.map (algebraMap K L)).leadingCoeff *
            (f.map (algebraMap K L)).roots.prod) := by
        rw [hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots]
      _ = v f.leadingCoeff * t ^ (f.map (algebraMap K L)).roots.card := by
        rw [w.map_mul, w.map_mul,
          Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective,
          hlead,
          abs_multiset_prod_eq_pow_card_of_eq w t
            (f.map (algebraMap K L)).roots hall]
        simp
  intro i
  have hcoeff :
      algebraMap K L (f.coeff i) =
        algebraMap K L f.leadingCoeff *
          (((f.map (algebraMap K L)).roots.map (fun β => X - C β)).prod).coeff i := by
    rw [← Polynomial.coeff_map]
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [Polynomial.coeff_C_mul,
      Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective]
  have hcoeff_value :
      v (f.coeff i) =
        v f.leadingCoeff *
          w ((((f.map (algebraMap K L)).roots.map
            (fun β => X - C β)).prod).coeff i) := by
    rw [← huniq.2.1 (f.coeff i), hcoeff, w.map_mul, hlead]
  rcases le_total t 1 with ht | ht
  · have hq :
        w ((((f.map (algebraMap K L)).roots.map
          (fun β => X - C β)).prod).coeff i) ≤
            (1 : ℝ) ^ (f.map (algebraMap K L)).roots.card :=
      abs_coeff_prod_X_sub_C_le_pow_card w hstrong 1 le_rfl
        (f.map (algebraMap K L)).roots
        (fun β hβ => (hall β hβ).trans_le ht) i
    rw [hcoeff_value]
    have hmul :
        v f.leadingCoeff *
            w ((((f.map (algebraMap K L)).roots.map
              (fun β => X - C β)).prod).coeff i) ≤
          v f.leadingCoeff := by
      have := mul_le_mul_of_nonneg_left (by simpa using hq)
        (v.nonneg f.leadingCoeff)
      simpa using this
    exact hmul.trans (le_max_right _ _)
  · have hq :
        w ((((f.map (algebraMap K L)).roots.map
          (fun β => X - C β)).prod).coeff i) ≤
            t ^ (f.map (algebraMap K L)).roots.card :=
      abs_coeff_prod_X_sub_C_le_pow_card w hstrong t ht
        (f.map (algebraMap K L)).roots
        (fun β hβ => (hall β hβ).le) i
    rw [hcoeff_value]
    have hmul := mul_le_mul_of_nonneg_left hq (v.nonneg f.leadingCoeff)
    rw [← hconst] at hmul
    exact hmul.trans (le_max_left _ _)

theorem uniqueExtensionCoefficients_polynomialCoeffAbsMax_eq_endpoint_max
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (f : Polynomial K) [IsSplittingField K L f]
    (huniq : IsUniqueNonarchimedeanAbsoluteValueExtension v w)
    (hirr : Irreducible f) :
    polynomialCoeffAbsMax v f =
      max (v (f.coeff 0)) (v f.leadingCoeff) := by
  let T : Finset ℝ :=
    (Finset.range (f.natDegree + 1)).image fun i => v (f.coeff i)
  let hT : T.Nonempty := by
    refine ⟨v (f.coeff 0), ?_⟩
    exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩
  change T.max' hT = max (v (f.coeff 0)) (v f.leadingCoeff)
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le T hT _ ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _hi, rfl⟩
    exact uniqueExtensionCoefficients_coeff_abs_le_endpoint_max_of_unique_extension
      v w f huniq hirr i
  · refine max_le ?_ ?_
    · exact Finset.le_max' T (v (f.coeff 0))
        (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
    · exact Finset.le_max' T (v f.leadingCoeff)
        (Finset.mem_image.mpr
          ⟨f.natDegree, by simp,
            by rw [Polynomial.leadingCoeff]⟩)

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.UniqueAlgebraicExtensions
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

universe u

def HasUniqueValuationSubringExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) : Prop :=
  ∃! W : ValuationSubring L, V.valuation.HasExtension W.valuation

def HasUniqueAlgebraicValuationSubringExtensions
    {K : Type u} [Field K] (V : ValuationSubring K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
    HasUniqueValuationSubringExtension (L := L) V

theorem monicResidualCoprimeFactorLifting_of_unique_algebraic_extensions
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hunique : HasUniqueAlgebraicValuationSubringExtensions V) :
    DiscreteValuationField.MonicResidualCoprimeFactorLifting V := by
  intro f gbar hbar hf hgbar hhbar hfactor hcoprime
  obtain ⟨factors, hfactors, hprod⟩ :=
    monic_eq_prod_monic_irreducible_map_factors V f hf
  have hredprod :
      (factors.map
        (fun Q => Q.map (IsLocalRing.residue V))).prod = gbar * hbar := by
    calc
      (factors.map
          (fun Q => Q.map (IsLocalRing.residue V))).prod =
          factors.prod.map (IsLocalRing.residue V) := by
            rw [Polynomial.map_multiset_prod]
      _ = f.map (IsLocalRing.residue V) := by rw [hprod]
      _ = gbar * hbar := hfactor
  obtain ⟨G, H, hG, hH, hGH, hGbar, hHbar⟩ :=
    partition_monic_irreducible_factors_along_coprime_reduction
      V hunique factors hfactors gbar hbar hgbar hhbar hredprod hcoprime
  exact ⟨G, H, hG, hH, hprod.symm.trans hGH, hGbar, hHbar⟩

theorem henselianUniqueExtension_unique_algebraic_valuationSubring_extension_of_henselian
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation) :
    HasUniqueValuationSubringExtension
      (L := L) (absoluteValueValuationSubring v hnonarch) := by
  let V := absoluteValueValuationSubring v hnonarch
  obtain ⟨B, hB, hBuniq⟩ :=
    normFormula_algebraic_extension (K := K) (L := L)
      v hnonarch hhens
  refine ⟨B, hB.1, ?_⟩
  intro W hW
  apply hBuniq W
  refine ⟨hW, ?_⟩
  have hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty V :=
    (henselianValuation_iff_henselFactorization v hnonarch).1 hhens
  have hvalV :
      ∀ z : L,
        z ∈ (integralClosure V L).toSubring ∨
          z⁻¹ ∈ (integralClosure V L).toSubring :=
    normFormula_algebraic_integralClosure_mem_or_inv_of_henselFactorization
      v hnonarch hv
  have hval :
      ∀ z : L,
        z ∈ (integralClosure V.valuation.valuationSubring L).toSubring ∨
          z⁻¹ ∈
            (integralClosure V.valuation.valuationSubring L).toSubring := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact hvalV
  let : V.valuation.HasExtension W.valuation := hW
  have hWic :
      W =
        ValuationTheory.DiscreteValuationField.Valuation.integralClosureValuationSubringOfMemOrInv
          (L := L) V.valuation hval := by
    simpa only [ValuationSubring.valuationSubring_valuation] using
      DiscreteValuationField.Valuation.normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
        (K := K) (L := L) V hval W.valuation
  change W.toSubring = (integralClosure V L).toSubring
  rw [hWic]
  ext z
  change z ∈
      ValuationTheory.DiscreteValuationField.Valuation.integralClosureValuationSubringOfMemOrInv
        (L := L) V.valuation hval ↔ z ∈ (integralClosure V L).toSubring
  rw [ValuationTheory.DiscreteValuationField.Valuation.mem_integralClosureValuationSubringOfMemOrInv
      V.valuation hval z]
  rw [ValuationSubring.valuationSubring_valuation]

theorem henselianUniqueExtension_unique_algebraic_valuationSubring_extensions_of_henselian
    {K : Type u} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation) :
    HasUniqueAlgebraicValuationSubringExtensions
      (absoluteValueValuationSubring v hnonarch) := by
  intro L _ _ _
  exact
    henselianUniqueExtension_unique_algebraic_valuationSubring_extension_of_henselian
      (L := L) v hnonarch hhens

theorem henselFactorization_of_unique_algebraic_valuationSubring_extensions
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hunique : HasUniqueAlgebraicValuationSubringExtensions V) :
    ValuationTheory.DiscreteValuationField.HenselFactorizationProperty V := by
  apply
    DiscreteValuationField.henselFactorization_of_primitiveIrreducibleReductionProperty
  exact
    primitiveIrreducibleReductionProperty_of_unique_algebraic_extensions
      V hunique

theorem henselianUniqueExtension_henselian_of_unique_algebraic_valuationSubring_extensions
    {K : Type u} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hunique : HasUniqueAlgebraicValuationSubringExtensions
      (absoluteValueValuationSubring v hnonarch)) :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation := by
  change ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
    ((absoluteValueValuationSubring
      v hnonarch).valuation.valuationSubring)
  rw [ValuationSubring.valuationSubring_valuation]
  intro f gbar hbar hprimitive hfactor hcoprime
  exact
    (henselFactorization_of_unique_algebraic_valuationSubring_extensions
      (absoluteValueValuationSubring v hnonarch) hunique)
      hprimitive hfactor hcoprime

theorem henselianUniqueExtension_henselian_iff_unique_algebraic_valuationSubring_extensions
    {K : Type u} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
        (absoluteValueValuationSubring
          v hnonarch).valuation ↔
      HasUniqueAlgebraicValuationSubringExtensions
        (absoluteValueValuationSubring v hnonarch) := by
  constructor
  · exact
      henselianUniqueExtension_unique_algebraic_valuationSubring_extensions_of_henselian
        v hnonarch
  · exact
      henselianUniqueExtension_henselian_of_unique_algebraic_valuationSubring_extensions
        v hnonarch

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.RamificationInvariants
section
noncomputable section

open scoped BigOperators

namespace AlgebraicNumberTheory
namespace Valuations

open Module

private def ramificationAddValuation {K : Type*} [Field K]
    (v : LubinTate.Valuations.ExponentialValuation K) : AddValuation K (WithTop ℝ) :=
  AddValuation.of v
    ((v.eq_top_iff 0).mpr rfl)
    (LubinTate.Valuations.exponentialValuation_one v)
    v.map_add_min v.map_mul

@[simp]
private theorem ramificationAddValuation_apply {K : Type*} [Field K]
    (v : LubinTate.Valuations.ExponentialValuation K) (x : K) :
    ramificationAddValuation v x = v x :=
  rfl

private theorem ramificationAddValuation_finset_sum_eq_of_unique_min
    {K I : Type*} [Field K]
    (v : LubinTate.Valuations.ExponentialValuation K) (s : Finset I) (f : I → K) (j : I)
    (hj : j ∈ s) (hjtop : v (f j) ≠ ⊤)
    (hmin : ∀ i ∈ s, i ≠ j → v (f j) < v (f i)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  rw [← Finset.sum_erase_add s f hj, add_comm]
  apply (ramificationAddValuation v).map_add_eq_of_lt_left
  apply (ramificationAddValuation v).map_lt_sum hjtop
  intro i hi
  rcases Finset.mem_erase.mp hi with ⟨hij, his⟩
  exact hmin i his hij

private theorem exponentialValuation_finset_sum_ne_zero_of_value_ne
    {K I : Type*} [Field K]
    (v : LubinTate.Valuations.ExponentialValuation K) (s : Finset I) (f : I → K)
    (hne : ∃ i ∈ s, f i ≠ 0)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      f i ≠ 0 → f j ≠ 0 → v (f i) ≠ v (f j)) :
    ∑ i ∈ s, f i ≠ 0 := by
  classical
  let T := s.filter fun i ↦ f i ≠ 0
  have hT : T.Nonempty := by
    rcases hne with ⟨i, his, hfi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨his, hfi⟩⟩
  obtain ⟨j, hjT, hjmin⟩ := T.exists_min_image (fun i ↦ v (f i)) hT
  have hjS : j ∈ s := (Finset.mem_filter.mp hjT).1
  have hfj : f j ≠ 0 := (Finset.mem_filter.mp hjT).2
  have hmin : ∀ i ∈ T, i ≠ j → v (f j) < v (f i) := by
    intro i hiT hij
    have hiS : i ∈ s := (Finset.mem_filter.mp hiT).1
    have hfi : f i ≠ 0 := (Finset.mem_filter.mp hiT).2
    exact lt_of_le_of_ne (hjmin i hiT)
      (hpair j hjS i hiS hij.symm hfj hfi)
  have hvalue :=
    ramificationAddValuation_finset_sum_eq_of_unique_min
      v T f j hjT (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hfj) hmin
  have hsum : (∑ i ∈ T, f i) = ∑ i ∈ s, f i := by
    dsimp [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hfi : f i = 0 <;> simp [hfi]
  rw [hsum] at hvalue
  intro hzero
  rw [hzero, (v.eq_top_iff 0).mpr rfl] at hvalue
  exact (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hfj) hvalue.symm

def exponentialValuationRingMap
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    LubinTate.Valuations.exponentialValuationSubring v →+*
      LubinTate.Valuations.exponentialValuationSubring w :=
  (algebraMap K L).restrict _ _ fun a ha ↦ by
    change (0 : WithTop ℝ) ≤ w (algebraMap K L a)
    rw [hExt]
    exact ha

@[simp]
theorem exponentialValuationRingMap_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (a : LubinTate.Valuations.exponentialValuationSubring v) :
    ((exponentialValuationRingMap v w hExt a :
      LubinTate.Valuations.exponentialValuationSubring w) : L) =
        algebraMap K L (a : K) :=
  rfl

theorem exponentialValuationRingMap_isLocalHom
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    IsLocalHom (exponentialValuationRingMap v w hExt) := by
  constructor
  intro a ha
  have hwzero :
      w (((exponentialValuationRingMap v w hExt) a :
        LubinTate.Valuations.exponentialValuationSubring w) : L) = 0 :=
    LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit w ha
  have hvzero : v (a : K) = 0 := by
    rw [exponentialValuationRingMap_apply, hExt] at hwzero
    exact hwzero
  exact LubinTate.Valuations.isUnit_of_exponentialValuation_eq_zero v hvzero

private theorem exponentialValuation_residueCombination_value_zero
    {K L J : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype J]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := exponentialValuationRingMap v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : IsLocalHom i :=
        exponentialValuationRingMap_isLocalHom v w hExt
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      LinearIndependent (IsLocalRing.ResidueField V)
        (fun j ↦ IsLocalRing.residue W (omega j)))
    (c : J → LubinTate.Valuations.exponentialValuationSubring v)
    (hc : ∃ j, IsLocalRing.residue
      (LubinTate.Valuations.exponentialValuationSubring v) (c j) ≠ 0) :
    w (∑ j, algebraMap K L (c j : K) * (omega j : L)) = 0 := by
  classical
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  let : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  let s : W := ∑ j, i (c j) * omega j
  have hres_ne : IsLocalRing.residue W s ≠ 0 := by
    intro hs
    have hcoeff_zero :
        ∀ j, IsLocalRing.residue V (c j) = 0 := by
      apply (Fintype.linearIndependent_iff.mp homega
        (fun j ↦ IsLocalRing.residue V (c j)))
      rw [← hs]
      dsimp only [s]
      simp only [map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro j _hj
      rw [← IsLocalRing.ResidueField.map_residue i]
      rfl
    rcases hc with ⟨j, hj⟩
    exact hj (hcoeff_zero j)
  have hsunit : IsUnit s := by
    exact (IsLocalRing.residue_ne_zero_iff_isUnit s).mp hres_ne
  have hsvalue : w (s : L) = 0 :=
    LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit w hsunit
  have hs_coe :
      (s : L) = ∑ j, algebraMap K L (c j : K) * (omega j : L) := by
    dsimp only [s]
    change W.subtype (∑ j, i (c j) * omega j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    congr 1
  rw [hs_coe] at hsvalue
  exact hsvalue

private theorem exponentialValuation_div_nonneg_of_le
    {K : Type*} [Field K] (v : LubinTate.Valuations.ExponentialValuation K)
    {a b : K} (hb : b ≠ 0) (hba : v b ≤ v a) :
    (0 : WithTop ℝ) ≤ v (a / b) := by
  by_cases ha : a = 0
  · simp [ha, (v.eq_top_iff 0).mpr rfl]
  · obtain ⟨ra, hra⟩ :=
      LubinTate.Valuations.exponentialValuation_exists_real_of_ne_zero v ha
    obtain ⟨rb, hrb⟩ :=
      LubinTate.Valuations.exponentialValuation_exists_real_of_ne_zero v hb
    have hrle : rb ≤ ra := by
      rw [hra, hrb] at hba
      exact WithTop.coe_le_coe.mp hba
    rw [div_eq_mul_inv, v.map_mul,
      LubinTate.Valuations.exponentialValuation_inv_value v hb hrb, hra]
    exact WithTop.coe_nonneg.mpr (sub_nonneg.mpr hrle)

private theorem exponentialValuation_residueCombination_value_in_base
    {K L J : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype J]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := exponentialValuationRingMap v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : IsLocalHom i :=
        exponentialValuationRingMap_isLocalHom v w hExt
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      LinearIndependent (IsLocalRing.ResidueField V)
        (fun j ↦ IsLocalRing.residue W (omega j)))
    (a : J → K) (ha : ∃ j, a j ≠ 0) :
    ∃ a₀ : K, a₀ ≠ 0 ∧
      w (∑ j, algebraMap K L (a j) * (omega j : L)) =
        w (algebraMap K L a₀) := by
  classical
  let S : Finset J := Finset.univ.filter fun j ↦ a j ≠ 0
  have hS : S.Nonempty := by
    rcases ha with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j₀, hj₀S, hj₀min⟩ :=
    S.exists_min_image (fun j ↦ v (a j)) hS
  have hj₀ : a j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  let c : J → LubinTate.Valuations.exponentialValuationSubring v := fun j ↦
    ⟨a j / a j₀, by
      by_cases hj : a j = 0
      · simp [hj]
      · apply exponentialValuation_div_nonneg_of_le v hj₀
        exact hj₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  have hcj₀ : IsLocalRing.residue
      (LubinTate.Valuations.exponentialValuationSubring v) (c j₀) ≠ 0 := by
    have hcj₀eq : c j₀ = 1 := by
      ext
      simp [c, hj₀]
    rw [hcj₀eq, map_one]
    exact one_ne_zero
  have hcvalue :=
    exponentialValuation_residueCombination_value_zero
      v w hExt omega homega c ⟨j₀, hcj₀⟩
  have hfactor :
      (∑ j, algebraMap K L (a j) * (omega j : L)) =
        algebraMap K L (a j₀) *
          (∑ j, algebraMap K L (c j : K) * (omega j : L)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [c]
    rw [← mul_assoc, ← map_mul]
    field_simp
  refine ⟨a j₀, hj₀, ?_⟩
  rw [hfactor, w.map_mul, hcvalue, add_zero]

def exponentialValueSubgroup
    {K : Type*} [Field K] (v : LubinTate.Valuations.ExponentialValuation K) :
    AddSubgroup ℝ := by
  refine
    { carrier := {r | ∃ x : K, x ≠ 0 ∧ v x = (r : WithTop ℝ)}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, neg_mem' := ?negClosure }
  case zeroClosure => exact ⟨1, one_ne_zero, by simp⟩
  case addClosure =>
    rintro r s ⟨x, hx, hr⟩ ⟨y, hy, hs⟩
    refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
    rw [v.map_mul, hr, hs, WithTop.coe_add]
  case negClosure =>
    rintro r ⟨x, hx, hr⟩
    refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
    exact LubinTate.Valuations.exponentialValuation_inv_value v hx hr

theorem discreteExponentialValuation_of_isDiscreteValuationRing
    {K : Type*} [Field K] (v : LubinTate.Valuations.ExponentialValuation K)
    [IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring v)] :
    LubinTate.Valuations.DiscreteExponentialValuation v := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hpi0V : pi ≠ 0 := hpi.ne_zero
  have hpi0 : (pi : K) ≠ 0 := by
    intro hz
    exact hpi0V (Subtype.ext hz)
  have hpiMax : pi ∈ IsLocalRing.maximalIdeal V := by
    rw [IsLocalRing.mem_maximalIdeal]
    exact hpi.not_isUnit
  have hpipos : (0 : WithTop ℝ) < v (pi : K) := by
    rw [← LubinTate.Valuations.exponentialMaxIdeal_eq_maximalIdeal v] at hpiMax
    exact hpiMax
  let s : ℝ := (v (pi : K)).untop₀
  have hpival : v (pi : K) = (s : WithTop ℝ) :=
    (WithTop.coe_untop₀_of_ne_top
      (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hpi0)).symm
  have hs : 0 < s := by
    rw [hpival] at hpipos
    exact WithTop.coe_lt_coe.mp hpipos
  refine ⟨s, hs, ?_, (pi : K), hpival⟩
  intro x hx
  rcases LubinTate.Valuations.exponentialValuationRing_mem_or_inv_mem v x with hxV | hxinvV
  · let xV : V := ⟨x, hxV⟩
    have hxV0 : xV ≠ 0 := by
      intro hz
      exact hx (congrArg Subtype.val hz)
    obtain ⟨n, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hxV0 hpi
    have huval : v (((u : Vˣ) : V) : K) = 0 :=
      LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit v u.isUnit
    have hxEq : x = (((u : Vˣ) : V) : K) * (pi : K) ^ n :=
      congrArg Subtype.val hu
    refine ⟨(n : ℤ), ?_⟩
    rw [hxEq, v.map_mul, huval, zero_add,
      LubinTate.Valuations.discretePrimeElement_pow_value v hpival]
    norm_num
  · let xinvV : V := ⟨x⁻¹, hxinvV⟩
    have hxinv0 : xinvV ≠ 0 := by
      intro hz
      exact (inv_ne_zero hx) (congrArg Subtype.val hz)
    obtain ⟨n, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hxinv0 hpi
    have huval : v (((u : Vˣ) : V) : K) = 0 :=
      LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit v u.isUnit
    have hxinvEq : x⁻¹ = (((u : Vˣ) : V) : K) * (pi : K) ^ n :=
      congrArg Subtype.val hu
    have hxinvVal : v x⁻¹ = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
      rw [hxinvEq, v.map_mul, huval, zero_add,
        LubinTate.Valuations.discretePrimeElement_pow_value v hpival]
    have hxVal :=
      LubinTate.Valuations.exponentialValuation_inv_value v (inv_ne_zero hx) hxinvVal
    refine ⟨-(n : ℤ), ?_⟩
    rw [inv_inv] at hxVal
    convert hxVal using 1
    norm_num

private theorem discretePrimeElement_zpow_value_scaled
    {K : Type*} [Field K] (v : LubinTate.Valuations.ExponentialValuation K)
    {pi : K} {s : ℝ} (hpi0 : pi ≠ 0)
    (hpival : v pi = (s : WithTop ℝ)) (m : ℤ) :
    v (pi ^ m) = ((((m : ℝ) * s : ℝ)) : WithTop ℝ) := by
  cases m with
  | ofNat n =>
      simpa [zpow_natCast] using
        LubinTate.Valuations.discretePrimeElement_pow_value v hpival n
  | negSucc n =>
      have hpow0 : pi ^ (n + 1) ≠ 0 := pow_ne_zero _ hpi0
      have hpowval :=
        LubinTate.Valuations.discretePrimeElement_pow_value v hpival (n + 1)
      have hinv :=
        LubinTate.Valuations.exponentialValuation_inv_value v hpow0 hpowval
      rw [zpow_negSucc, hinv]
      apply congrArg (fun z : ℝ ↦ (z : WithTop ℝ))
      norm_num [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      ring

private theorem exponentialValueSubgroup_eq_zmultiples
    {K : Type*} [Field K] (v : LubinTate.Valuations.ExponentialValuation K)
    {s : ℝ}
    (hvalues : ∀ x : K, x ≠ 0 → ∃ m : ℤ,
      v x = ((((m : ℝ) * s : ℝ)) : WithTop ℝ))
    {pi : K} (hpival : v pi = (s : WithTop ℝ)) :
    exponentialValueSubgroup v = AddSubgroup.zmultiples s := by
  have hpi0 : pi ≠ 0 :=
    LubinTate.Valuations.discretePrimeElement_ne_zero_of_value v hpival
  ext r
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨m, hm⟩ := hvalues x hx
    have hre : r = (m : ℝ) * s := by
      rw [hr] at hm
      exact WithTop.coe_eq_coe.mp hm
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨m, ?_⟩
    simpa [zsmul_eq_mul] using hre.symm
  · rw [AddSubgroup.mem_zmultiples_iff]
    rintro ⟨m, rfl⟩
    refine ⟨pi ^ m, zpow_ne_zero m hpi0, ?_⟩
    simpa [zsmul_eq_mul] using
      discretePrimeElement_zpow_value_scaled v hpi0 hpival m

private theorem maximalIdeal_eq_span_discretePrimeElement
    {K : Type*} [Field K] (v : LubinTate.Valuations.ExponentialValuation K)
    {s : ℝ} (hs : 0 < s)
    (hvalues : ∀ x : K, x ≠ 0 → ∃ m : ℤ,
      v x = ((((m : ℝ) * s : ℝ)) : WithTop ℝ))
    {pi : K} (hpival : v pi = (s : WithTop ℝ)) :
    IsLocalRing.maximalIdeal (LubinTate.Valuations.exponentialValuationSubring v) =
      Ideal.span (Set.singleton (LubinTate.Valuations.discretePrimeElementInValuationSubring
        v hs.le hpival) : Set (LubinTate.Valuations.exponentialValuationSubring v)) := by
  let piV := LubinTate.Valuations.discretePrimeElementInValuationSubring v hs.le hpival
  apply le_antisymm
  · intro x hx
    by_cases hx0 : (x : K) = 0
    · have : x = 0 := Subtype.ext hx0
      simp [this]
    · obtain ⟨n, hn⟩ :=
        LubinTate.Valuations.discreteExponentialValuation_subring_exists_nat_value
          hs hvalues hx0
      have hxpos : (0 : WithTop ℝ) < v (x : K) := by
        rw [← LubinTate.Valuations.exponentialMaxIdeal_eq_maximalIdeal v] at hx
        exact hx
      have hn0 : n ≠ 0 := by
        intro hnzero
        subst n
        have hxval0 : v (x : K) = 0 := by simpa using hn
        rw [hxval0] at hxpos
        simp at hxpos
      have hsle : ((s : ℝ) : WithTop ℝ) ≤ v (x : K) := by
        rw [hn]
        exact WithTop.coe_le_coe.mpr (by
          have hnle : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
          nlinarith)
      have hxpow : x ∈ LubinTate.Valuations.uniformizerPowerIdeal piV 1 :=
        (LubinTate.Valuations.discrete_uniformizerPowerIdeal_mem_iff_value_ge
          v hs hpival 1 x).2 (by simpa using hsle)
      change x ∈ Ideal.span ({piV} : Set _)
      simpa only [LubinTate.Valuations.uniformizerPowerIdeal, pow_one] using hxpow
  · rw [Ideal.span_le]
    intro x hx
    have hxpi : x = piV := by
      change x = piV at hx
      exact hx
    subst x
    rw [← LubinTate.Valuations.exponentialMaxIdeal_eq_maximalIdeal v]
    change (0 : WithTop ℝ) < v pi
    rw [hpival]
    exact WithTop.coe_lt_coe.mpr hs

private theorem exists_valueGroup_generators_scaled_by_ramificationIdx
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hv : LubinTate.Valuations.DiscreteExponentialValuation v)
    (hw : LubinTate.Valuations.DiscreteExponentialValuation w)
    [IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring v)]
    [IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring w)] :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := exponentialValuationRingMap v w hExt
    letI : Algebra V W := i.toAlgebra
    let e := Ideal.ramificationIdx'
      (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W)
    ∃ s t : ℝ, t ≠ 0 ∧
      exponentialValueSubgroup v = AddSubgroup.zmultiples s ∧
      exponentialValueSubgroup w = AddSubgroup.zmultiples t ∧
      s = (e : ℝ) * t := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  let : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let e := Ideal.ramificationIdx'
    (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W)
  rcases hv with ⟨s, hs, hvalues, pi, hpival⟩
  rcases hw with ⟨t, ht, hwvalues, Pi, hPival⟩
  let piV := LubinTate.Valuations.discretePrimeElementInValuationSubring v hs.le hpival
  let PiW := LubinTate.Valuations.discretePrimeElementInValuationSubring w ht.le hPival
  have hVspan : IsLocalRing.maximalIdeal V = Ideal.span ({piV} : Set V) :=
    maximalIdeal_eq_span_discretePrimeElement v hs hvalues hpival
  have hWspan : IsLocalRing.maximalIdeal W = Ideal.span ({PiW} : Set W) :=
    maximalIdeal_eq_span_discretePrimeElement w ht hwvalues hPival
  have hi : Function.Injective i := by
    intro a b hab
    apply Subtype.ext
    exact (algebraMap K L).injective (congrArg Subtype.val hab)
  have hmap :=
    ValuationTheory.map_maximalIdeal_eq_pow_ramificationIdx
      (R := V) (S := W) hi
  change Ideal.map i (IsLocalRing.maximalIdeal V) =
    IsLocalRing.maximalIdeal W ^ e at hmap
  have hspan : Ideal.span ({i piV} : Set W) =
      Ideal.span ({PiW ^ e} : Set W) := by
    calc
      Ideal.span ({i piV} : Set W) =
          Ideal.map i (IsLocalRing.maximalIdeal V) := by
        rw [hVspan, Ideal.map_span, Set.image_singleton]
      _ = IsLocalRing.maximalIdeal W ^ e := hmap
      _ = Ideal.span ({PiW} : Set W) ^ e := by rw [hWspan]
      _ = Ideal.span ({PiW ^ e} : Set W) :=
        Ideal.span_singleton_pow PiW e
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have huval : w ((((u : Wˣ) : W) : L)) = 0 :=
    LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit w u.isUnit
  have hfield := congrArg (fun z : W ↦ (z : L)) hu
  have hvalue := congrArg w hfield
  have hscale : s = (e : ℝ) * t := by
    change w (algebraMap K L pi * (((u : Wˣ) : W) : L)) =
      w ((Pi : L) ^ e) at hvalue
    rw [w.map_mul, hExt, hpival, huval, add_zero,
      LubinTate.Valuations.discretePrimeElement_pow_value w hPival] at hvalue
    exact WithTop.coe_eq_coe.mp hvalue
  refine ⟨s, t, ne_of_gt ht,
    exponentialValueSubgroup_eq_zmultiples v hvalues hpival,
    exponentialValueSubgroup_eq_zmultiples w hwvalues hPival,
    hscale⟩

theorem exponentialValueSubgroup_le_of_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    exponentialValueSubgroup v ≤ exponentialValueSubgroup w := by
  rintro r ⟨a, ha, hval⟩
  refine ⟨algebraMap K L a, (map_ne_zero (algebraMap K L)).mpr ha, ?_⟩
  rw [hExt, hval]

def ExponentialValueGroupQuotient
    {K L : Type*} [Field K] [Field L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L) :=
  exponentialValueSubgroup w ⧸
    (exponentialValueSubgroup v).comap
      (exponentialValueSubgroup w).subtype

def exponentialRamificationIndex
    {K L : Type*} [Field K] [Field L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L) : ℕ :=
  Nat.card (ExponentialValueGroupQuotient v w)

private theorem exponentialRamificationIndex_eq_of_cyclic_valueSubgroups
    {K L : Type*} [Field K] [Field L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    {s t : ℝ} (ht : t ≠ 0) (e : ℕ)
    (hvgroup :
      exponentialValueSubgroup v = AddSubgroup.zmultiples s)
    (hwgroup :
      exponentialValueSubgroup w = AddSubgroup.zmultiples t)
    (hscale : s = (e : ℝ) * t) :
    exponentialRamificationIndex v w = e := by
  let Gamma := exponentialValueSubgroup w
  let H : AddSubgroup Gamma :=
    (exponentialValueSubgroup v).comap
      (exponentialValueSubgroup w).subtype
  let g : Gamma := ⟨t, by
    change t ∈ exponentialValueSubgroup w
    rw [hwgroup]
    exact AddSubgroup.mem_zmultiples t⟩
  let phi : ℤ →+ Gamma := zmultiplesHom Gamma g
  have hphi : Function.Surjective phi := by
    intro z
    have hz : (z : ℝ) ∈ AddSubgroup.zmultiples t := by
      rw [← hwgroup]
      exact z.property
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    refine ⟨n, ?_⟩
    apply Subtype.ext
    simpa [phi, g] using hn
  have hcomap : H.comap phi = AddSubgroup.zmultiples (e : ℤ) := by
    ext n
    constructor
    · intro hn
      change phi n ∈ H at hn
      change (((phi n : Gamma) : ℝ)) ∈
        exponentialValueSubgroup v at hn
      have hn' : ((n : ℝ) * t) ∈ exponentialValueSubgroup v := by
        simpa [phi, g, zsmul_eq_mul] using hn
      rw [hvgroup, hscale, AddSubgroup.mem_zmultiples_iff] at hn'
      obtain ⟨m, hm⟩ := hn'
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨m, ?_⟩
      have hreal : (m * (e : ℤ) : ℤ) = n := by
        have hcast : (((m * (e : ℤ) : ℤ) : ℝ)) = (n : ℝ) := by
          apply mul_right_cancel₀ ht
          simpa [zsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hm
        exact_mod_cast hcast
      simp [hreal]
    · intro hn
      rw [AddSubgroup.mem_zmultiples_iff] at hn
      obtain ⟨m, rfl⟩ := hn
      change phi (m • (e : ℤ)) ∈ H
      change (((phi (m • (e : ℤ)) : Gamma) : ℝ)) ∈
        exponentialValueSubgroup v
      rw [hvgroup, hscale, AddSubgroup.mem_zmultiples_iff]
      refine ⟨m, ?_⟩
      simp [phi, g, zsmul_eq_mul]
      ring
  change Nat.card (Gamma ⧸ H) = e
  calc
    Nat.card (Gamma ⧸ H) = H.index := rfl
    _ = (H.comap phi).index :=
      (H.index_comap_of_surjective hphi).symm
    _ = (AddSubgroup.zmultiples (e : ℤ)).index := by rw [hcomap]
    _ = Nat.card (ℤ ⧸ AddSubgroup.zmultiples (e : ℤ)) := rfl
    _ = Nat.card (ZMod e) :=
      Nat.card_congr (Int.quotientZMultiplesNatEquivZMod e).toEquiv
    _ = e := Nat.card_zmod e

theorem exponentialRamificationIndex_eq_ideal_ramificationIdx
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hv : LubinTate.Valuations.DiscreteExponentialValuation v)
    [IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring v)]
    [IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring w)] :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := exponentialValuationRingMap v w hExt
    letI : Algebra V W := i.toAlgebra
    exponentialRamificationIndex v w =
      Ideal.ramificationIdx'
        (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W) := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  let : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let e := Ideal.ramificationIdx'
    (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W)
  have hw : LubinTate.Valuations.DiscreteExponentialValuation w :=
    discreteExponentialValuation_of_isDiscreteValuationRing w
  obtain ⟨s, t, ht, hvgroup, hwgroup, hscale⟩ :=
    exists_valueGroup_generators_scaled_by_ramificationIdx
      v w hExt hv hw
  exact exponentialRamificationIndex_eq_of_cyclic_valueSubgroups
    v w ht e hvgroup hwgroup hscale

def exponentialResidueDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : ℕ := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  letI : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  letI : Algebra V W := i.toAlgebra
  letI : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  exact Module.finrank (IsLocalRing.ResidueField V)
    (IsLocalRing.ResidueField W)

theorem exponentialResidueDegree_eq_ideal_inertiaDeg
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := exponentialValuationRingMap v w hExt
    letI : IsLocalHom i :=
      exponentialValuationRingMap_isLocalHom v w hExt
    letI : Algebra V W := i.toAlgebra
    exponentialResidueDegree v w hExt =
      (IsLocalRing.maximalIdeal W).inertiaDeg V := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  let : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let Amap : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) := Amap
  let : (IsLocalRing.maximalIdeal W).LiesOver
      (IsLocalRing.maximalIdeal V) :=
    ⟨(ValuationTheory.DiscreteValuationField.ResidueField.comap_maximalIdeal_eq i).symm⟩
  change Module.finrank (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) =
    (IsLocalRing.maximalIdeal W).inertiaDeg V
  let Astd : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    Ideal.Quotient.algebraOfLiesOver
      (IsLocalRing.maximalIdeal W) (IsLocalRing.maximalIdeal V)
  have hmap :
      @algebraMap (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) _ _ Amap =
        @algebraMap (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) _ _ Astd := by
    ext x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  have hAlg : Amap = Astd := by
    apply Algebra.algebra_ext
    intro r
    exact DFunLike.congr_fun hmap r
  have hfin :
      @Module.finrank (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) _ _
          (@Algebra.toModule _ _ _ _ Amap) =
        @Module.finrank (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) _ _
          (@Algebra.toModule _ _ _ _ Astd) := by
    rw [hAlg]
  have h := (Ideal.inertiaDeg_eq_of_isMaximal
    (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W)).symm
  exact h

noncomputable def exponentialAssociatedAbsoluteValue
    {K : Type*} [Field K] (v : LubinTate.Valuations.ExponentialValuation K) :
    AbsoluteValue K ℝ := by
  classical
  refine
    { toFun := fun x ↦ if x = 0 then 0 else Real.exp (-(v x).untop₀)
      map_mul' := ?_, nonneg' := ?_, eq_zero' := ?_, add_le' := ?_ }
  · intro x y
    by_cases hx : x = 0
    · subst x
      simp
    by_cases hy : y = 0
    · subst y
      simp
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have hreal : (v (x * y)).untop₀ =
        (v x).untop₀ + (v y).untop₀ := by
      apply WithTop.coe_eq_coe.mp
      rw [WithTop.coe_add,
        WithTop.coe_untop₀_of_ne_top
          (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hxy),
        WithTop.coe_untop₀_of_ne_top
          (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hx),
        WithTop.coe_untop₀_of_ne_top
          (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hy)]
      exact v.map_mul x y
    simp only [hx, hy, hxy, ite_false]
    rw [hreal, neg_add, Real.exp_add]
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, Real.exp_nonneg]
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, Real.exp_ne_zero]
  · intro x y
    by_cases hx : x = 0
    · subst x
      simp
    by_cases hy : y = 0
    · subst y
      simp
    by_cases hxy : x + y = 0
    · simp only [hx, hy, hxy, ite_false, ite_true]
      positivity
    let r := (v x).untop₀
    let s := (v y).untop₀
    let t := (v (x + y)).untop₀
    have hvr : v x = (r : WithTop ℝ) :=
      (WithTop.coe_untop₀_of_ne_top
        (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hx)).symm
    have hvs : v y = (s : WithTop ℝ) :=
      (WithTop.coe_untop₀_of_ne_top
        (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hy)).symm
    have hvt : v (x + y) = (t : WithTop ℝ) :=
      (WithTop.coe_untop₀_of_ne_top
        (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hxy)).symm
    have hmin : min r s ≤ t := by
      have h := v.map_add_min x y
      rw [hvr, hvs, hvt] at h
      exact WithTop.coe_le_coe.mp (by simpa only [WithTop.coe_min] using h)
    have hmain : Real.exp (-t) ≤ Real.exp (-r) + Real.exp (-s) := by
      refine (Real.exp_le_exp.mpr (neg_le_neg hmin)).trans ?_
      by_cases hrs : r ≤ s
      · rw [min_eq_left hrs]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [min_eq_right (le_of_not_ge hrs)]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    simpa only [hx, hy, hxy, ite_false, r, s, t] using hmain

theorem exponentialAssociatedAbsoluteValue_associated
    {K : Type*} [Field K] (v : LubinTate.Valuations.ExponentialValuation K) :
    LubinTate.Valuations.AssociatedAbsoluteValue v (Real.exp 1)
      (exponentialAssociatedAbsoluteValue v) := by
  refine ⟨Real.one_lt_exp_iff.mpr zero_lt_one, ?_⟩
  intro x hx
  refine ⟨(v x).untop₀, ?_, ?_⟩
  · exact (WithTop.coe_untop₀_of_ne_top
      (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hx)).symm
  · simp [exponentialAssociatedAbsoluteValue, hx, Real.exp_one_rpow]

theorem associatedAbsoluteValue_nonarchimedean
    {K : Type*} [Field K]
    (v : LubinTate.Valuations.ExponentialValuation K) (q : ℝ)
    (abv : AbsoluteValue K ℝ)
    (hassoc : LubinTate.Valuations.AssociatedAbsoluteValue v q abv) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue abv := by
  apply LubinTate.Valuations.nonarchimedean_of_strong_triangle
  intro x y
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  by_cases hxy : x + y = 0
  · simp [hxy]
  obtain ⟨r, hvr, habvr⟩ := hassoc.2 x hx
  obtain ⟨s, hvs, habvs⟩ := hassoc.2 y hy
  obtain ⟨t, hvt, habvt⟩ := hassoc.2 (x + y) hxy
  have hmin : min r s ≤ t := by
    have h := v.map_add_min x y
    rw [hvr, hvs, hvt] at h
    exact WithTop.coe_le_coe.mp (by simpa only [WithTop.coe_min] using h)
  rw [habvr, habvs, habvt]
  have hpow : q ^ (-t) ≤ q ^ (-(min r s)) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hassoc.1)
      (neg_le_neg hmin)
  refine hpow.trans ?_
  by_cases hrs : r ≤ s
  · rw [min_eq_left hrs]
    exact le_max_left _ _
  · have hsr : s ≤ r := le_of_not_ge hrs
    rw [min_eq_right hsr]
    exact le_max_right _ _

theorem associatedAbsoluteValue_valuationSubring_eq
    {K : Type*} [Field K]
    (v : LubinTate.Valuations.ExponentialValuation K) (q : ℝ)
    (abv : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue abv)
    (hassoc : LubinTate.Valuations.AssociatedAbsoluteValue v q abv) :
    LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v =
      absoluteValueValuationSubring abv hnonarch := by
  ext x
  rw [LubinTate.Valuations.mem_exponentialValuationSubringAsValuationSubring_iff,
    mem_absoluteValueValuationSubring_iff]
  by_cases hx : x = 0
  · subst x
    simp [(v.eq_top_iff 0).mpr rfl]
  · exact (LubinTate.Valuations.associatedAbsoluteValue_le_one_iff hassoc hx).symm

theorem associatedAbsoluteValue_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (q : ℝ) (av : AbsoluteValue K ℝ) (aw : AbsoluteValue L ℝ)
    (hav : LubinTate.Valuations.AssociatedAbsoluteValue v q av)
    (haw : LubinTate.Valuations.AssociatedAbsoluteValue w q aw) :
    ∀ a : K, aw (algebraMap K L a) = av a := by
  intro a
  by_cases ha : a = 0
  · subst a
    simp
  · have hma : algebraMap K L a ≠ 0 :=
      (map_ne_zero (algebraMap K L)).mpr ha
    obtain ⟨r, hvr, havr⟩ := hav.2 a ha
    obtain ⟨s, hws, haws⟩ := haw.2 (algebraMap K L a) hma
    have hrs : r = s := by
      rw [hExt, hvr] at hws
      exact WithTop.coe_eq_coe.mp hws
    rw [havr, haws, hrs]

private theorem isIntegralClosure_of_subring_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : Subring K) (W : Subring L)
    [Algebra V L]
    (h : W = (integralClosure V L).toSubring) :
    IsIntegralClosure W V L := by
  refine
    { algebraMap_injective := by
        exact W.subtype_injective
      isIntegral_iff := ?_ }
  intro x
  constructor
  · intro hx
    have hxW : x ∈ W := by
      rw [h]
      exact hx
    exact ⟨⟨x, hxW⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    change (y : L) ∈ (integralClosure V L).toSubring
    rw [← h]
    exact y.property

theorem exponentialValuationSubring_eq_integralClosure_of_henselian
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w).toSubring =
      (integralClosure
        (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v) L).toSubring := by
  let av := exponentialAssociatedAbsoluteValue v
  let aw := exponentialAssociatedAbsoluteValue w
  have hav : LubinTate.Valuations.AssociatedAbsoluteValue v (Real.exp 1) av :=
    exponentialAssociatedAbsoluteValue_associated v
  have haw : LubinTate.Valuations.AssociatedAbsoluteValue w (Real.exp 1) aw :=
    exponentialAssociatedAbsoluteValue_associated w
  have havNonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue av :=
    associatedAbsoluteValue_nonarchimedean v (Real.exp 1) av hav
  have hawNonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue aw :=
    associatedAbsoluteValue_nonarchimedean w (Real.exp 1) aw haw
  let Vv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v
  let Wv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w
  let Va := absoluteValueValuationSubring av havNonarch
  let Wa := absoluteValueValuationSubring aw hawNonarch
  have hV : Vv = Va :=
    associatedAbsoluteValue_valuationSubring_eq
      v (Real.exp 1) av havNonarch hav
  have hW : Wv = Wa :=
    associatedAbsoluteValue_valuationSubring_eq
      w (Real.exp 1) aw hawNonarch haw
  have hhensA : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization Va.valuation := by
    rw [← hV]
    exact hhens
  have habsExt : ∀ a : K, aw (algebraMap K L a) = av a :=
    associatedAbsoluteValue_extends
      v w hExt (Real.exp 1) av aw hav haw
  have hWaExt : Va.valuation.HasExtension Wa.valuation :=
    absoluteValueValuation_hasExtension_of_extends
      av aw havNonarch hawNonarch habsExt
  let : Va.valuation.HasExtension Wa.valuation := hWaExt
  obtain ⟨B, hB, _hBuniq⟩ :=
    normFormula_algebraic_extension (K := K) (L := L)
      av havNonarch hhensA
  obtain ⟨C, hC, hCuniq⟩ :=
    henselianUniqueExtension_unique_algebraic_valuationSubring_extension_of_henselian
      (K := K) (L := L) av havNonarch hhensA
  have hWaC : Wa = C := hCuniq Wa hWaExt
  have hBC : B = C := hCuniq B hB.1
  have hWaB : Wa = B := hWaC.trans hBC.symm
  calc
    Wv.toSubring = Wa.toSubring := congrArg ValuationSubring.toSubring hW
    _ = B.toSubring := congrArg ValuationSubring.toSubring hWaB
    _ = (integralClosure Va L).toSubring := hB.2
    _ = (integralClosure Vv L).toSubring := by rw [hV]

def exponentialValueCoset
    {K L : Type*} [Field K] [Field L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (x : L) (hx : x ≠ 0) : ExponentialValueGroupQuotient v w :=
  QuotientAddGroup.mk ⟨(w x).untop₀, ⟨x, hx,
    (WithTop.coe_untop₀_of_ne_top
      (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero w hx)).symm⟩⟩

private theorem exponentialValueCoset_units_surjective
    {K L : Type*} [Field K] [Field L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L) :
    Function.Surjective
      (fun x : Lˣ ↦ exponentialValueCoset v w (x : L) x.ne_zero) := by
  intro q
  obtain ⟨gamma, hgamma⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨x, hx, hvalue⟩ := gamma.property
  refine ⟨Units.mk0 x hx, ?_⟩
  rw [← hgamma]
  unfold exponentialValueCoset
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  simp [hvalue]

theorem exponentialValueCoset_eq_of_cross_value_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcross :
      w (algebraMap K L a * x) = w (algebraMap K L b * y)) :
    exponentialValueCoset v w x hx = exponentialValueCoset v w y hy := by
  have hvaTop : v a ≠ ⊤ :=
    LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v ha
  have hvbTop : v b ≠ ⊤ :=
    LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hb
  have hxTop : w x ≠ ⊤ :=
    LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero w hx
  have hyTop : w y ≠ ⊤ :=
    LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero w hy
  have hva : v a = (((v a).untop₀ : ℝ) : WithTop ℝ) :=
    (WithTop.coe_untop₀_of_ne_top hvaTop).symm
  have hvb : v b = (((v b).untop₀ : ℝ) : WithTop ℝ) :=
    (WithTop.coe_untop₀_of_ne_top hvbTop).symm
  have hvx : w x = (((w x).untop₀ : ℝ) : WithTop ℝ) :=
    (WithTop.coe_untop₀_of_ne_top hxTop).symm
  have hvy : w y = (((w y).untop₀ : ℝ) : WithTop ℝ) :=
    (WithTop.coe_untop₀_of_ne_top hyTop).symm
  have hreal :
      (v a).untop₀ + (w x).untop₀ =
        (v b).untop₀ + (w y).untop₀ := by
    rw [w.map_mul, w.map_mul, hExt, hExt, hva, hvb, hvx, hvy] at hcross
    exact WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hcross)
  let gammaX : exponentialValueSubgroup w :=
    ⟨(w x).untop₀, ⟨x, hx, hvx⟩⟩
  let gammaY : exponentialValueSubgroup w :=
    ⟨(w y).untop₀, ⟨y, hy, hvy⟩⟩
  change QuotientAddGroup.mk gammaX = QuotientAddGroup.mk gammaY
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (w x).untop₀ - (w y).untop₀ ∈
    exponentialValueSubgroup v
  refine ⟨b / a, div_ne_zero hb ha, ?_⟩
  rw [div_eq_mul_inv, v.map_mul,
    LubinTate.Valuations.exponentialValuation_inv_value v ha hva, hvb]
  apply congrArg (fun z : ℝ ↦ (z : WithTop ℝ))
  linarith

def DistinctExponentialValueCosetRepresentatives
    {K L I : Type*} [Field K] [Field L] [Algebra K L]
    (_v : LubinTate.Valuations.ExponentialValuation K)
    (w : LubinTate.Valuations.ExponentialValuation L) (pi : I → L) : Prop :=
  (∀ i, pi i ≠ 0) ∧
    Pairwise fun i j ↦
      ∀ a b : K, a ≠ 0 → b ≠ 0 →
        w (algebraMap K L a * pi i) ≠
          w (algebraMap K L b * pi j)

theorem distinctExponentialValueCosetRepresentatives_of_injective
    {K L I : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (pi : I → L) (hpi0 : ∀ i, pi i ≠ 0)
    (hinj : Function.Injective
      (fun i ↦ exponentialValueCoset v w (pi i) (hpi0 i))) :
    DistinctExponentialValueCosetRepresentatives v w pi := by
  refine ⟨hpi0, ?_⟩
  intro i j hij a b ha hb hcross
  apply hij
  apply hinj
  exact exponentialValueCoset_eq_of_cross_value_eq
    v w hExt (hpi0 i) (hpi0 j) ha hb hcross

theorem ramificationInvariants_valueCosets_mul_residueLifts_linearIndependent
    {K L I J : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype I] [Fintype J]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (pi : I → L) (hpi : DistinctExponentialValueCosetRepresentatives v w pi)
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := exponentialValuationRingMap v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : IsLocalHom i :=
        exponentialValuationRingMap_isLocalHom v w hExt
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      LinearIndependent (IsLocalRing.ResidueField V)
        (fun j ↦ IsLocalRing.residue W (omega j))) :
    LinearIndependent K
      (fun p : I × J ↦ (omega p.2 : L) * pi p.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum p
  let s : I → L := fun i ↦
    ∑ j, algebraMap K L (a (i, j)) * (omega j : L)
  have hsum' : ∑ i, s i * pi i = 0 := by
    simpa only [s, Fintype.sum_prod_type, Algebra.smul_def,
      Finset.sum_mul, mul_assoc] using hsum
  by_contra hap
  have hinner : ∀ i, s i ≠ 0 →
      ∃ a₀ : K, a₀ ≠ 0 ∧
        w (s i) = w (algebraMap K L a₀) := by
    intro i hsi
    have hai : ∃ j, a (i, j) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hsi
      simp [s, hnone]
    exact exponentialValuation_residueCombination_value_in_base
      v w hExt omega homega (fun j ↦ a (i, j)) hai
  have hpvalue :=
    exponentialValuation_residueCombination_value_in_base
      v w hExt omega homega (fun j ↦ a (p.1, j)) ⟨p.2, hap⟩
  change ∃ a₀ : K, a₀ ≠ 0 ∧
      w (s p.1) = w (algebraMap K L a₀) at hpvalue
  obtain ⟨ap, hapzero, hpvalue⟩ := hpvalue
  have hsp : s p.1 ≠ 0 := by
    intro hzero
    rw [hzero, (w.eq_top_iff 0).mpr rfl] at hpvalue
    exact (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero w
      ((map_ne_zero (algebraMap K L)).mpr hapzero)) hpvalue.symm
  have hsum_ne : ∑ i, s i * pi i ≠ 0 := by
    apply exponentialValuation_finset_sum_ne_zero_of_value_ne
      w Finset.univ (fun i ↦ s i * pi i)
    · exact ⟨p.1, Finset.mem_univ _, mul_ne_zero hsp (hpi.1 p.1)⟩
    · intro i hi j hj hij hterm_i hterm_j
      have hsi : s i ≠ 0 := by
        intro hzero
        exact hterm_i (by simp [hzero])
      have hsj : s j ≠ 0 := by
        intro hzero
        exact hterm_j (by simp [hzero])
      obtain ⟨ai, hai, hvi⟩ := hinner i hsi
      obtain ⟨aj, haj, hvj⟩ := hinner j hsj
      have hwi :
          w (s i * pi i) = w (algebraMap K L ai * pi i) := by
        rw [w.map_mul, w.map_mul, hvi]
      have hwj :
          w (s j * pi j) = w (algebraMap K L aj * pi j) := by
        rw [w.map_mul, w.map_mul, hvj]
      intro heq
      exact (hpi.2 hij ai aj hai haj)
        (hwi.symm.trans (heq.trans hwj))
  exact hsum_ne hsum'

theorem ramificationInvariants_valueCosets_mul_residueLifts_linearIndependent_arbitrary
    {K L I J : Type*} [Field K] [Field L] [Algebra K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (pi : I → L) (hpi : DistinctExponentialValueCosetRepresentatives v w pi)
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := exponentialValuationRingMap v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : IsLocalHom i :=
        exponentialValuationRingMap_isLocalHom v w hExt
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      LinearIndependent (IsLocalRing.ResidueField V)
        (fun j ↦ IsLocalRing.residue W (omega j))) :
    LinearIndependent K
      (fun p : I × J ↦ (omega p.2 : L) * pi p.1) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let sI : Finset I := s.image Prod.fst
  let sJ : Finset J := s.image Prod.snd
  let piI : sI → L := fun i ↦ pi i
  let omegaJ : sJ → LubinTate.Valuations.exponentialValuationSubring w := fun j ↦ omega j
  have hpiI : DistinctExponentialValueCosetRepresentatives v w piI := by
    refine ⟨fun i ↦ hpi.1 i, ?_⟩
    intro i j hij
    apply hpi.2
    intro h
    apply hij
    exact Subtype.ext h
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  let : Algebra V W := i.toAlgebra
  let : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  have homegaJ : LinearIndependent (IsLocalRing.ResidueField V)
      (fun j : sJ ↦ IsLocalRing.residue W (omegaJ j)) := by
    exact homega.comp Subtype.val Subtype.val_injective
  have hprod : LinearIndependent K
      (fun p : sI × sJ ↦ (omegaJ p.2 : L) * piI p.1) :=
    ramificationInvariants_valueCosets_mul_residueLifts_linearIndependent
      v w hExt piI hpiI omegaJ homegaJ
  let emb : s → sI × sJ := fun p ↦
    (⟨p.1.1, Finset.mem_image.mpr ⟨p, p.2, rfl⟩⟩,
      ⟨p.1.2, Finset.mem_image.mpr ⟨p, p.2, rfl⟩⟩)
  have hemb : Function.Injective emb := by
    intro p q hpq
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z ↦ (z.1 : I)) hpq)
      (congrArg (fun z ↦ (z.2 : J)) hpq)
  change LinearIndependent K
    ((fun p : sI × sJ ↦ (omegaJ p.2 : L) * piI p.1) ∘ emb)
  exact hprod.comp emb hemb

theorem ramificationInvariants_valueCosets_mul_residueLifts_card_le_finrank
    {K L I J : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Fintype I] [Fintype J]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (pi : I → L) (hpi : DistinctExponentialValueCosetRepresentatives v w pi)
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := exponentialValuationRingMap v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : IsLocalHom i :=
        exponentialValuationRingMap_isLocalHom v w hExt
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      LinearIndependent (IsLocalRing.ResidueField V)
        (fun j ↦ IsLocalRing.residue W (omega j))) :
    Fintype.card I * Fintype.card J ≤ Module.finrank K L := by
  have hli :=
    ramificationInvariants_valueCosets_mul_residueLifts_linearIndependent
      v w hExt pi hpi omega homega
  simpa using hli.fintype_card_le_finrank

theorem ramificationInvariants_actual_valueGroup_card_mul_residueLifts_card_le_finrank
    {K L I J : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Fintype I] [Fintype J]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (pi : I → L) (hpi0 : ∀ i, pi i ≠ 0)
    (hpi : Function.Bijective
      (fun i ↦ exponentialValueCoset v w (pi i) (hpi0 i)))
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := exponentialValuationRingMap v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : IsLocalHom i :=
        exponentialValuationRingMap_isLocalHom v w hExt
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      LinearIndependent (IsLocalRing.ResidueField V)
        (fun j ↦ IsLocalRing.residue W (omega j))) :
    exponentialRamificationIndex v w * Fintype.card J ≤ Module.finrank K L := by
  have hdistinct :=
    distinctExponentialValueCosetRepresentatives_of_injective
      v w hExt pi hpi0 hpi.1
  have hle :=
    ramificationInvariants_valueCosets_mul_residueLifts_card_le_finrank
      v w hExt pi hdistinct omega homega
  have he : exponentialRamificationIndex v w = Fintype.card I := by
    rw [exponentialRamificationIndex]
    calc
      Nat.card (ExponentialValueGroupQuotient v w) = Nat.card I :=
        Nat.card_congr (Equiv.ofBijective
          (fun i ↦ exponentialValueCoset v w (pi i) (hpi0 i)) hpi).symm
      _ = Fintype.card I := Nat.card_eq_fintype_card
  rwa [he]

theorem ramificationInvariants_fundamental_inequality_of_representatives
    {K L I J : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Fintype I] [Fintype J]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (pi : I → L) (hpi0 : ∀ i, pi i ≠ 0)
    (hpi : Function.Bijective
      (fun i ↦ exponentialValueCoset v w (pi i) (hpi0 i)))
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (beta :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := exponentialValuationRingMap v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : IsLocalHom i :=
        exponentialValuationRingMap_isLocalHom v w hExt
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      Basis J (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W))
    (homega :
      let W := LubinTate.Valuations.exponentialValuationSubring w
      ∀ j, IsLocalRing.residue W (omega j) = beta j) :
    exponentialRamificationIndex v w * exponentialResidueDegree v w hExt ≤
      Module.finrank K L := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  let : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  have homegaLI : LinearIndependent (IsLocalRing.ResidueField V)
      (fun j ↦ IsLocalRing.residue W (omega j)) := by
    rw [show (fun j ↦ IsLocalRing.residue W (omega j)) = beta from
      funext homega]
    exact beta.linearIndependent
  have hle :=
    ramificationInvariants_actual_valueGroup_card_mul_residueLifts_card_le_finrank
      v w hExt pi hpi0 hpi omega homegaLI
  have hf : exponentialResidueDegree v w hExt = Fintype.card J := by
    change Module.finrank (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) = Fintype.card J
    exact Module.finrank_eq_card_basis beta
  rwa [hf]

theorem ramificationInvariants_fundamental_inequality
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    exponentialRamificationIndex v w * exponentialResidueDegree v w hExt ≤
      Module.finrank K L := by
  classical
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  let : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra

  let Q := ExponentialValueGroupQuotient v w
  have hsur : Function.Surjective
      (fun x : Lˣ ↦ exponentialValueCoset v w (x : L) x.ne_zero) :=
    exponentialValueCoset_units_surjective v w
  let sigma : Q → Lˣ := fun q ↦ Classical.choose (hsur q)
  let pi : Q → L := fun q ↦ (sigma q : L)
  have hpi0 : ∀ q, pi q ≠ 0 := fun q ↦ (sigma q).ne_zero
  have hpiClass : ∀ q,
      exponentialValueCoset v w (pi q) (hpi0 q) = q := by
    intro q
    exact Classical.choose_spec (hsur q)
  have hpiBij : Function.Bijective
      (fun q ↦ exponentialValueCoset v w (pi q) (hpi0 q)) := by
    constructor
    · intro q r hqr
      simpa only [hpiClass] using hqr
    · intro q
      exact ⟨q, hpiClass q⟩
  have hpiDistinct : DistinctExponentialValueCosetRepresentatives v w pi :=
    distinctExponentialValueCosetRepresentatives_of_injective
      v w hExt pi hpi0 hpiBij.1
  have honeLI : LinearIndependent k
      (fun _ : Unit ↦ IsLocalRing.residue W (1 : W)) := by
    rw [linearIndependent_unique_iff]
    simp
  have hprodQ :=
    ramificationInvariants_valueCosets_mul_residueLifts_linearIndependent_arbitrary
      v w hExt pi hpiDistinct (fun _ : Unit ↦ (1 : W)) honeLI
  have hfiniteQ : Finite Q :=
    (hprodQ.comp (fun q ↦ (q, ())) (by
      intro q r hqr
      exact congrArg Prod.fst hqr)).finite
  let : Finite Q := hfiniteQ
  let : Fintype Q := Fintype.ofFinite Q

  let J := Module.Free.ChooseBasisIndex k ell
  let beta : Basis J k ell := Module.Free.chooseBasis k ell
  let omega : J → W := fun j ↦
    Classical.choose (IsLocalRing.residue_surjective (beta j))
  have homega : ∀ j, IsLocalRing.residue W (omega j) = beta j := by
    intro j
    exact Classical.choose_spec (IsLocalRing.residue_surjective (beta j))
  have homegaLI : LinearIndependent k
      (fun j ↦ IsLocalRing.residue W (omega j)) := by
    rw [show (fun j ↦ IsLocalRing.residue W (omega j)) = beta from
      funext homega]
    exact beta.linearIndependent
  let piOne : Unit → L := fun _ ↦ 1
  have hpiOne : DistinctExponentialValueCosetRepresentatives v w piOne := by
    refine ⟨by intro; simp [piOne], ?_⟩
    intro a b hab
    exact (hab (Subsingleton.elim a b)).elim
  have hprodJ :=
    ramificationInvariants_valueCosets_mul_residueLifts_linearIndependent_arbitrary
      v w hExt piOne hpiOne omega homegaLI
  have hfiniteJ : Finite J :=
    (hprodJ.comp (fun j ↦ ((), j)) (by
      intro a b hab
      exact congrArg Prod.snd hab)).finite
  let : Finite J := hfiniteJ
  let : Fintype J := Fintype.ofFinite J

  exact ramificationInvariants_fundamental_inequality_of_representatives
    v w hExt pi hpi0 hpiBij omega beta homega

theorem ramificationInvariants_fundamental_identity_of_discrete_of_separable
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hvdisc : LubinTate.Valuations.DiscreteExponentialValuation v)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    Module.finrank K L =
      exponentialRamificationIndex v w * exponentialResidueDegree v w hExt := by
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let Vv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v
  let Wv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := exponentialValuationRingMap v w hExt
  let : IsLocalHom i :=
    exponentialValuationRingMap_isLocalHom v w hExt
  let algVW : Algebra V W := i.toAlgebra
  let : Algebra V W := algVW
  let : SMul V W := algVW.toSMul
  let algVL : Algebra V L := ((algebraMap K L).comp V.subtype).toAlgebra
  let : Algebra V L := algVL
  let : SMul V L := algVL.toSMul
  let : SMul W L := (inferInstance : Algebra W L).toSMul
  let : SMul V K := (inferInstance : Algebra V K).toSMul
  let : IsScalarTower V W L := IsScalarTower.of_algebraMap_eq
    (R := V) (S := W) (A := L) (by
      intro x
      rfl)
  let : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq
    (R := V) (S := K) (A := L) (by
      intro x
      rfl)
  have hclosure : Wv.toSubring = (integralClosure Vv L).toSubring :=
    exponentialValuationSubring_eq_integralClosure_of_henselian
      v w hExt hhens
  have hclosureSubring : W = (integralClosure V L).toSubring := by
    change W = (integralClosure V L).toSubring at hclosure
    exact hclosure
  let : IsIntegralClosure W V L :=
    isIntegralClosure_of_subring_eq V W hclosureSubring
  let : IsDiscreteValuationRing V :=
    LubinTate.Valuations.discreteExponentialValuationSubring_isDiscreteValuationRing hvdisc
  let : IsFractionRing V K := by
    change IsFractionRing Vv K
    have hfr : IsFractionRing Vv.valuation.valuationSubring K :=
      (Valuation.valuationSubring.integers
        (v := Vv.valuation)).isFractionRing
    rw [Vv.valuationSubring_valuation] at hfr
    exact hfr
  let : IsFractionRing W L := by
    change IsFractionRing Wv L
    have hfr : IsFractionRing Wv.valuation.valuationSubring L :=
      (Valuation.valuationSubring.integers
        (v := Wv.valuation)).isFractionRing
    rw [Wv.valuationSubring_valuation] at hfr
    exact hfr
  let : IsDedekindDomain V := inferInstance
  let : Module.Finite V W := IsIntegralClosure.finite V K L W
  let : IsDedekindDomain W :=
    IsIntegralClosure.isDedekindDomain V K L W
  have hWnotField : ¬ IsField W := by
    intro hfield
    let : Field W := hfield.toField
    obtain ⟨s, hs, _hvalues, pi, hpival⟩ := hvdisc
    have hpi0 : pi ≠ 0 :=
      LubinTate.Valuations.discretePrimeElement_ne_zero_of_value v hpival
    let piV : V :=
      LubinTate.Valuations.discretePrimeElementInValuationSubring v hs.le hpival
    have hpiV0 : piV ≠ 0 := by
      intro hzero
      exact hpi0 (congrArg Subtype.val hzero)
    have hi : Function.Injective i := by
      intro a b hab
      apply Subtype.ext
      exact (algebraMap K L).injective (congrArg Subtype.val hab)
    have hiPi0 : i piV ≠ 0 := by
      simpa using hi.ne hpiV0
    have hiPiUnit : IsUnit (i piV) := isUnit_iff_ne_zero.mpr hiPi0
    have hzero :=
      LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit w hiPiUnit
    have hvalue : w ((((i piV : W)) : L)) = (s : WithTop ℝ) := by
      change w (algebraMap K L pi) = (s : WithTop ℝ)
      rw [hExt, hpival]
    rw [hvalue] at hzero
    have hs0 : s = 0 :=
      WithTop.coe_eq_coe.mp (by simpa using hzero)
    exact (ne_of_gt hs) hs0
  let : IsNoetherianRing W := inferInstance
  let : IsDiscreteValuationRing W :=
    ((IsDiscreteValuationRing.TFAE W hWnotField).out 3 1).mp
      (show IsDedekindDomain W from inferInstance)
  have hideal :
      Ideal.ramificationIdx'
          (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W) *
        (IsLocalRing.maximalIdeal W).inertiaDeg V = Module.finrank K L := by
    classical
    have := FaithfulSMul.of_field_isFractionRing V W K L
    have hp := IsDiscreteValuationRing.not_a_field V
    have hprimes := IsLocalRing.primesOver_eq (A := W) hp
    have hq (q : (IsLocalRing.maximalIdeal V).primesOver W) :
        (q : Ideal W) = IsLocalRing.maximalIdeal W :=
      Set.mem_singleton_iff.mp (hprimes ▸ q.property)
    let : Unique ((IsLocalRing.maximalIdeal V).primesOver W) :=
      { default :=
          ⟨IsLocalRing.maximalIdeal W, hprimes ▸ Set.mem_singleton _⟩
        uniq := fun q =>
          Subtype.ext (Set.mem_singleton_iff.mp (hprimes ▸ q.property)) }
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp,
      IsFractionRing.finrank_eq V K W L]
    simpa only [show algebraMap V W = i from rfl, Fintype.sum_unique, hq] using
      (Ideal.sum_ramification_inertia_eq_finrank
        (IsLocalRing.maximalIdeal V) W)
  rw [exponentialRamificationIndex_eq_ideal_ramificationIdx v w hExt hvdisc,
    exponentialResidueDegree_eq_ideal_inertiaDeg v w hExt]
  exact hideal.symm

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Complete
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_of_complete
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch) := by
  intro f gbar hbar hprimitive hfactor hcoprime
  obtain ⟨G, H, hGH, hGdegree, hGresidue, hHresidue⟩ :=
    henselFactorization_complete_exists_factorization
      v hcomplete hnonarch hprimitive hfactor hcoprime
  have hproduct : gbar * hbar ≠ 0 := by
    rw [← hfactor]
    exact hprimitive
  have hgbar : gbar ≠ 0 := left_ne_zero_of_mul hproduct
  have hhbar : hbar ≠ 0 := right_ne_zero_of_mul hproduct
  have hG : G ≠ 0 := by
    intro hzero
    subst G
    simp at hGresidue
    exact hgbar hGresidue.symm
  have hH : H ≠ 0 := by
    intro hzero
    subst H
    simp at hHresidue
    exact hhbar hHresidue.symm
  have hdegree :
      H.natDegree = f.natDegree - gbar.natDegree := by
    rw [hGH, Polynomial.natDegree_mul hG hH, hGdegree,
      Nat.add_sub_cancel_left]
  exact ⟨G, H, hGdegree, hdegree.le, hGH, hGresidue, hHresidue⟩

theorem henselianValuation_of_complete
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation := by
  rw [henselianValuation_iff_henselFactorization v hnonarch]
  exact henselFactorization_of_complete v hcomplete hnonarch

end Valuations
end AlgebraicNumberTheory

end
end

