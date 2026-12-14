import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book030AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book031AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book032Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book033LocalField

-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.FiniteNormExtension
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

private abbrev finiteStandardRealAbsoluteValue : AbsoluteValue ℝ ℝ :=
  NormedField.toAbsoluteValue ℝ

private abbrev finiteStandardComplexAbsoluteValue : AbsoluteValue ℂ ℝ :=
  NormedField.toAbsoluteValue ℂ

private theorem finiteRpowUniformSpaceEq
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (AbsoluteValue.rpow v s hs0 hs1).uniformSpace =
      v.uniformSpace := by
  apply le_antisymm
  · exact
      ((AbsoluteValue.hasBasis_uniformity
        (AbsoluteValue.rpow v s hs0 hs1)).le_basis_iff
          (AbsoluteValue.hasBasis_uniformity v)).2 (by
        intro ε hε
        refine ⟨ε ^ s, Real.rpow_pos_of_pos hε s, ?_⟩
        intro p hp
        change v (p.2 - p.1) ^ s < ε ^ s at hp
        exact (Real.rpow_lt_rpow_iff (v.nonneg _) (le_of_lt hε) hs0).1 hp)
  · exact
      ((AbsoluteValue.hasBasis_uniformity v).le_basis_iff
        (AbsoluteValue.hasBasis_uniformity
          (AbsoluteValue.rpow v s hs0 hs1))).2 (by
        intro ε hε
        refine ⟨ε ^ s⁻¹, Real.rpow_pos_of_pos hε s⁻¹, ?_⟩
        intro p hp
        change v (p.2 - p.1) < ε ^ s⁻¹ at hp
        change v (p.2 - p.1) ^ s < ε
        have hpow :
            v (p.2 - p.1) ^ s < (ε ^ s⁻¹) ^ s :=
          Real.rpow_lt_rpow (v.nonneg _) hp hs0
        have hεpow : (ε ^ s⁻¹) ^ s = ε := by
          rw [← Real.rpow_mul (le_of_lt hε) s⁻¹ s,
            inv_mul_cancel₀ hs0.ne', Real.rpow_one]
        simpa [hεpow] using hpow)

private theorem finiteRpowCompleteIff
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsCompleteForAbsoluteValue
        (AbsoluteValue.rpow v s hs0 hs1) ↔
      IsCompleteForAbsoluteValue v := by
  dsimp [IsCompleteForAbsoluteValue]
  rw [finiteRpowUniformSpaceEq v s hs0 hs1]

private theorem finiteStandardComplete
    (F : Type*) [NormedField F] [CompleteSpace F] :
    IsCompleteForAbsoluteValue (NormedField.toAbsoluteValue F) := by
  apply (absoluteValueCompleteness_completeSpace_withAbs_iff_complete _).1
  let e : WithAbs (NormedField.toAbsoluteValue F) ≃ᵢ F :=
    { toEquiv := (WithAbs.equiv _).toEquiv
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        simp only [dist_eq_norm_sub, WithAbs.norm_eq_apply_ofAbs,
          WithAbs.ofAbs_sub]
        rfl }
  exact e.completeSpace

private theorem finiteStandardRealComplete :
    IsCompleteForAbsoluteValue finiteStandardRealAbsoluteValue :=
  finiteStandardComplete ℝ

private theorem finiteStandardComplexComplete :
    IsCompleteForAbsoluteValue finiteStandardComplexAbsoluteValue :=
  finiteStandardComplete ℂ

private theorem finiteStandardRealRpowComplete
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsCompleteForAbsoluteValue
      (AbsoluteValue.rpow
        finiteStandardRealAbsoluteValue s hs0 hs1) :=
  (finiteRpowCompleteIff
    finiteStandardRealAbsoluteValue s hs0 hs1).2
    finiteStandardRealComplete

private theorem finiteStandardComplexRpowComplete
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsCompleteForAbsoluteValue
      (AbsoluteValue.rpow
        finiteStandardComplexAbsoluteValue s hs0 hs1) :=
  (finiteRpowCompleteIff
    finiteStandardComplexAbsoluteValue s hs0 hs1).2
    finiteStandardComplexComplete

private theorem finiteStandardComplexExtendsReal
    (x : ℝ) :
    finiteStandardComplexAbsoluteValue (algebraMap ℝ ℂ x) =
      finiteStandardRealAbsoluteValue x := by
  change ‖(algebraMap ℝ ℂ x)‖ = ‖x‖
  simp

private theorem finiteCompAlgEquivComplete
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ)
    (hwcomplete : IsCompleteForAbsoluteValue w) :
    IsCompleteForAbsoluteValue
      (AbsoluteValue.compAlgEquiv e w) :=
  (absoluteValueCompleteness_completeSpace_withAbs_iff_complete _).1
    (AbsoluteValue.compAlgEquiv_complete e w
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue w hwcomplete))

private theorem finiteRealAlgEquivRealUniqueRpowExtension
    {L : Type*} [Field L] [Algebra ℝ L] (e : L ≃ₐ[ℝ] ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ x : ℝ, w (algebraMap ℝ L x) =
      finiteStandardRealAbsoluteValue x ^ s) :
    w = AbsoluteValue.rpow
      (AbsoluteValue.compAlgEquiv
        e finiteStandardRealAbsoluteValue)
      s hs0 hs1 := by
  ext x
  have hx : x = algebraMap ℝ L (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℝ L (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx, hw]
  exact congrArg (fun t : ℝ => t ^ s)
    (AbsoluteValue.compAlgEquiv_extends_apply e
      finiteStandardRealAbsoluteValue finiteStandardRealAbsoluteValue
      (fun x => rfl) (e x)).symm

private theorem finiteRealAlgEquivComplexUniqueRpowExtension
    {L : Type*} [Field L] [Algebra ℝ L] (e : L ≃ₐ[ℝ] ℂ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ x : ℝ, w (algebraMap ℝ L x) =
      finiteStandardRealAbsoluteValue x ^ s) :
    w = AbsoluteValue.rpow
      (AbsoluteValue.compAlgEquiv
        e finiteStandardComplexAbsoluteValue)
      s hs0 hs1 := by
  let : Algebra ℝ (WithAbs w) := inferInstance
  let e' : WithAbs w ≃ₐ[ℝ] ℂ :=
    (WithAbs.algEquiv ℝ w).trans e
  have hnorm :
      ∀ r : ℝ, ‖algebraMap ℝ (WithAbs w) r‖ = ‖r‖ ^ s := by
    intro r
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.algebraMap_right_apply]
    change w (algebraMap ℝ L r) =
      finiteStandardRealAbsoluteValue r ^ s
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

private theorem finiteComplexAlgEquivComplexUniqueRpowExtension
    {L : Type*} [Field L] [Algebra ℂ L] (e : L ≃ₐ[ℂ] ℂ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ z : ℂ, w (algebraMap ℂ L z) =
      finiteStandardComplexAbsoluteValue z ^ s) :
    w = AbsoluteValue.rpow
      (AbsoluteValue.compAlgEquiv
        e finiteStandardComplexAbsoluteValue)
      s hs0 hs1 := by
  ext x
  have hx : x = algebraMap ℂ L (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℂ L (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx, hw]
  exact congrArg (fun t : ℝ => t ^ s)
    (AbsoluteValue.compAlgEquiv_extends_apply e
      finiteStandardComplexAbsoluteValue finiteStandardComplexAbsoluteValue
      (fun z => rfl) (e x)).symm

private theorem finiteNormExtension_real_self_normFormulaValue_eq_standard
    (x : ℝ) :
    finiteExtensionNormFormulaValue (K := ℝ) (L := ℝ)
      finiteStandardRealAbsoluteValue x =
      finiteStandardRealAbsoluteValue x := by
  rw [finiteExtensionNormFormulaValue, Module.finrank_self ℝ]
  simp

private theorem finiteNormExtension_complex_self_normFormulaValue_eq_standard
    (z : ℂ) :
    finiteExtensionNormFormulaValue (K := ℂ) (L := ℂ)
      finiteStandardComplexAbsoluteValue z =
      finiteStandardComplexAbsoluteValue z := by
  rw [finiteExtensionNormFormulaValue, Module.finrank_self ℂ]
  simp

private theorem finiteNormExtension_real_complex_normFormulaValue_eq_standard
    (z : ℂ) :
    finiteExtensionNormFormulaValue (K := ℝ) (L := ℂ)
      finiteStandardRealAbsoluteValue z =
      finiteStandardComplexAbsoluteValue z := by
  rw [finiteExtensionNormFormulaValue, Algebra.norm_complex_apply,
    Complex.finrank_real_complex]
  change ‖Complex.normSq z‖ ^ (1 / (2 : ℝ)) = ‖z‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg z),
    Complex.normSq_eq_norm_sq]
  rw [show (1 / (2 : ℝ)) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (norm_nonneg z)
    (by norm_num : (2 : ℕ) ≠ 0)

private theorem finiteNormExtension_finite_normFormulaValue_rpow
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (x : L) :
    finiteExtensionNormFormulaValue
        (AbsoluteValue.rpow v s hs0 hs1) x =
      finiteExtensionNormFormulaValue v x ^ s := by
  rw [finiteExtensionNormFormulaValue, finiteExtensionNormFormulaValue]
  simp only [AbsoluteValue.rpow_apply]
  let a : ℝ := v (Algebra.norm K x)
  have ha : 0 ≤ a := v.nonneg _
  change (a ^ s) ^ (1 / (Module.finrank K L : ℝ)) =
    (a ^ (1 / (Module.finrank K L : ℝ))) ^ s
  rw [← Real.rpow_mul ha s (1 / (Module.finrank K L : ℝ)),
    ← Real.rpow_mul ha (1 / (Module.finrank K L : ℝ)) s]
  rw [mul_comm s (1 / (Module.finrank K L : ℝ))]

private theorem finiteNormExtension_finite_normFormulaValue_algEquiv
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E]
    [FiniteDimensional K L] [FiniteDimensional K E]
    (v : AbsoluteValue K ℝ) (e : L ≃ₐ[K] E) (x : L) :
    finiteExtensionNormFormulaValue v x =
      finiteExtensionNormFormulaValue v (e x) := by
  rw [finiteExtensionNormFormulaValue, finiteExtensionNormFormulaValue]
  rw [Algebra.norm_eq_of_algEquiv e x]
  rw [e.toLinearEquiv.finrank_eq]

private theorem finiteNormExtension_real_self_normFormulaValue_eq_rpow
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (x : ℝ) :
    finiteExtensionNormFormulaValue (K := ℝ) (L := ℝ)
      (AbsoluteValue.rpow
        finiteStandardRealAbsoluteValue s hs0 hs1) x =
      finiteStandardRealAbsoluteValue x ^ s := by
  rw [finiteNormExtension_finite_normFormulaValue_rpow]
  rw [finiteNormExtension_real_self_normFormulaValue_eq_standard]

private theorem finiteNormExtension_complex_self_normFormulaValue_eq_rpow
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (z : ℂ) :
    finiteExtensionNormFormulaValue (K := ℂ) (L := ℂ)
      (AbsoluteValue.rpow
        finiteStandardComplexAbsoluteValue s hs0 hs1) z =
      finiteStandardComplexAbsoluteValue z ^ s := by
  rw [finiteNormExtension_finite_normFormulaValue_rpow]
  rw [finiteNormExtension_complex_self_normFormulaValue_eq_standard]

private theorem finiteNormExtension_real_complex_normFormulaValue_eq_rpow
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (z : ℂ) :
    finiteExtensionNormFormulaValue (K := ℝ) (L := ℂ)
      (AbsoluteValue.rpow
        finiteStandardRealAbsoluteValue s hs0 hs1) z =
      finiteStandardComplexAbsoluteValue z ^ s := by
  rw [finiteNormExtension_finite_normFormulaValue_rpow]
  rw [finiteNormExtension_real_complex_normFormulaValue_eq_standard]

private abbrev finiteWithAbsNontriviallyNormedField
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    NontriviallyNormedField (WithAbs v) :=
  NontriviallyNormedField.ofNormNeOne
    (by
      rcases hv with ⟨x, hx0, hx1⟩
      refine ⟨WithAbs.toAbs v x, ?_, ?_⟩
      · intro hx
        apply hx0
        simpa using congrArg (WithAbs.equiv v) hx
      · simpa [WithAbs.norm_eq_apply_ofAbs] using hx1)

private instance finiteWithAbsAlgebraIsAlgebraic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (v : AbsoluteValue K ℝ) :
    Algebra.IsAlgebraic (WithAbs v) L := by
  exact Algebra.IsAlgebraic.tower_top
    (K := K) (L := WithAbs v) (A := L)

private theorem finiteWithAbsIsUltrametricDist
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    IsUltrametricDist (WithAbs v) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ?_
  intro x y
  simpa [WithAbs.norm_eq_apply_ofAbs] using
    (LubinTate.Valuations.strong_triangle_of_nonarchimedean v hnonarch
      (WithAbs.equiv v x) (WithAbs.equiv v y))

private theorem finiteSpectralNormExtendsBase
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (x : K) :
    spectralNorm (WithAbs v) L (algebraMap K L x) = v x := by
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  simpa [WithAbs.algebraMap_left_apply, WithAbs.norm_eq_apply_ofAbs] using
    (spectralNorm_extends
      (K := WithAbs v) (L := L) ((WithAbs.equiv v).symm x))

private theorem finiteSpectralNormStrongTriangle
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (x y : L) :
    spectralNorm (WithAbs v) L (x + y) ≤
      max (spectralNorm (WithAbs v) L x)
        (spectralNorm (WithAbs v) L y) := by
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  exact isNonarchimedean_spectralNorm
    (K := WithAbs v) (L := L) x y

private theorem finiteSpectralNormEqZeroIff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    spectralNorm (WithAbs v) L x = 0 ↔ x = 0 := by
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  constructor
  · intro hx
    exact eq_zero_of_map_spectralNorm_eq_zero
      (K := WithAbs v) (L := L) hx
      (Algebra.IsAlgebraic.isAlgebraic x)
  · intro hx
    rw [hx]
    exact spectralNorm_zero (K := WithAbs v) (L := L)

private theorem finiteSpectralNormMul
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x y : L) :
    spectralNorm (WithAbs v) L (x * y) =
      spectralNorm (WithAbs v) L x *
        spectralNorm (WithAbs v) L y := by
  let : NontriviallyNormedField (WithAbs v) :=
    finiteWithAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  simpa [spectralAlgNorm_def] using
    (spectralAlgNorm_mul (K := WithAbs v) (L := L) x y)

private theorem finiteBaseIsNonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    IsNonarchimedean (v : K → ℝ) :=
  (LubinTate.Valuations.strong_triangle_iff_isNonarchimedean v).1
    (LubinTate.Valuations.strong_triangle_of_nonarchimedean v hnonarch)

private noncomputable def finiteSpectralExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) : AbsoluteValue L ℝ :=
  AbsoluteValue.spectralExtension v
    (completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete)
    (finiteBaseIsNonarchimedean v hnonarch) hv

private theorem finiteSpectralExtension_extends_base
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : K) :
    finiteSpectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv (algebraMap K L x) = v x := by
  simpa [finiteSpectralExtension] using
    (AbsoluteValue.spectralExtension_extends
      (K := K) (L := L) v
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete)
      (finiteBaseIsNonarchimedean v hnonarch) hv x)

private theorem finiteSpectralNormCompleteSpace
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    letI : NontriviallyNormedField (WithAbs v) :=
      finiteWithAbsNontriviallyNormedField v hv
    letI : Algebra (WithAbs v) L :=
      WithAbs.algebraLeft L v
    letI : CompleteSpace (WithAbs v) :=
      completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
    letI : IsUltrametricDist (WithAbs v) :=
      finiteWithAbsIsUltrametricDist v hnonarch
    letI : Algebra.IsAlgebraic (WithAbs v) L :=
      finiteWithAbsAlgebraIsAlgebraic v
    @CompleteSpace L (spectralNorm.uniformSpace (WithAbs v) L) := by
  let : NontriviallyNormedField (WithAbs v) :=
    finiteWithAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  infer_instance

private theorem finiteSpectralExtensionComplete
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    IsCompleteForAbsoluteValue
      (finiteSpectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv) := by
  let : NontriviallyNormedField (WithAbs v) :=
    finiteWithAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  apply (absoluteValueCompleteness_completeSpace_withAbs_iff_complete _).1
  let : NormedField L :=
    spectralNorm.normedField (WithAbs v) L
  let : CompleteSpace L :=
    finiteSpectralNormCompleteSpace
      (K := K) (L := L) v hcomplete hnonarch hv
  let e :
      WithAbs (finiteSpectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv) ≃ᵢ L :=
    { toEquiv := (WithAbs.equiv _).toEquiv
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        simp only [dist_eq_norm_sub, WithAbs.norm_eq_apply_ofAbs,
          WithAbs.ofAbs_sub]
        rfl }
  exact e.completeSpace

private theorem finiteSpectralNormEqMinpolyCoeffZeroRpow
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : L) :
    spectralNorm (WithAbs v) L x =
      v ((minpoly K x).coeff 0) ^
        (1 / ((minpoly K x).natDegree : ℝ)) := by
  let : NontriviallyNormedField (WithAbs v) :=
    finiteWithAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hminpoly :
      (minpoly K x).map (WithAbs.equiv v).symm =
        minpoly (WithAbs v) x := by
    apply minpoly.map_eq_of_equiv_equiv
      (f := (WithAbs.equiv v).symm)
      (g := RingEquiv.refl L)
    ext a
    simp [WithAbs.algebraMap_left_apply]
  have hs :=
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow
      (K := WithAbs v) (L := L) x
  rw [← hminpoly] at hs
  simpa [WithAbs.norm_eq_apply_ofAbs] using hs

private theorem finiteSpectralExtensionEqMinpolyCoeffZeroRpow
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : L) :
    finiteSpectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv x =
      v ((minpoly K x).coeff 0) ^
        (1 / ((minpoly K x).natDegree : ℝ)) :=
  finiteSpectralNormEqMinpolyCoeffZeroRpow
    v hcomplete hnonarch hv x

private theorem finiteNormExtension_abs_norm_eq_minpoly_coeff_zero_pow_relfinrank
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    v (Algebra.norm K x) =
      v ((minpoly K x).coeff 0) ^
        (Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L) := by
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  rw [Algebra.norm_eq_norm_adjoin K x, map_pow]
  have hgen :
      Algebra.norm K (IntermediateField.AdjoinSimple.gen K x) =
        (-1 : K) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0 := by
    simpa [IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, IntermediateField.adjoin.powerBasis_dim]
      using
        (Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
          (IntermediateField.adjoin.powerBasis hxint))
  rw [hgen, v.map_mul, v.map_pow, AbsoluteValue.map_neg]
  simp

private theorem finiteNatPowRpowInvMulCancel
    {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (a ^ n) ^ (1 / ((m * n : ℕ) : ℝ)) = a ^ (1 / (m : ℝ)) := by
  by_cases ha0 : a = 0
  · have hmn_ne : ((m * n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)
    have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hm
    rw [ha0, zero_pow (Nat.ne_of_gt hn),
      Real.zero_rpow (one_div_ne_zero hmn_ne),
      Real.zero_rpow (one_div_ne_zero hm_ne)]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h => ha0 h.symm)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]
    have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hm
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn
    congr 1
    field_simp [hm_ne, hn_ne]
    norm_num [Nat.cast_mul, mul_comm]

private theorem finiteNatPowRpowInvMulCancelLeft
    {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (a ^ m) ^ (1 / ((m * n : ℕ) : ℝ)) = a ^ (1 / (n : ℝ)) := by
  simpa [Nat.mul_comm] using
    (finiteNatPowRpowInvMulCancel (a := a) ha (m := n) (n := m) hn hm)

private theorem finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : L) :
    finiteExtensionNormFormulaValue v x =
      finiteSpectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv x := by
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let E : IntermediateField K L := IntermediateField.adjoin K ({x} : Set L)
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional hxint
  let : FiniteDimensional E L := FiniteDimensional.right K E L
  have hd_pos : 0 < (minpoly K x).natDegree :=
    minpoly.natDegree_pos hxint
  have hr_pos : 0 < Module.finrank E L :=
    Module.finrank_pos (R := E) (M := L)
  rw [finiteExtensionNormFormulaValue,
    finiteNormExtension_abs_norm_eq_minpoly_coeff_zero_pow_relfinrank,
    finiteSpectralExtensionEqMinpolyCoeffZeroRpow]
  rw [← Module.finrank_mul_finrank K E L,
    IntermediateField.adjoin.finrank hxint]
  exact finiteNatPowRpowInvMulCancel
    (v.nonneg ((minpoly K x).coeff 0)) hd_pos hr_pos

theorem finiteNormExtension_finite_normFormulaValue_strong_triangle
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x y : L) :
    finiteExtensionNormFormulaValue v (x + y) ≤
      max (finiteExtensionNormFormulaValue v x)
        (finiteExtensionNormFormulaValue v y) := by
  rw [finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
      v hcomplete hnonarch hv (x + y),
    finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
      v hcomplete hnonarch hv x,
    finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
      v hcomplete hnonarch hv y]
  simpa [finiteSpectralExtension, AbsoluteValue.spectralExtension] using
    finiteSpectralNormStrongTriangle v hnonarch x y

noncomputable def finiteNormExtension_finite_normFormulaAbsoluteValue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) : AbsoluteValue L ℝ := by
  refine
    { toFun :=
        finiteExtensionNormFormulaValue v
      map_mul' := ?proofMapmul, nonneg' := ?proofNonneg, eq_zero' := ?proofEqzero, add_le' := ?proofAddle }
  case proofMapmul =>
    intro x y
    rw [finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
        v hcomplete hnonarch hv (x * y),
      finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
        v hcomplete hnonarch hv x,
      finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
        v hcomplete hnonarch hv y]
    exact (finiteSpectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv).map_mul x y
  case proofNonneg =>
    intro x
    exact finiteExtensionNormFormulaValue_nonneg v x
  case proofEqzero =>
    intro x
    rw [finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
      v hcomplete hnonarch hv x]
    exact (finiteSpectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv).eq_zero' x
  case proofAddle =>
    intro x y
    have hstrong :=
      finiteNormExtension_finite_normFormulaValue_strong_triangle
        v hcomplete hnonarch hv x y
    have hx_nonneg : 0 ≤ finiteExtensionNormFormulaValue v x :=
      finiteExtensionNormFormulaValue_nonneg v x
    have hy_nonneg : 0 ≤ finiteExtensionNormFormulaValue v y :=
      finiteExtensionNormFormulaValue_nonneg v y
    exact hstrong.trans
      (max_le
        (le_add_of_nonneg_right hy_nonneg)
        (le_add_of_nonneg_left hx_nonneg))

theorem finiteNormExtension_finite_normFormulaAbsoluteValue_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : L) :
    finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv x =
      finiteExtensionNormFormulaValue v x :=
  rfl

private theorem finiteNormExtension_finite_normFormulaAbsoluteValue_eq_spectralAbsoluteValue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv =
      finiteSpectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv := by
  ext x
  exact finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
    v hcomplete hnonarch hv x

theorem finiteNormExtension_finite_normFormulaAbsoluteValue_extends_base
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : K) :
    finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv (algebraMap K L x) = v x := by
  rw [finiteNormExtension_finite_normFormulaAbsoluteValue_eq_spectralAbsoluteValue
    v hcomplete hnonarch hv]
  exact finiteSpectralExtension_extends_base
    (K := K) (L := L) v hcomplete hnonarch hv x

theorem finiteNormExtension_finite_normFormulaAbsoluteValue_complete
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    IsCompleteForAbsoluteValue
      (finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
        v hcomplete hnonarch hv) := by
  rw [finiteNormExtension_finite_normFormulaAbsoluteValue_eq_spectralAbsoluteValue
    v hcomplete hnonarch hv]
  exact finiteSpectralExtensionComplete
    (K := K) (L := L) v hcomplete hnonarch hv

theorem finiteNormExtension_unique_extension_finite_normFormulaAbsoluteValue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial)
    (w : AbsoluteValue L ℝ)
    (hw_ext : ∀ x : K, w (algebraMap K L x) = v x) :
    w = finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv := by
  rw [finiteNormExtension_finite_normFormulaAbsoluteValue_eq_spectralAbsoluteValue
    v hcomplete hnonarch hv]
  simpa [finiteSpectralExtension] using
    (AbsoluteValue.eq_spectralExtension_of_extends
      (K := K) (L := L) v
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete)
      (finiteBaseIsNonarchimedean v hnonarch) hv w hw_ext)

structure FiniteNormExtensionFiniteExtensionResult
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) where

  extension : AbsoluteValue L ℝ

  extends_base : ∀ x : K, extension (algebraMap K L x) = v x

  unique :
    ∀ w : AbsoluteValue L ℝ,
      (∀ x : K, w (algebraMap K L x) = v x) → w = extension

  norm_formula : ∀ x : L, extension x = finiteExtensionNormFormulaValue v x

  complete_extension : IsCompleteForAbsoluteValue extension

theorem FiniteNormExtensionFiniteExtensionResult.ext_unique
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    {v : AbsoluteValue K ℝ}
    (R S : FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) v) :
    R = S := by
  cases R with
  | mk extensionR extendsBaseR uniqueR normFormulaR completeR =>
      cases S with
      | mk extensionS extendsBaseS uniqueS normFormulaS completeS =>
          have hExtension : extensionS = extensionR :=
            uniqueR extensionS extendsBaseS
          subst extensionS
          rfl

private noncomputable def finiteNormExtension_real_finite_rpow_extension
    {L : Type*} [Field L] [Algebra ℝ L]
    [FiniteDimensional ℝ L]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    FiniteNormExtensionFiniteExtensionResult (K := ℝ) (L := L)
      (AbsoluteValue.rpow
        finiteStandardRealAbsoluteValue s hs0 hs1) :=
  Classical.choice <| by
    rcases Real.nonempty_algEquiv_or L with hreal | hcomplex
    · rcases hreal with ⟨e⟩
      exact ⟨
        { extension :=
            AbsoluteValue.rpow
              (AbsoluteValue.compAlgEquiv
                e finiteStandardRealAbsoluteValue)
              s hs0 hs1
          extends_base := by
            intro x
            simp only [AbsoluteValue.rpow_apply]
            rw [AbsoluteValue.compAlgEquiv_extends_apply e
              finiteStandardRealAbsoluteValue
              finiteStandardRealAbsoluteValue (fun x => rfl) x]
          unique :=
            finiteRealAlgEquivRealUniqueRpowExtension
              e s hs0 hs1
          norm_formula := by
            intro x
            calc
              AbsoluteValue.rpow
                  (AbsoluteValue.compAlgEquiv
                    e finiteStandardRealAbsoluteValue)
                  s hs0 hs1 x
                  = finiteStandardRealAbsoluteValue (e x) ^ s := rfl
              _ = finiteExtensionNormFormulaValue (K := ℝ) (L := ℝ)
                    (AbsoluteValue.rpow
                      finiteStandardRealAbsoluteValue s hs0 hs1) (e x) := by
                    exact (finiteNormExtension_real_self_normFormulaValue_eq_rpow
                      s hs0 hs1 (e x)).symm
              _ = finiteExtensionNormFormulaValue (K := ℝ) (L := L)
                    (AbsoluteValue.rpow
                      finiteStandardRealAbsoluteValue s hs0 hs1) x := by
                    exact (finiteNormExtension_finite_normFormulaValue_algEquiv
                      (AbsoluteValue.rpow
                        finiteStandardRealAbsoluteValue s hs0 hs1) e x).symm
          complete_extension := by
            exact (finiteRpowCompleteIff
              (AbsoluteValue.compAlgEquiv
                e finiteStandardRealAbsoluteValue)
              s hs0 hs1).2
              (finiteCompAlgEquivComplete e
                finiteStandardRealAbsoluteValue
                finiteStandardRealComplete) }⟩
    · rcases hcomplex with ⟨e⟩
      exact ⟨
        { extension :=
            AbsoluteValue.rpow
              (AbsoluteValue.compAlgEquiv
                e finiteStandardComplexAbsoluteValue)
              s hs0 hs1
          extends_base := by
            intro x
            simp only [AbsoluteValue.rpow_apply]
            rw [AbsoluteValue.compAlgEquiv_extends_apply e
              finiteStandardComplexAbsoluteValue
              finiteStandardRealAbsoluteValue
              finiteStandardComplexExtendsReal x]
          unique :=
            finiteRealAlgEquivComplexUniqueRpowExtension
              e s hs0 hs1
          norm_formula := by
            intro x
            calc
              AbsoluteValue.rpow
                  (AbsoluteValue.compAlgEquiv
                    e finiteStandardComplexAbsoluteValue)
                  s hs0 hs1 x
                  = finiteStandardComplexAbsoluteValue (e x) ^ s := rfl
              _ = finiteExtensionNormFormulaValue (K := ℝ) (L := ℂ)
                    (AbsoluteValue.rpow
                      finiteStandardRealAbsoluteValue s hs0 hs1) (e x) := by
                    exact (finiteNormExtension_real_complex_normFormulaValue_eq_rpow
                      s hs0 hs1 (e x)).symm
              _ = finiteExtensionNormFormulaValue (K := ℝ) (L := L)
                    (AbsoluteValue.rpow
                      finiteStandardRealAbsoluteValue s hs0 hs1) x := by
                    exact (finiteNormExtension_finite_normFormulaValue_algEquiv
                      (AbsoluteValue.rpow
                        finiteStandardRealAbsoluteValue s hs0 hs1) e x).symm
          complete_extension := by
            exact (finiteRpowCompleteIff
              (AbsoluteValue.compAlgEquiv
                e finiteStandardComplexAbsoluteValue)
              s hs0 hs1).2
              (finiteCompAlgEquivComplete e
                finiteStandardComplexAbsoluteValue
                finiteStandardComplexComplete) }⟩

private noncomputable def finiteNormExtension_complex_finite_rpow_extension
    {L : Type*} [Field L] [Algebra ℂ L]
    [FiniteDimensional ℂ L]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    FiniteNormExtensionFiniteExtensionResult (K := ℂ) (L := L)
      (AbsoluteValue.rpow
        finiteStandardComplexAbsoluteValue s hs0 hs1) := by
  letI : Algebra.IsIntegral ℂ L := Algebra.IsAlgebraic.isIntegral
  let e0 : ℂ ≃ₐ[ℂ] L :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ L)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L))
  let e : L ≃ₐ[ℂ] ℂ := e0.symm
  exact
    { extension :=
        AbsoluteValue.rpow
          (AbsoluteValue.compAlgEquiv
            e finiteStandardComplexAbsoluteValue)
          s hs0 hs1
      extends_base := by
        intro z
        simp only [AbsoluteValue.rpow_apply]
        rw [AbsoluteValue.compAlgEquiv_extends_apply e
          finiteStandardComplexAbsoluteValue
          finiteStandardComplexAbsoluteValue (fun z => rfl) z]
      unique :=
        finiteComplexAlgEquivComplexUniqueRpowExtension
          e s hs0 hs1
      norm_formula := by
        intro x
        calc
          AbsoluteValue.rpow
              (AbsoluteValue.compAlgEquiv
                e finiteStandardComplexAbsoluteValue)
              s hs0 hs1 x
              = finiteStandardComplexAbsoluteValue (e x) ^ s := rfl
          _ = finiteExtensionNormFormulaValue (K := ℂ) (L := ℂ)
                (AbsoluteValue.rpow
                  finiteStandardComplexAbsoluteValue s hs0 hs1) (e x) := by
                exact (finiteNormExtension_complex_self_normFormulaValue_eq_rpow
                  s hs0 hs1 (e x)).symm
          _ = finiteExtensionNormFormulaValue (K := ℂ) (L := L)
                (AbsoluteValue.rpow
                  finiteStandardComplexAbsoluteValue s hs0 hs1) x := by
                exact (finiteNormExtension_finite_normFormulaValue_algEquiv
                  (AbsoluteValue.rpow
                    finiteStandardComplexAbsoluteValue s hs0 hs1) e x).symm
      complete_extension := by
        exact (finiteRpowCompleteIff
          (AbsoluteValue.compAlgEquiv
            e finiteStandardComplexAbsoluteValue)
          s hs0 hs1).2
          (finiteCompAlgEquivComplete e
            finiteStandardComplexAbsoluteValue
            finiteStandardComplexComplete) }

private theorem finiteIsAlgebraicOfBaseRingEquiv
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

private theorem finiteNormExtension_finiteDimensional_of_base_ringEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : K ≃+* E) :
    letI : Algebra E L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    FiniteDimensional E L := by
  let : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
  let : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  have : IsScalarTower E K L :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      simp [RingHom.algebraMap_toAlgebra])
  let e : K ≃ₐ[E] E := AlgEquiv.ofRingEquiv (f := σ) (by
    intro r
    simp [RingHom.algebraMap_toAlgebra])
  have : Module.Finite E K := Module.Finite.equiv e.symm.toLinearEquiv
  exact FiniteDimensional.trans E K L

private theorem finiteNormExtension_finite_normFormulaValue_base_ringEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : K ≃+* E)
    (vK : AbsoluteValue K ℝ) (vE : AbsoluteValue E ℝ)
    (hvσ : ∀ x : K, vE (σ x) = vK x)
    (x : L) :
    letI : Algebra E L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    letI : FiniteDimensional E L :=
      finiteNormExtension_finiteDimensional_of_base_ringEquiv (K := K)
        (E := E) (L := L) σ
    finiteExtensionNormFormulaValue (K := E) (L := L) vE x =
      finiteExtensionNormFormulaValue (K := K) (L := L) vK x := by
  let : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
  let : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  have : IsScalarTower E K L :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      simp [RingHom.algebraMap_toAlgebra])
  let e : K ≃ₐ[E] E := AlgEquiv.ofRingEquiv (f := σ) (by
    intro r
    simp [RingHom.algebraMap_toAlgebra])
  have : Module.Finite E K := Module.Finite.equiv e.symm.toLinearEquiv
  have : FiniteDimensional E L := FiniteDimensional.trans E K L
  have hfinEK : Module.finrank E K = 1 := by
    rw [e.toLinearEquiv.finrank_eq]
    simp
  have hfin : Module.finrank K L = Module.finrank E L := by
    have hmul := Module.finrank_mul_finrank E K L
    rwa [hfinEK, one_mul] at hmul
  have he : (algebraMap E L).comp σ.toRingHom = algebraMap K L := by
    ext x
    simp [RingHom.algebraMap_toAlgebra]
  have hnorm : Algebra.norm E x = σ (Algebra.norm K x) :=
    (Algebra.norm_eq_of_ringEquiv σ he x).symm
  rw [finiteExtensionNormFormulaValue, finiteExtensionNormFormulaValue]
  rw [hnorm, hvσ, ← hfin]

private noncomputable def finiteNormExtension_finiteExtensionResult_base_ringEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (σ : K ≃+* E) (vK : AbsoluteValue K ℝ) (vE : AbsoluteValue E ℝ)
    (hvσ : ∀ x : K, vE (σ x) = vK x)
    (R :
      letI : Algebra E L :=
        RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
      letI : FiniteDimensional E L :=
        finiteNormExtension_finiteDimensional_of_base_ringEquiv
          (K := K) (E := E) (L := L) σ
      FiniteNormExtensionFiniteExtensionResult (K := E) (L := L) vE) :
    FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) vK := by
  letI : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  letI : FiniteDimensional E L :=
    finiteNormExtension_finiteDimensional_of_base_ringEquiv
      (K := K) (E := E) (L := L) σ
  exact
    { extension := R.extension
      extends_base := by
        intro x
        have hbase := R.extends_base (σ x)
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
            simpa using (hvσ (σ.symm z)).symm
      norm_formula := by
        intro x
        calc
          R.extension x
              = finiteExtensionNormFormulaValue (K := E) (L := L) vE x :=
                R.norm_formula x
          _ = finiteExtensionNormFormulaValue (K := K) (L := L) vK x := by
                exact finiteNormExtension_finite_normFormulaValue_base_ringEquiv
                  (K := K) (E := E) (L := L) σ vK vE hvσ x
      complete_extension := R.complete_extension }

noncomputable def finiteNormExtension_nonarchimedean_finite_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) v where
  extension :=
    finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv
  extends_base :=
    finiteNormExtension_finite_normFormulaAbsoluteValue_extends_base
      (K := K) (L := L) v hcomplete hnonarch hv
  unique :=
    finiteNormExtension_unique_extension_finite_normFormulaAbsoluteValue
      (K := K) (L := L) v hcomplete hnonarch hv
  norm_formula :=
    finiteNormExtension_finite_normFormulaAbsoluteValue_apply
      (K := K) (L := L) v hcomplete hnonarch hv
  complete_extension :=
    finiteNormExtension_finite_normFormulaAbsoluteValue_complete
      (K := K) (L := L) v hcomplete hnonarch hv

noncomputable def finiteNormExtension_archimedean_finite_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (harch : LubinTate.Valuations.ArchimedeanAbsoluteValue v) :
    FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) v :=
  Classical.choice <| by
  classical
  have harchStandard : ¬ IsNonarchimedean (v : K → ℝ) := by
    intro hnonarch
    exact harch ((AbsoluteValue.isNonarchimedean_iff_bounded_nat v).1 hnonarch)
  let : CharZero K :=
    AbsoluteValue.charZero_of_not_isNonarchimedean v harchStandard
  rcases AbsoluteValue.ostrowski_of_complete v
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete)
      harchStandard with
    ⟨s, hs0, hs1, hbranch⟩
  rcases hbranch with hreal | hcomplex
  · rcases hreal with ⟨σ, hσ⟩
    let : Algebra ℝ K := RingHom.toAlgebra σ.symm.toRingHom
    let : Algebra ℝ L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    have : Algebra.IsAlgebraic ℝ L :=
      finiteIsAlgebraicOfBaseRingEquiv (K := K) (E := ℝ)
        (L := L) σ
    have : FiniteDimensional ℝ L :=
      finiteNormExtension_finiteDimensional_of_base_ringEquiv (K := K) (E := ℝ)
        (L := L) σ
    let R := finiteNormExtension_real_finite_rpow_extension (L := L) s hs0 hs1
    exact ⟨
      finiteNormExtension_finiteExtensionResult_base_ringEquiv
        (K := K) (E := ℝ) (L := L) σ v
        (AbsoluteValue.rpow
          finiteStandardRealAbsoluteValue s hs0 hs1)
        (fun x => (hσ x).symm) R⟩
  · rcases hcomplex with ⟨σ, hσ⟩
    let : Algebra ℂ K := RingHom.toAlgebra σ.symm.toRingHom
    let : Algebra ℂ L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    have : Algebra.IsAlgebraic ℂ L :=
      finiteIsAlgebraicOfBaseRingEquiv (K := K) (E := ℂ)
        (L := L) σ
    have : FiniteDimensional ℂ L :=
      finiteNormExtension_finiteDimensional_of_base_ringEquiv (K := K) (E := ℂ)
        (L := L) σ
    let R := finiteNormExtension_complex_finite_rpow_extension (L := L) s hs0 hs1
    exact ⟨
      finiteNormExtension_finiteExtensionResult_base_ringEquiv
        (K := K) (E := ℂ) (L := L) σ v
        (AbsoluteValue.rpow
          finiteStandardComplexAbsoluteValue s hs0 hs1)
        (fun x => (hσ x).symm) R⟩

noncomputable def finiteNormExtension_finite_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hv : v.IsNontrivial) :
    FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) v := by
  by_cases hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v
  · exact finiteNormExtension_nonarchimedean_finite_extension
      v hcomplete hnonarch hv
  · exact finiteNormExtension_archimedean_finite_extension
      v hcomplete hnonarch

end Valuations
end AlgebraicNumberTheory

end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.NormalBasisGaloisAction
section
namespace LocalClassFieldTheory

open LocalFieldTheory

open CyclicCohomology

noncomputable section

universe uG uA u

open scoped ValuativeRel
open IsNonarchimedeanLocalField
open CyclicCohomology.ProfiniteCohomology.Herbrand

abbrev subgroupMulDistribMulActionOfStable
    (G : Type uG) (A : Type uA) [Group G] [CommGroup A]
    [MulDistribMulAction G A] (V : Subgroup A)
    (hstable : ∀ (g : G) (a : A), a ∈ V → g • a ∈ V) :
    MulDistribMulAction G V where
  smul g a := ⟨g • (a : A), hstable g a a.2⟩
  one_smul := by
    intro a
    apply Subtype.ext
    exact one_smul G (a : A)
  mul_smul := by
    intro g h a
    apply Subtype.ext
    exact mul_smul g h (a : A)
  smul_mul := by
    intro g a b
    apply Subtype.ext
    exact MulDistribMulAction.smul_mul g (a : A) (b : A)
  smul_one := by
    intro g
    apply Subtype.ext
    exact MulDistribMulAction.smul_one g

theorem quotientActionOfSubgroupStable
    (G : Type uG) (A : Type uA) [Group G] [CommGroup A]
    [MulDistribMulAction G A] (V : Subgroup A)
    (hstable : ∀ (g : G) (a : A), a ∈ V → g • a ∈ V) :
    MulAction.QuotientAction G V where
  inv_mul_mem g a b hab := by
    have hsmul : g • (a⁻¹ * b) ∈ V := hstable g (a⁻¹ * b) hab
    simpa [MulDistribMulAction.smul_mul, map_inv] using hsmul

abbrev quotientMulDistribMulActionOfSubgroupStable
    (G : Type uG) (A : Type uA) [Group G] [CommGroup A]
    [MulDistribMulAction G A] (V : Subgroup A)
    (hstable : ∀ (g : G) (a : A), a ∈ V → g • a ∈ V) :
    MulDistribMulAction G (A ⧸ V) := by
  letI : MulAction.QuotientAction G V :=
    quotientActionOfSubgroupStable G A V hstable
  exact
    { smul := (· • ·)
      one_smul := one_smul G
      mul_smul := mul_smul
      smul_mul := by
        intro g x y
        refine Quotient.inductionOn₂' x y ?_
        intro a b
        exact congrArg QuotientGroup.mk
          (MulDistribMulAction.smul_mul g a b)
      smul_one := by
        intro g
        exact congrArg QuotientGroup.mk
          (MulDistribMulAction.smul_one g) }

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem galoisGroup_apply_mem_chosenBaseUniformizerPow_chosenNormalBasisIntegerLattice
    (n : Nat) (sigma : Gal(L / K)) {x : L}
    (hx : x ∈ chosenBaseUniformizerPowSubmodule K L n
      (chosenNormalBasisIntegerLattice K L)) :
    sigma x ∈ chosenBaseUniformizerPowSubmodule K L n
      (chosenNormalBasisIntegerLattice K L) := by
  rcases (mem_chosenBaseUniformizerPowSubmodule_iff
      (K := K) (L := L) n (chosenNormalBasisIntegerLattice K L) x).1 hx with
    ⟨y, hy, rfl⟩
  refine (mem_chosenBaseUniformizerPowSubmodule_iff
      (K := K) (L := L) n (chosenNormalBasisIntegerLattice K L) _).2
    ⟨sigma y,
      galoisGroup_apply_mem_chosenNormalBasisIntegerLattice
        (K := K) (L := L) sigma hy, ?_⟩
  rw [map_mul]
  change
    algebraMap K L (((chosenIntegerRingUniformizer K ^ n : 𝒪[K]) : K)) *
        sigma y =
      sigma (algebraMap K L
        (((chosenIntegerRingUniformizer K ^ n : 𝒪[K]) : K))) * sigma y
  rw [sigma.commutes]

variable [ValuativeRel L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L]

theorem galoisGroup_smul_mem_chosenNormalBasisPrincipalUnitSet
    (n : Nat) (sigma : Gal(L / K)) {a : 𝒪[L]ˣ}
    (ha : a ∈ chosenNormalBasisPrincipalUnitSet K L n) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    sigma • a ∈ chosenNormalBasisPrincipalUnitSet K L n := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  rw [mem_chosenNormalBasisPrincipalUnitSet_iff] at ha ⊢
  have hstable :=
    galoisGroup_apply_mem_chosenBaseUniformizerPow_chosenNormalBasisIntegerLattice
      (K := K) (L := L) n sigma ha
  simpa [galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure_smul,
    map_sub, map_one] using hstable

abbrev chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
    (n : Nat) (V : Subgroup 𝒪[L]ˣ)
    (hV : (V : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n) :
    MulDistribMulAction (Gal(L / K)) V := by
  letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  exact subgroupMulDistribMulActionOfStable (Gal(L / K)) 𝒪[L]ˣ V
    (by
      intro sigma a ha
      change sigma • (a : 𝒪[L]ˣ) ∈ (V : Set 𝒪[L]ˣ)
      rw [hV]
      exact galoisGroup_smul_mem_chosenNormalBasisPrincipalUnitSet
        (K := K) (L := L) n sigma (hV ▸ ha))

@[simp]
theorem chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction_smul
    (n : Nat) (V : Subgroup 𝒪[L]ˣ)
    (hV : (V : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n)
    (sigma : Gal(L / K)) (a : V) :
    letI := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction K L n V hV
    ((sigma • a : V) : 𝒪[L]ˣ) =
      letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      sigma • (a : 𝒪[L]ˣ) :=
  rfl

@[simp]
theorem chosenNormalBasisPrincipalUnitSubgroup_tateNorm_coe
    (n : Nat) (V : Subgroup 𝒪[L]ˣ)
    (hV : (V : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n)
    (a : V) :
    letI := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction K L n V hV
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    ((tateNorm (Gal(L / K)) V a : V) : 𝒪[L]ˣ) =
      tateNorm (Gal(L / K)) 𝒪[L]ˣ (a : 𝒪[L]ˣ) := by
  let := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction K L n V hV
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  unfold tateNorm
  change V.subtype (∏ g : Gal(L / K), g • a) =
    ∏ g : Gal(L / K), g • (a : 𝒪[L]ˣ)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro g _hg
  rfl

@[simp]
theorem chosenNormalBasisPrincipalUnitSubgroup_sigmaMinusOne_coe
    (n : Nat) (V : Subgroup 𝒪[L]ˣ)
    (hV : (V : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n)
    (sigma : Gal(L / K)) (a : V) :
    letI := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction K L n V hV
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    ((sigmaMinusOne (Gal(L / K)) V sigma a : V) : 𝒪[L]ˣ) =
      sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ sigma (a : 𝒪[L]ˣ) := by
  let := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction K L n V hV
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  rfl

abbrev chosenNormalBasisIntegerUnitsQuotMulDistribMulAction
    (n : Nat) (V : Subgroup 𝒪[L]ˣ)
    (hV : (V : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n) :
    MulDistribMulAction (Gal(L / K)) (𝒪[L]ˣ ⧸ V) := by
  letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  exact quotientMulDistribMulActionOfSubgroupStable
    (Gal(L / K)) 𝒪[L]ˣ V (by
      intro sigma a ha
      change a ∈ (V : Set 𝒪[L]ˣ) at ha
      change sigma • a ∈ (V : Set 𝒪[L]ˣ)
      rw [hV] at ha ⊢
      exact galoisGroup_smul_mem_chosenNormalBasisPrincipalUnitSet
        (K := K) (L := L) n sigma ha)

def chosenNormalBasisPrincipalUnitSubgroupInclusion
    (V : Subgroup 𝒪[L]ˣ) : V →* 𝒪[L]ˣ :=
  V.subtype

@[simp]
theorem chosenNormalBasisPrincipalUnitSubgroupInclusion_apply
    (V : Subgroup 𝒪[L]ˣ) (a : V) :
    chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) V a = a :=
  rfl

def chosenNormalBasisIntegerUnitsQuotientMap
    (V : Subgroup 𝒪[L]ˣ) : 𝒪[L]ˣ →* (𝒪[L]ˣ ⧸ V) :=
  QuotientGroup.mk' V

@[simp]
theorem chosenNormalBasisIntegerUnitsQuotientMap_apply
    (V : Subgroup 𝒪[L]ˣ) (a : 𝒪[L]ˣ) :
    chosenNormalBasisIntegerUnitsQuotientMap (L := L) V a =
      QuotientGroup.mk a :=
  rfl

theorem chosenNormalBasisPrincipalUnitSubgroupInclusion_equivariant
    (n : Nat) (V : Subgroup 𝒪[L]ˣ)
    (hV : (V : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n)
    (sigma : Gal(L / K)) (a : V) :
    letI := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction K L n V hV
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) V (sigma • a) =
      sigma • chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) V a :=
  rfl

theorem chosenNormalBasisIntegerUnitsQuotientMap_equivariant
    (n : Nat) (V : Subgroup 𝒪[L]ˣ)
    (hV : (V : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n)
    (sigma : Gal(L / K)) (a : 𝒪[L]ˣ) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := chosenNormalBasisIntegerUnitsQuotMulDistribMulAction K L n V hV
    chosenNormalBasisIntegerUnitsQuotientMap (L := L) V (sigma • a) =
      sigma • chosenNormalBasisIntegerUnitsQuotientMap (L := L) V a := by
  rfl

theorem chosenNormalBasisPrincipalUnitSubgroupInclusion_injective
    (V : Subgroup 𝒪[L]ˣ) :
    Function.Injective (chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) V) :=
  Subtype.val_injective

theorem chosenNormalBasisIntegerUnitsQuotientMap_surjective
    (V : Subgroup 𝒪[L]ˣ) :
    Function.Surjective (chosenNormalBasisIntegerUnitsQuotientMap (L := L) V) :=
  QuotientGroup.mk'_surjective V

theorem chosenNormalBasisPrincipalUnitSubgroupInclusion_range_eq_ker_quotient
    (V : Subgroup 𝒪[L]ˣ) :
    MonoidHom.range (chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) V) =
      MonoidHom.ker (chosenNormalBasisIntegerUnitsQuotientMap (L := L) V) := by
  ext a
  change (∃ v : V, (v : 𝒪[L]ˣ) = a) ↔ QuotientGroup.mk' V a = 1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact v.2
  · intro ha
    exact ⟨⟨a, ha⟩, rfl⟩

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ValueGroupCohomology
section
namespace LocalClassFieldTheory

open LocalFieldTheory

open CyclicCohomology

noncomputable section

open scoped BigOperators

universe u

open CyclicCohomology.ProfiniteCohomology.Herbrand

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

theorem galoisGroupValueGroup_tateNorm_toAdd (a : Multiplicative Int) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    Multiplicative.toAdd
        (tateNorm (Gal(L / K)) (Multiplicative Int) a) =
      (Fintype.card (Gal(L / K)) : Int) * Multiplicative.toAdd a := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  have hnorm : tateNorm (Gal(L / K)) (Multiplicative Int) a =
      a ^ Fintype.card (Gal(L / K)) := by
    simp only [tateNorm, galoisGroupValueGroupMulDistribMulAction_smul,
      Finset.prod_const, Finset.card_univ]
  simpa only [toAdd_pow, nsmul_eq_mul] using
    congrArg Multiplicative.toAdd hnorm

def galoisGroupValueGroupFixedToZModHom :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    fixedSubgroup (Gal(L / K)) (Multiplicative Int) →*
      Multiplicative (ZMod (Fintype.card (Gal(L / K)))) := by
  letI := galoisGroupValueGroupMulDistribMulAction K L
  exact
    { toFun := fun x => Multiplicative.ofAdd
        ((Multiplicative.toAdd (x : Multiplicative Int) : Int) :
          ZMod (Fintype.card (Gal(L / K))))
      map_one' := by simp
      map_mul' := by
        intro x y
        simp }

theorem galoisGroupValueGroupFixedToZModHom_surjective :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    Function.Surjective (galoisGroupValueGroupFixedToZModHom K L) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  intro y
  rcases ZMod.intCast_surjective (Multiplicative.toAdd y) with ⟨z, hz⟩
  let x : fixedSubgroup (Gal(L / K)) (Multiplicative Int) :=
    ⟨Multiplicative.ofAdd z, by intro σ; rfl⟩
  refine ⟨x, ?_⟩
  rw [show galoisGroupValueGroupFixedToZModHom K L x =
      Multiplicative.ofAdd
        ((z : Int) : ZMod (Fintype.card (Gal(L / K)))) by rfl]
  exact congrArg Multiplicative.ofAdd hz

theorem galoisGroupValueGroupFixedToZModHom_ker :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    MonoidHom.ker (galoisGroupValueGroupFixedToZModHom K L) =
      (tateNormSubgroup (Gal(L / K)) (Multiplicative Int)).subgroupOf
        (fixedSubgroup (Gal(L / K)) (Multiplicative Int)) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have hx0 :
        ((Multiplicative.toAdd (x : Multiplicative Int) : Int) :
          ZMod (Fintype.card (Gal(L / K)))) = 0 := by
      exact congrArg Multiplicative.toAdd hx
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hx0 with ⟨z, hz⟩
    change (x : Multiplicative Int) ∈
      tateNormSubgroup (Gal(L / K)) (Multiplicative Int)
    refine ⟨Multiplicative.ofAdd z, ?_⟩
    have htoAdd :
        Multiplicative.toAdd
            (tateNorm (Gal(L / K)) (Multiplicative Int)
              (Multiplicative.ofAdd z)) =
          Multiplicative.toAdd (x : Multiplicative Int) := by
      rw [galoisGroupValueGroup_tateNorm_toAdd]
      exact hz.symm
    exact congrArg Multiplicative.ofAdd htoAdd
  · intro hx
    change (x : Multiplicative Int) ∈
      tateNormSubgroup (Gal(L / K)) (Multiplicative Int) at hx
    rcases hx with ⟨z, hz⟩
    rw [tateNormHom_apply] at hz
    exact congrArg Multiplicative.ofAdd (by
      change
        ((Multiplicative.toAdd (x : Multiplicative Int) : Int) :
            ZMod (Fintype.card (Gal(L / K)))) = 0
      rw [← hz, galoisGroupValueGroup_tateNorm_toAdd]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      exact ⟨Multiplicative.toAdd z, rfl⟩)

noncomputable def galoisGroupValueGroupHerbrandH0MulEquivZMod :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    HerbrandH0 (Gal(L / K)) (Multiplicative Int) ≃*
      Multiplicative (ZMod (Fintype.card (Gal(L / K)))) := by
  letI := galoisGroupValueGroupMulDistribMulAction K L
  exact
    (HerbrandH0.equiv
      (G := Gal(L / K)) (A := Multiplicative Int)).trans
      ((QuotientGroup.quotientMulEquivOfEq
        (galoisGroupValueGroupFixedToZModHom_ker K L).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective
          (galoisGroupValueGroupFixedToZModHom K L)
          (galoisGroupValueGroupFixedToZModHom_surjective K L)))

theorem galoisGroupValueGroupHerbrandH0Finite :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    Finite (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  exact Finite.of_equiv
    (Multiplicative (ZMod (Fintype.card (Gal(L / K)))))
    (galoisGroupValueGroupHerbrandH0MulEquivZMod K L).symm.toEquiv

theorem galoisGroupValueGroup_herbrandH0_card :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    letI := galoisGroupValueGroupHerbrandH0Finite K L
    Nat.card (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) =
      Fintype.card (Gal(L / K)) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  rw [Nat.card_congr (galoisGroupValueGroupHerbrandH0MulEquivZMod K L).toEquiv]
  simp

theorem galoisGroupValueGroup_herbrandH0_card_eq_finrank [IsGalois K L] :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    letI := galoisGroupValueGroupHerbrandH0Finite K L
    Nat.card (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) =
      Module.finrank K L := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  rw [galoisGroupValueGroup_herbrandH0_card K L]
  exact Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L)

theorem galoisGroupValueGroup_normKernelSubgroup_eq_bot :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    normKernelSubgroup (Gal(L / K)) (Multiplicative Int) = ⊥ := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_bot]
    exact congrArg Multiplicative.ofAdd (by
      change Multiplicative.toAdd (x : Multiplicative Int) = 0
      have hnorm :
          (Fintype.card (Gal(L / K)) : Int) *
              Multiplicative.toAdd (x : Multiplicative Int) = 0 := by
        rw [← galoisGroupValueGroup_tateNorm_toAdd K L]
        exact congrArg Multiplicative.toAdd hx
      exact (mul_eq_zero.mp hnorm).resolve_left (by
        exact_mod_cast Fintype.card_ne_zero))
  · exact bot_le

theorem galoisGroupValueGroupHerbrandHMinusOneFinite
    (σ : Gal(L / K)) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    Finite
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) σ) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  have : Subsingleton
      (normKernelSubgroup (Gal(L / K)) (Multiplicative Int)) := by
    rw [galoisGroupValueGroup_normKernelSubgroup_eq_bot K L]
    infer_instance
  let : Subsingleton
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) σ) :=
    ⟨fun q =>
      HerbrandHMinusOne.inductionOn σ
        (motive := fun q => ∀ r, q = r) q fun x r =>
          HerbrandHMinusOne.inductionOn σ
            (motive := fun r => HerbrandHMinusOne.mk σ x = r) r fun y =>
              congrArg (fun z => HerbrandHMinusOne.mk σ z)
                (Subsingleton.elim x y)⟩
  exact Finite.of_injective
    (fun _ : HerbrandHMinusOne (Gal(L / K))
      (Multiplicative Int) σ => false)
    (fun x y _ => Subsingleton.elim x y)

theorem galoisGroupValueGroup_herbrandHMinusOne_card_eq_one
    (σ : Gal(L / K)) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    letI := galoisGroupValueGroupHerbrandHMinusOneFinite K L σ
    Nat.card
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) σ) = 1 := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  have : Subsingleton
      (normKernelSubgroup (Gal(L / K)) (Multiplicative Int)) := by
    rw [galoisGroupValueGroup_normKernelSubgroup_eq_bot K L]
    infer_instance
  let : Subsingleton
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) σ) :=
    ⟨fun q =>
      HerbrandHMinusOne.inductionOn σ
        (motive := fun q => ∀ r, q = r) q fun x r =>
          HerbrandHMinusOne.inductionOn σ
            (motive := fun r => HerbrandHMinusOne.mk σ x = r) r fun y =>
              congrArg (fun z => HerbrandHMinusOne.mk σ z)
                (Subsingleton.elim x y)⟩
  exact Nat.card_unique

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ValuationHerbrand
section
namespace LocalClassFieldTheory

open LocalFieldTheory

open CyclicCohomology

noncomputable section

open scoped ValuativeRel
open CyclicCohomology.ProfiniteCohomology.Herbrand
open IsNonarchimedeanLocalField

variable (K L : Type) [Field K] [ValuativeRel K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure (ValuativeRel.valuation L).integer
    (ValuativeRel.valuation K).integer L]

omit [FiniteDimensional K L] in

theorem valuationHerbrand_shortExact :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    letI := galoisGroupValueGroupMulDistribMulAction K L
    (∀ (σ : Gal(L / K)) (x : (ValuativeRel.valuation L).integerˣ),
        integerUnitsToFieldUnits L (σ • x) =
          σ • integerUnitsToFieldUnits L x) ∧
      (∀ (σ : Gal(L / K)) (x : Lˣ),
        valuationUnitsMulHom L (σ • x) =
          σ • valuationUnitsMulHom L x) ∧
      (∀ x : Lˣ, valuationUnitsMulHom L x = 1 ↔
        ∃ y : (ValuativeRel.valuation L).integerˣ,
          integerUnitsToFieldUnits L y = x) ∧
      Function.Injective (integerUnitsToFieldUnits L) ∧
      Function.Surjective (valuationUnitsMulHom L) := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  let := galoisGroupValueGroupMulDistribMulAction K L
  exact ⟨integerUnitsToFieldUnits_galoisGroup_equivariant K L,
    valuationUnitsMulHom_galoisGroup_equivariant K L,
    valuationUnitsMulHom_eq_one_iff_exists_integerUnit L,
    integerUnitsToFieldUnits_injective L,
    valuationUnitsMulHom_surjective L⟩

omit [ValuativeRel K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure (ValuativeRel.valuation L).integer
      (ValuativeRel.valuation K).integer L] in

theorem galoisGroupValueGroup_herbrandQuotientDefined
    (g : Gal(L / K)) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    HerbrandQuotientDefined (Gal(L / K)) (Multiplicative Int) g := by
  exact ⟨galoisGroupValueGroupHerbrandH0Finite K L,
    galoisGroupValueGroupHerbrandHMinusOneFinite K L g⟩

theorem valuationHerbrand_multiplicativity_of_integerUnits_defined
    (g : Gal(L / K))
    (hg : ∀ σ : Gal(L / K), σ ∈ Subgroup.zpowers g)
    (hU :
      letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      HerbrandQuotientDefined (Gal(L / K))
        (ValuativeRel.valuation L).integerˣ g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    letI := galoisGroupValueGroupMulDistribMulAction K L
    let hZ : HerbrandQuotientDefined (Gal(L / K)) (Multiplicative Int) g :=
      galoisGroupValueGroup_herbrandQuotientDefined K L g
    ∃ hField : HerbrandQuotientDefined (Gal(L / K)) Lˣ g,
      @herbrandQuotient (Gal(L / K)) Lˣ _ _ _
          (galoisGroupFieldUnitsMulDistribMulAction K L) g hField.1 hField.2 =
        @herbrandQuotient (Gal(L / K))
            (ValuativeRel.valuation L).integerˣ _ _ _
            (galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L)
            g hU.1 hU.2 *
          @herbrandQuotient (Gal(L / K)) (Multiplicative Int) _ _ _
            (galoisGroupValueGroupMulDistribMulAction K L) g hZ.1 hZ.2 := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  let := galoisGroupValueGroupMulDistribMulAction K L
  let hZ : HerbrandQuotientDefined (Gal(L / K)) (Multiplicative Int) g :=
    galoisGroupValueGroup_herbrandQuotientDefined K L g
  let hseq := valuationHerbrand_shortExact K L
  let hField := herbrandQuotientDefined_middle_of_left_right
    (G := Gal(L / K))
    (A := (ValuativeRel.valuation L).integerˣ)
    (B := Lˣ) (C := Multiplicative Int)
    (integerUnitsToFieldUnits L) (valuationUnitsMulHom L)
    hseq.1 hseq.2.1 hseq.2.2.1 hseq.2.2.2.1 hseq.2.2.2.2
    g hg hU hZ
  refine ⟨hField, ?_⟩
  let : Finite
      (HerbrandH0 (Gal(L / K)) (ValuativeRel.valuation L).integerˣ) := hU.1
  let : Finite
      (HerbrandHMinusOne (Gal(L / K))
        (ValuativeRel.valuation L).integerˣ g) := hU.2
  let : Finite (HerbrandH0 (Gal(L / K)) Lˣ) := hField.1
  let : Finite (HerbrandHMinusOne (Gal(L / K)) Lˣ g) := hField.2
  let : Finite
      (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) := hZ.1
  let : Finite
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) g) := hZ.2
  exact herbrandQuotient_multiplicative_of_shortExact
    (G := Gal(L / K))
    (A := (ValuativeRel.valuation L).integerˣ)
    (B := Lˣ) (C := Multiplicative Int)
    (integerUnitsToFieldUnits L) (valuationUnitsMulHom L)
    hseq.1 hseq.2.1 hseq.2.2.1 hseq.2.2.2.1 hseq.2.2.2.2
    g hg

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.FieldUnitsHerbrand
section
namespace LocalClassFieldTheory
open CyclicCohomology

open LocalFieldTheory

noncomputable section

open scoped ValuativeRel
open CyclicCohomology.ProfiniteCohomology.Herbrand
open IsNonarchimedeanLocalField

variable (K L : Type) [Field K] [ValuativeRel K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure (ValuativeRel.valuation L).integer
    (ValuativeRel.valuation K).integer L]

omit [IsGalois K L] in

theorem unitsTateH0FiniteOfIntegerUnitsHerbrand
    (g : Gal(L / K))
    (hg : ∀ σ : Gal(L / K), σ ∈ Subgroup.zpowers g)
    (hU :
      letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      HerbrandQuotientDefined (Gal(L / K))
        (ValuativeRel.valuation L).integerˣ g) :
    Finite (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  let := galoisGroupValueGroupMulDistribMulAction K L
  obtain ⟨hField, _⟩ :=
    valuationHerbrand_multiplicativity_of_integerUnits_defined K L g hg hU
  let : Finite (HerbrandH0 (Gal(L / K)) Lˣ) := hField.1
  exact Finite.of_equiv (HerbrandH0 (Gal(L / K)) Lˣ)
    (herbrandH0EquivTateCohomologyZero K L)

theorem fieldUnits_tate_card_of_integerUnits_herbrand_eq_one
    (g : Gal(L / K))
    (hg : ∀ σ : Gal(L / K), σ ∈ Subgroup.zpowers g)
    (hU :
      letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      HerbrandQuotientDefined (Gal(L / K))
        (ValuativeRel.valuation L).integerˣ g)
    (hU_one :
      letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      @herbrandQuotient (Gal(L / K))
          (ValuativeRel.valuation L).integerˣ _ _ _
          (galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L)
          g hU.1 hU.2 = 1) :
    letI := unitsTateH0FiniteOfIntegerUnitsHerbrand K L g hg hU
    Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) = Module.finrank K L ∧
      Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) = 1 := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  let := galoisGroupValueGroupMulDistribMulAction K L
  let hZ : HerbrandQuotientDefined
      (Gal(L / K)) (Multiplicative Int) g :=
    galoisGroupValueGroup_herbrandQuotientDefined K L g
  rcases valuationHerbrand_multiplicativity_of_integerUnits_defined
      K L g hg hU with ⟨hField, hmult⟩
  let : Finite (HerbrandH0 (Gal(L / K)) Lˣ) := hField.1
  let : Finite (HerbrandHMinusOne (Gal(L / K)) Lˣ g) := hField.2
  let : Finite
      (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) := hZ.1
  let : Finite
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) g) := hZ.2
  have hZ0 :
      Nat.card (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) =
        Module.finrank K L :=
    galoisGroupValueGroup_herbrandH0_card_eq_finrank K L
  have hZm1 :
      Nat.card (HerbrandHMinusOne
        (Gal(L / K)) (Multiplicative Int) g) = 1 :=
    galoisGroupValueGroup_herbrandHMinusOne_card_eq_one K L g
  have hZ_one :
      @herbrandQuotient (Gal(L / K)) (Multiplicative Int) _ _ _
          (galoisGroupValueGroupMulDistribMulAction K L) g hZ.1 hZ.2 =
        (Module.finrank K L : ℚ) := by
    rw [herbrandQuotient_eq_card_ratio, hZ0, hZm1]
    simp
  have hm1_actual :
      Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) = 1 :=
    unitsTateHminusOne_card_eq_one K L g hg
  have hm1_field :
      Nat.card (HerbrandHMinusOne (Gal(L / K)) Lˣ g) = 1 := by
    exact (Nat.card_congr
      (herbrandHminusOneEquivUnitsTateHminusOne K L g hg)).trans hm1_actual
  have hField_quotient :
      @herbrandQuotient (Gal(L / K)) Lˣ _ _ _
          (galoisGroupFieldUnitsMulDistribMulAction K L)
          g hField.1 hField.2 = (Module.finrank K L : ℚ) := by
    rw [hmult, hU_one, hZ_one]
    simp
  have h0_field_rat :
      (Nat.card (HerbrandH0 (Gal(L / K)) Lˣ) : ℚ) =
        (Module.finrank K L : ℚ) := by
    rw [← hField_quotient, herbrandQuotient_eq_card_ratio, hm1_field]
    simp
  have h0_field :
      Nat.card (HerbrandH0 (Gal(L / K)) Lˣ) = Module.finrank K L := by
    exact_mod_cast h0_field_rat
  constructor
  · exact
      (Nat.card_congr (herbrandH0EquivTateCohomologyZero K L)).symm.trans h0_field
  · exact hm1_actual

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteIntegralClosure
section
namespace ValuationTheory

noncomputable section

universe u v w

namespace DiscreteValuationField
namespace ValuedExtension

open DiscreteValuationField.Valuation

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]

omit [FiniteDimensional K L] in

theorem CanonicalIntegralClosure.algebraMap_injective
    (base : CompleteDVF.{u, v} K) :
    Function.Injective
      (algebraMap base.valuationSubring
        (integralClosure base.valuationSubring L)) := by
  intro x y hxy
  apply Subtype.ext
  apply FaithfulSMul.algebraMap_injective K L
  exact
    congrArg
      (fun z : integralClosure base.valuationSubring L => (z : L)) hxy

omit [FiniteDimensional K L] in

theorem CanonicalIntegralClosure.faithfulSMul
    (base : CompleteDVF.{u, v} K) :
    FaithfulSMul base.valuationSubring
      (integralClosure base.valuationSubring L) :=
  (faithfulSMul_iff_algebraMap_injective base.valuationSubring
    (integralClosure base.valuationSubring L)).mpr
    (CanonicalIntegralClosure.algebraMap_injective (K := K) (L := L) base)

theorem integralClosure_base_maximal_map_isAdicComplete_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    IsAdicComplete
      (base.maximalIdeal.map
        (algebraMap base.valuationSubring
          (integralClosure base.valuationSubring L)))
      (integralClosure base.valuationSubring L) := by
  let : IsNoetherianRing base.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsIntegrallyClosed base.valuationSubring :=
    base_valuationSubring_isIntegrallyClosed (K := K) base
  let : Module.Finite base.valuationSubring
      (integralClosure base.valuationSubring L) :=
    IsIntegralClosure.finite base.valuationSubring K L
      (integralClosure base.valuationSubring L)
  have : IsAdicComplete base.maximalIdeal base.valuationSubring :=
    base.isAdicComplete
  have hcomplete :
      IsAdicComplete base.maximalIdeal
        (integralClosure base.valuationSubring L) :=
    ValuationTheory.DiscreteValuationField.isAdicComplete_of_moduleFinite
      (I := base.maximalIdeal)
  exact
    (isAdicComplete_map_algebraMap_iff
      (I := base.maximalIdeal)
      (S := integralClosure base.valuationSubring L)).mpr hcomplete

theorem integralClosure_henselianRing_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    HenselianRing (integralClosure base.valuationSubring L)
      (base.maximalIdeal.map
        (algebraMap base.valuationSubring
          (integralClosure base.valuationSubring L))) := by
  let :
      IsAdicComplete
        (base.maximalIdeal.map
          (algebraMap base.valuationSubring
            (integralClosure base.valuationSubring L)))
        (integralClosure base.valuationSubring L) :=
    integralClosure_base_maximal_map_isAdicComplete_of_finite_separable
      (K := K) (L := L) base
  infer_instance

theorem integralClosure_base_maximal_fiber_subsingleton_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    Subsingleton
      (PrimeSpectrum
        (base.maximalIdeal.Fiber (integralClosure base.valuationSubring L))) := by
  let B := integralClosure base.valuationSubring L
  let : IsNoetherianRing base.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsIntegrallyClosed base.valuationSubring :=
    base_valuationSubring_isIntegrallyClosed (K := K) base
  let : Module.Finite base.valuationSubring B :=
    IsIntegralClosure.finite base.valuationSubring K L B
  let : Algebra.QuasiFinite base.valuationSubring B := by
    infer_instance
  let : IsArtinianRing (base.maximalIdeal.Fiber B) := by
    infer_instance
  refine primeSpectrum_subsingleton_of_isArtinianRing_of_idempotents_trivial ?_
  intro e he
  let : HenselianRing B
      (base.maximalIdeal.map (algebraMap base.valuationSubring B)) :=
    integralClosure_henselianRing_of_finite_separable (K := K) (L := L) base
  let : HenselianRing B
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          B →ₐ[base.valuationSubring] base.maximalIdeal.Fiber B) :
          B →+* base.maximalIdeal.Fiber B)) := by
    rw [maximalIdeal_fiber_includeRight_ker_eq_maximalIdeal_map
      (R := base.valuationSubring) (S := B)]
    infer_instance
  let φ : B →+* base.maximalIdeal.Fiber B :=
    (Algebra.TensorProduct.includeRight :
      B →ₐ[base.valuationSubring] base.maximalIdeal.Fiber B)
  have hsurj : Function.Surjective φ := by
    simpa [φ] using
      (maximalIdeal_fiber_includeRight_surjective
        (R := base.valuationSubring) (S := B))
  rcases exists_idempotent_lift_of_surjective_henselianRing_ker
      φ hsurj e he with
    ⟨b, hbidem, hbmap⟩
  let : IsDomain B := by
    change IsDomain (integralClosure base.valuationSubring L)
    infer_instance
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hbidem with rfl | rfl
  · left
    rw [← hbmap]
    simp [φ]
  · right
    rw [← hbmap]
    exact (Algebra.TensorProduct.includeRight :
      B →ₐ[base.valuationSubring] base.maximalIdeal.Fiber B).map_one

theorem integralClosure_isLocalRing_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    IsLocalRing (integralClosure base.valuationSubring L) := by
  let B := integralClosure base.valuationSubring L
  let : Algebra.IsIntegral base.valuationSubring B := by
    change Algebra.IsIntegral base.valuationSubring
      (integralClosure base.valuationSubring L)
    infer_instance
  let : FaithfulSMul base.valuationSubring B :=
    CanonicalIntegralClosure.faithfulSMul (K := K) (L := L) base
  have hNonempty :
      Nonempty (Ideal.primesOver base.maximalIdeal B) := by
    rcases Ideal.exists_maximal_ideal_liesOver_of_isIntegral
        (S := B) base.maximalIdeal with
      ⟨P, hPmax, hPover⟩
    exact ⟨⟨P, hPmax.isPrime, hPover⟩⟩
  let : Subsingleton (PrimeSpectrum (base.maximalIdeal.Fiber B)) :=
    integralClosure_base_maximal_fiber_subsingleton_of_finite_separable
      (K := K) (L := L) base
  have hPrimeSub :
      Subsingleton (Ideal.primesOver base.maximalIdeal B) := by
    constructor
    intro P Q
    let e := PrimeSpectrum.primesOverOrderIsoFiber
      base.valuationSubring B base.maximalIdeal
    exact e.injective (Subsingleton.elim (e P) (e Q))
  rcases hNonempty with ⟨P⟩
  have hPrimesSingleton :
      Ideal.primesOver base.maximalIdeal B = {P.1} := by
    let : Subsingleton (Ideal.primesOver base.maximalIdeal B) := hPrimeSub
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨P.2, ?_⟩
    intro Q hQ
    exact congrArg Subtype.val
      (Subsingleton.elim
        (⟨Q, hQ⟩ : Ideal.primesOver base.maximalIdeal B) P)
  have hPmem : P.1 ∈ Ideal.primesOver base.maximalIdeal B := P.2
  let : Nonempty (MaximalSpectrum B) :=
    ⟨⟨P.1, Ideal.isMaximal_of_mem_primesOver hPmem⟩⟩
  have hMaxSub : Subsingleton (MaximalSpectrum B) := by
    constructor
    intro M N
    apply MaximalSpectrum.ext
    have hMcomap :
        (M.asIdeal.comap (algebraMap base.valuationSubring B)) =
          base.maximalIdeal :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (algebraMap base.valuationSubring B)
          (algebraMap_isIntegral_iff.mpr inferInstance) M.asIdeal)
    have hNcomap :
        (N.asIdeal.comap (algebraMap base.valuationSubring B)) =
          base.maximalIdeal :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (algebraMap base.valuationSubring B)
          (algebraMap_isIntegral_iff.mpr inferInstance) N.asIdeal)
    have hMmem :
        M.asIdeal ∈ Ideal.primesOver base.maximalIdeal B :=
      ⟨M.isMaximal.isPrime, ⟨hMcomap.symm⟩⟩
    have hNmem :
        N.asIdeal ∈ Ideal.primesOver base.maximalIdeal B :=
      ⟨N.isMaximal.isPrime, ⟨hNcomap.symm⟩⟩
    have hMeq : M.asIdeal = P.1 := by
      simpa [hPrimesSingleton] using hMmem
    have hNeq : N.asIdeal = P.1 := by
      simpa [hPrimesSingleton] using hNmem
    exact hMeq.trans hNeq.symm
  exact IsLocalRing.of_singleton_maximalSpectrum

noncomputable def CanonicalIntegralClosure.maximalIdeal
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    Ideal (integralClosure base.valuationSubring L) :=
  letI : IsLocalRing (integralClosure base.valuationSubring L) :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  IsLocalRing.maximalIdeal (integralClosure base.valuationSubring L)

theorem integralClosure_base_maximal_map_le_maximalIdeal_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    base.maximalIdeal.map
        (algebraMap base.valuationSubring
          (integralClosure base.valuationSubring L)) ≤
      CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  change
    base.maximalIdeal.map (algebraMap base.valuationSubring B) ≤
      IsLocalRing.maximalIdeal B
  let : Algebra.IsIntegral base.valuationSubring B := by
    change Algebra.IsIntegral base.valuationSubring
      (integralClosure base.valuationSubring L)
    infer_instance
  have hlocal : IsLocalHom (algebraMap base.valuationSubring B) :=
    (algebraMap_isIntegral_iff.mpr
      (show Algebra.IsIntegral base.valuationSubring B from inferInstance)
    ).isLocalHom
      (CanonicalIntegralClosure.algebraMap_injective (K := K) (L := L) base)
  exact
    ((IsLocalRing.local_hom_TFAE
      (algebraMap base.valuationSubring B)).out 1 3).mp hlocal

omit [FiniteDimensional K L] in

theorem integralClosure_base_maximal_map_ne_bot_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    base.maximalIdeal.map
      (algebraMap base.valuationSubring
        (integralClosure base.valuationSubring L)) ≠ ⊥ := by
  intro hbot
  exact base.maximalIdeal_ne_bot
    ((Ideal.map_eq_bot_iff_of_injective
      (CanonicalIntegralClosure.algebraMap_injective (K := K) (L := L) base)).1
      hbot)

omit [FiniteDimensional K L] in

theorem integralClosure_not_isField_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ¬ IsField (integralClosure base.valuationSubring L) := by
  let B := integralClosure base.valuationSubring L
  let : Algebra.IsIntegral base.valuationSubring B := by
    change Algebra.IsIntegral base.valuationSubring
      (integralClosure base.valuationSubring L)
    infer_instance
  let : FaithfulSMul base.valuationSubring B :=
    CanonicalIntegralClosure.faithfulSMul (K := K) (L := L) base
  intro hB
  have hbase : IsField base.valuationSubring :=
    isField_of_isIntegral_of_isField
      (R := base.valuationSubring) (S := B)
      (FaithfulSMul.algebraMap_injective base.valuationSubring B) hB
  exact IsDiscreteValuationRing.not_isField base.valuationSubring hbase

theorem integralClosure_isDiscreteValuationRing_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    IsDiscreteValuationRing (integralClosure base.valuationSubring L) := by
  let : IsLocalRing (integralClosure base.valuationSubring L) :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsDomain (integralClosure base.valuationSubring L) := by
    infer_instance
  let : IsDedekindDomain (integralClosure base.valuationSubring L) := by
    exact integralClosure.isDedekindDomain base.valuationSubring K L
  let : IsNoetherianRing (integralClosure base.valuationSubring L) := by
    exact integralClosure.isNoetherianRing (A := base.valuationSubring) (K := K) L
  have hnot :
      ¬ IsField (integralClosure base.valuationSubring L) :=
    integralClosure_not_isField_of_finite_separable
      (K := K) (L := L) base
  exact
    ((IsDiscreteValuationRing.TFAE
      (integralClosure base.valuationSubring L) hnot).out 3 1).mp
      (show IsDedekindDomain (integralClosure base.valuationSubring L) from
        inferInstance)

theorem exists_integralClosure_base_maximal_map_eq_maximalIdeal_pow
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ n : ℕ,
      base.maximalIdeal.map
          (algebraMap base.valuationSubring
            (integralClosure base.valuationSubring L)) =
        CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base ^ n := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  change
    ∃ n : ℕ,
      base.maximalIdeal.map (algebraMap base.valuationSubring B) =
        IsLocalRing.maximalIdeal B ^ n
  let : IsDomain B := by
    change IsDomain (integralClosure base.valuationSubring L)
    infer_instance
  let : IsDiscreteValuationRing B :=
    integralClosure_isDiscreteValuationRing_of_finite_separable
      (K := K) (L := L) base
  have hI :
      base.maximalIdeal.map
          (algebraMap base.valuationSubring B) ≠ ⊥ :=
    integralClosure_base_maximal_map_ne_bot_of_finite_separable
      (K := K) (L := L) base
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, hn⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hpi
  refine ⟨n, ?_⟩
  rw [hn, ← Ideal.span_singleton_pow, ← hpi.maximalIdeal_eq]

theorem exists_integralClosure_base_maximal_map_eq_maximalIdeal_pow_pos
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ n : ℕ,
      0 < n ∧
        base.maximalIdeal.map
            (algebraMap base.valuationSubring
              (integralClosure base.valuationSubring L)) =
          CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base ^ n := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  change
    ∃ n : ℕ,
      0 < n ∧
        base.maximalIdeal.map (algebraMap base.valuationSubring B) =
          IsLocalRing.maximalIdeal B ^ n
  obtain ⟨n, hn⟩ :=
    exists_integralClosure_base_maximal_map_eq_maximalIdeal_pow
      (K := K) (L := L) base
  refine ⟨n, ?_, hn⟩
  by_contra hnot
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
  have htop :
      base.maximalIdeal.map (algebraMap base.valuationSubring B) = ⊤ := by
    simpa [hn0] using hn
  have hle :
      base.maximalIdeal.map (algebraMap base.valuationSubring B) ≤
        IsLocalRing.maximalIdeal B :=
    integralClosure_base_maximal_map_le_maximalIdeal_of_finite_separable
      (K := K) (L := L) base
  have htop_le : (⊤ : Ideal B) ≤ IsLocalRing.maximalIdeal B := by
    simpa [htop] using hle
  exact
    (IsLocalRing.maximalIdeal.isMaximal B).ne_top
      (top_le_iff.mp htop_le)

theorem integralClosure_maximalIdeal_isAdicComplete_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    IsAdicComplete
      (CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base)
      (integralClosure base.valuationSubring L) := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  change IsAdicComplete (IsLocalRing.maximalIdeal B) B
  obtain ⟨n, hnpos, hn⟩ :=
    exists_integralClosure_base_maximal_map_eq_maximalIdeal_pow_pos
      (K := K) (L := L) base
  have hmap :
      IsAdicComplete
        (base.maximalIdeal.map (algebraMap base.valuationSubring B)) B :=
    integralClosure_base_maximal_map_isAdicComplete_of_finite_separable
      (K := K) (L := L) base
  let :
      IsAdicComplete ((IsLocalRing.maximalIdeal B) ^ n) B := by
    have hn' :
        base.maximalIdeal.map (algebraMap base.valuationSubring B) =
          IsLocalRing.maximalIdeal B ^ n := by
      simpa [CanonicalIntegralClosure.maximalIdeal] using hn
    simpa [hn'] using hmap
  exact
    isAdicComplete_of_isAdicComplete_pow
      (M := B) (IsLocalRing.maximalIdeal B) hnpos

theorem exists_integralClosure_standard_rankOneDiscrete_valuation
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ ΓL : Type,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vL.IsRankOneDiscrete,
            ∃ _ : (integralClosure base.valuationSubring L) ≃+*
              vL.valuationSubring,
              True := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  let : IsDomain B := by
    change IsDomain (integralClosure base.valuationSubring L)
    infer_instance
  let : IsDiscreteValuationRing B :=
    integralClosure_isDiscreteValuationRing_of_finite_separable
      (K := K) (L := L) base
  let : IsFractionRing B L := by
    change IsFractionRing (integralClosure base.valuationSubring L) L
    exact integralClosure.isFractionRing_of_finite_extension K L
  let vL := (IsDiscreteValuationRing.maximalIdeal B).valuation L
  refine ⟨_, inferInstance, vL, inferInstance, ?_, trivial⟩
  exact IsDiscreteValuationRing.equivValuationSubring (A := B) (K := L)

theorem exists_integralClosure_standard_complete_valuation_data
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ ΓL : Type,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vL.IsRankOneDiscrete,
            IsAdicComplete
              (CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base)
              (integralClosure base.valuationSubring L) ∧
              ∃ _ : (integralClosure base.valuationSubring L) ≃+*
                vL.valuationSubring,
                True := by
  obtain ⟨ΓL, hΓL, vL, hvdisc, hev, _⟩ :=
    exists_integralClosure_standard_rankOneDiscrete_valuation
      (K := K) (L := L) base
  let : LinearOrderedCommGroupWithZero ΓL := hΓL
  refine ⟨ΓL, inferInstance, vL, hvdisc, ?_, hev, trivial⟩
  exact integralClosure_maximalIdeal_isAdicComplete_of_finite_separable
    (K := K) (L := L) base

theorem exists_integralClosure_standard_completeDVF
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ target : CompleteDVF.{w, 0} L,
      (∀ z : L,
        z ∈ target.valuation.valuationSubring ↔
          z ∈ (integralClosure base.valuationSubring L).toSubring) ∧
          ∃ _ : (integralClosure base.valuationSubring L) ≃+*
            target.valuationSubring,
            True := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  let : IsDomain B := by
    change IsDomain (integralClosure base.valuationSubring L)
    infer_instance
  let : IsDiscreteValuationRing B :=
    integralClosure_isDiscreteValuationRing_of_finite_separable
      (K := K) (L := L) base
  let : IsFractionRing B L := by
    change IsFractionRing (integralClosure base.valuationSubring L) L
    exact integralClosure.isFractionRing_of_finite_extension K L
  let vL := (IsDiscreteValuationRing.maximalIdeal B).valuation L
  let e : B ≃+* vL.valuationSubring :=
    IsDiscreteValuationRing.equivValuationSubring (A := B) (K := L)
  let : Algebra B vL.valuationSubring := e.toRingHom.toAlgebra
  let eLin : B ≃ₗ[B] vL.valuationSubring :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        intro r x
        change e (r * x) = (algebraMap B vL.valuationSubring r) * e x
        simp [RingHom.algebraMap_toAlgebra] }
  have :
      IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
    integralClosure_maximalIdeal_isAdicComplete_of_finite_separable
      (K := K) (L := L) base
  have hcompleteAsB :
      IsAdicComplete (IsLocalRing.maximalIdeal B) vL.valuationSubring :=
    isAdicComplete_of_linearEquiv
      (M := B) (N := vL.valuationSubring)
      (IsLocalRing.maximalIdeal B) eLin
  have hcompleteMap :
      IsAdicComplete
        ((IsLocalRing.maximalIdeal B).map
          (algebraMap B vL.valuationSubring))
        vL.valuationSubring :=
    (isAdicComplete_map_algebraMap_iff
      (I := IsLocalRing.maximalIdeal B)
      (S := vL.valuationSubring)).2 hcompleteAsB
  have hmem (x : B) :
      algebraMap B vL.valuationSubring x ∈
          IsLocalRing.maximalIdeal vL.valuationSubring ↔
        x ∈ IsLocalRing.maximalIdeal B := by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hx hunit
      exact hx (hunit.map (algebraMap B vL.valuationSubring))
    · intro hx hunit
      apply hx
      have hpre := hunit.map e.symm.toRingHom
      simpa [RingHom.algebraMap_toAlgebra] using hpre
  have hmapMax :
      (IsLocalRing.maximalIdeal B).map
          (algebraMap B vL.valuationSubring) =
        IsLocalRing.maximalIdeal vL.valuationSubring := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact (hmem x).2 hx
    · intro y hy
      have hx :
          e.symm y ∈ IsLocalRing.maximalIdeal B := by
        apply (hmem (e.symm y)).1
        simpa [RingHom.algebraMap_toAlgebra] using hy
      have hmap :=
        Ideal.mem_map_of_mem (algebraMap B vL.valuationSubring) hx
      simpa [RingHom.algebraMap_toAlgebra] using hmap
  have hcompletev :
      IsAdicComplete
        (IsLocalRing.maximalIdeal vL.valuationSubring)
        vL.valuationSubring := by
    simpa [hmapMax] using hcompleteMap
  have hmapSub :
      Subring.map (algebraMap B L) ⊤ =
        vL.valuationSubring.toSubring :=
    IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
      (A := B) (K := L)
  have hmemStandard (z : L) :
      z ∈ vL.valuationSubring ↔ z ∈ B.toSubring := by
    constructor
    · intro hz
      have hzmap :
          z ∈ Subring.map (algebraMap B L) ⊤ := by
        simpa [hmapSub] using hz
      rcases hzmap with ⟨b, _hbtop, hb⟩
      rw [← hb]
      exact b.2
    · intro hz
      have hzmap :
          z ∈ Subring.map (algebraMap B L) ⊤ :=
        ⟨⟨z, hz⟩, trivial, rfl⟩
      simpa [hmapSub] using hzmap
  let : Valuation.IsCompleteDiscrete vL :=
    { isRankOneDiscrete := inferInstance
      isAdicComplete := hcompletev }
  let target : CompleteDVF.{w, 0} L :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      instValueGroup := inferInstance
      valuation := vL
      instCompleteDiscrete := inferInstance }
  refine ⟨target, ?_, e, trivial⟩
  intro z
  exact hmemStandard z

theorem exists_integralClosure_standard_fundamental_identity
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ target : CompleteDVF.{w, 0} L,
      ∃ hExt : base.valuation.HasExtension target.valuation,
        letI : base.valuation.HasExtension target.valuation := hExt
        IsIntegralClosure target.valuationSubring
          base.valuationSubring L ∧
          ValuedExtension.degree base.toDVF target.toDVF =
            ValuedExtension.ramificationIndex base.toDVF target.toDVF *
              ValuedExtension.residueDegree base.toDVF target.toDVF := by
  obtain ⟨target, hmem, _hequiv⟩ :=
    exists_integralClosure_standard_completeDVF
      (K := K) (L := L) base
  have hExt : base.valuation.HasExtension target.valuation := by
    apply Valuation.HasExtension.ofComapInteger
    ext a
    change
      algebraMap K L a ∈ target.valuation.valuationSubring ↔
        a ∈ base.valuation.valuationSubring
    rw [hmem]
    exact algebraMap_mem_integralClosure_valuationSubring_iff
      (L := L) base.valuation a
  refine ⟨target, hExt, ?_⟩
  let : base.valuation.HasExtension target.valuation := hExt
  have hIntegralClosure :
      IsIntegralClosure target.valuationSubring
        base.valuationSubring L := by
    refine
      { algebraMap_injective := ?_
        isIntegral_iff := ?_ }
    · intro x y hxy
      exact Subtype.ext hxy
    · intro z
      constructor
      · intro hz
        have hzmem :
            z ∈ (integralClosure base.valuationSubring L).toSubring := hz
        exact ⟨⟨z, (hmem z).2 hzmem⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact (hmem (y : L)).1 y.2
  refine ⟨hIntegralClosure, ?_⟩
  let :
      IsIntegralClosure target.valuationSubring
        base.valuationSubring L := hIntegralClosure
  let : IsScalarTower base.valuationSubring
      target.valuationSubring L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  exact isDefectless_of_isIntegralClosure
    (K := K) (L := L) base target

theorem integralClosure_valuationRing_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ValuationRing (integralClosure base.valuationSubring L) := by
  let : IsLocalRing (integralClosure base.valuationSubring L) :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsDomain (integralClosure base.valuationSubring L) := by
    infer_instance
  let : IsDedekindDomain (integralClosure base.valuationSubring L) := by
    exact integralClosure.isDedekindDomain base.valuationSubring K L
  let : IsNoetherianRing (integralClosure base.valuationSubring L) := by
    exact integralClosure.isNoetherianRing (A := base.valuationSubring) (K := K) L
  exact
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (integralClosure base.valuationSubring L)).out 3 2).mp
      (show IsDedekindDomain (integralClosure base.valuationSubring L) from
        inferInstance)

theorem CanonicalIntegralClosure.mem_or_inv_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∀ z : L,
      z ∈ (integralClosure base.valuationSubring L).toSubring ∨
        z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring := by
  let B := integralClosure base.valuationSubring L
  let : ValuationRing B :=
    integralClosure_valuationRing_of_finite_separable (K := K) (L := L) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsFractionRing B L := by
    change IsFractionRing (integralClosure base.valuationSubring L) L
    exact integralClosure.isFractionRing_of_finite_extension K L
  intro z
  rcases ValuationRing.isInteger_or_isInteger (R := B) (K := L) z with
    hz | hz
  · left
    rcases hz with ⟨y, hy⟩
    rw [← hy]
    exact y.2
  · right
    rcases hz with ⟨y, hy⟩
    rw [← hy]
    exact y.2

theorem exists_integralClosure_valuationSubring_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ B : ValuationSubring L,
      ∃ hExt : base.valuation.HasExtension B.valuation,
        letI : base.valuation.HasExtension B.valuation := hExt
        B.toSubring = (integralClosure base.valuationSubring L).toSubring ∧
          IsIntegralClosure B base.valuationSubring L := by
  exact
    exists_integralClosure_valuationSubring_isIntegralClosure_of_forall_mem_or_inv
      (L := L) base.valuation
      (CanonicalIntegralClosure.mem_or_inv_of_finite_separable
        (K := K) (L := L) base)

end ValuedExtension
end DiscreteValuationField

end

end ValuationTheory
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Principal
section
noncomputable section

open RelativeIdeleGroup.Cohomology

open LocalClassFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def fieldUnitsEquivPrincipalIdeles :
    Lˣ ≃*
      RelativeIdeleGroup.principalSubgroup K L :=
  MulEquiv.ofBijective
    (RelativeIdeleGroup.principalIdele K L).rangeRestrict
    ⟨fun _ _ h ↦
        RelativeIdeleGroup.principalIdele_injective K L
          (congrArg Subtype.val h),
      (RelativeIdeleGroup.principalIdele K L).rangeRestrict_surjective⟩

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem fieldUnitsEquivPrincipalIdeles_coe
    (x : Lˣ) :
    ((fieldUnitsEquivPrincipalIdeles K L x :
        RelativeIdeleGroup.principalSubgroup K L) :
      RelativeIdeleGroup K L) =
        RelativeIdeleGroup.principalIdele K L x :=
  rfl

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in

theorem fieldUnitsEquivPrincipalIdeles_smul
    (σ : L ≃ₐ[K] L) (x : Lˣ) :
    letI :=
      galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      relativeIdeleMulDistribMulAction K L
    letI :=
      principalIdeleMulDistribMulAction K L
    fieldUnitsEquivPrincipalIdeles K L (σ • x) =
      σ • fieldUnitsEquivPrincipalIdeles K L x := by
  let _ :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  let _ :=
    relativeIdeleMulDistribMulAction K L
  let _ :=
    principalIdeleMulDistribMulAction K L
  apply Subtype.ext
  change
    RelativeIdeleGroup.principalIdele K L
        (Units.mapEquiv σ.toMulEquiv x) =
      σ • RelativeIdeleGroup.principalIdele K L x
  exact
    (RelativeIdeleGroup.smul_principalIdele
      K L σ x).symm

noncomputable def fieldUnitsHerbrandH0EquivPrincipalIdeles :
    letI :=
      galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      relativeIdeleMulDistribMulAction K L
    letI :=
      principalIdeleMulDistribMulAction K L
    HerbrandH0 (L ≃ₐ[K] L) Lˣ ≃*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) := by
  letI :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  letI :=
    relativeIdeleMulDistribMulAction K L
  letI :=
    principalIdeleMulDistribMulAction K L
  exact
    herbrandH0EquivariantMulEquiv
      (fieldUnitsEquivPrincipalIdeles K L)
      (fieldUnitsEquivPrincipalIdeles_smul K L)

noncomputable def fieldUnitsHerbrandHMinusOneEquivPrincipalIdeles
    (σ : L ≃ₐ[K] L) :
    letI :=
      galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      relativeIdeleMulDistribMulAction K L
    letI :=
      principalIdeleMulDistribMulAction K L
    HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ ≃*
      HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ := by
  letI :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  letI :=
    relativeIdeleMulDistribMulAction K L
  letI :=
    principalIdeleMulDistribMulAction K L
  exact
    herbrandHMinusOneEquivariantMulEquiv
      (fieldUnitsEquivPrincipalIdeles K L)
      (fieldUnitsEquivPrincipalIdeles_smul K L) σ
omit [NumberField L] [IsGalois K L] in

theorem principalIdelesHerbrandQuotientDefined
    (σ : L ≃ₐ[K] L)
    (h :
      letI :=
        galoisGroupFieldUnitsMulDistribMulAction K L
      HerbrandQuotientDefined
        (L ≃ₐ[K] L) Lˣ σ) :
    letI :=
      relativeIdeleMulDistribMulAction K L
    letI :=
      principalIdeleMulDistribMulAction K L
    HerbrandQuotientDefined
      (L ≃ₐ[K] L)
      (RelativeIdeleGroup.principalSubgroup K L) σ := by
  let _ :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  let _ :=
    relativeIdeleMulDistribMulAction K L
  let _ :=
    principalIdeleMulDistribMulAction K L
  let _ : Finite
      (HerbrandH0 (L ≃ₐ[K] L) Lˣ) :=
    h.1
  let _ : Finite
      (HerbrandHMinusOne
        (L ≃ₐ[K] L) Lˣ σ) :=
    h.2
  exact
    ⟨herbrandH0Finite_of_equivariantMulEquiv
        (fieldUnitsEquivPrincipalIdeles K L)
        (fieldUnitsEquivPrincipalIdeles_smul K L),
      herbrandHMinusOneFinite_of_equivariantMulEquiv
        (fieldUnitsEquivPrincipalIdeles K L)
        (fieldUnitsEquivPrincipalIdeles_smul K L) σ⟩

omit [NumberField L] [IsGalois K L] in

theorem fieldUnits_herbrandQuotient_eq_principalIdeles
    (σ : L ≃ₐ[K] L)
    (h :
      letI :=
        galoisGroupFieldUnitsMulDistribMulAction K L
      HerbrandQuotientDefined
        (L ≃ₐ[K] L) Lˣ σ) :
    letI _fieldAction :=
      galoisGroupFieldUnitsMulDistribMulAction K L
    letI _relativeAction :=
      relativeIdeleMulDistribMulAction K L
    letI _principalAction :=
      principalIdeleMulDistribMulAction K L
    let hP :=
      principalIdelesHerbrandQuotientDefined
        K L σ h
    @herbrandQuotient
        (L ≃ₐ[K] L) Lˣ _ _ _
        (galoisGroupFieldUnitsMulDistribMulAction K L)
        σ h.1 h.2 =
      @herbrandQuotient
        (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L)
        _ _ _
        (principalIdeleMulDistribMulAction K L)
        σ hP.1 hP.2 := by
  let _ :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  let _ :=
    relativeIdeleMulDistribMulAction K L
  let _ :=
    principalIdeleMulDistribMulAction K L
  let _ : Finite
      (HerbrandH0 (L ≃ₐ[K] L) Lˣ) :=
    h.1
  let _ : Finite
      (HerbrandHMinusOne
        (L ≃ₐ[K] L) Lˣ σ) :=
    h.2
  exact
    herbrandQuotient_eq_of_equivariantMulEquiv
      (fieldUnitsEquivPrincipalIdeles K L)
      (fieldUnitsEquivPrincipalIdeles_smul K L) σ
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.GaloisExtensionQuotient
section
namespace LocalClassFieldTheory
open RamificationTheory CyclicCohomology

open ClassFormation

noncomputable section

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem closedFixingSubgroup_bot_eq_baseField :
    closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω) =
      baseField (Gal(Ω / K)) := by
  ext σ
  change σ ∈ (⊥ : IntermediateField K Ω).fixingSubgroup ↔
    σ ∈ (⊤ : Subgroup (Gal(Ω / K)))
  rw [IntermediateField.fixingSubgroup_bot]

theorem fixingSubgroupLeBase
    (E : IntermediateField K Ω) :
    (closedFixingSubgroup K Ω E).toSubgroup ≤
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup :=
  IntermediateField.fixingSubgroup_le bot_le

theorem extensionSubgroup_base_eq_subgroupOf
    (E : IntermediateField K Ω) :
    extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E) =
      (closedFixingSubgroup K Ω E).toSubgroup.subgroupOf
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup := by
  rfl

instance closedFixingSubgroup_normal
    (E : IntermediateField K Ω) [IsGalois K E] :
    (closedFixingSubgroup K Ω E).toSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois E).2 inferInstance

instance extensionSubgroupBase_normal
    (E : IntermediateField K Ω) [IsGalois K E] :
    (extensionSubgroup
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
      (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)).Normal := by
  rw [extensionSubgroup_base_eq_subgroupOf]
  infer_instance

def baseFixingToAmbientQuotient
    (E : IntermediateField K Ω) [IsGalois K E] :
    (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup →*
      Gal(Ω / K) ⧸ (closedFixingSubgroup K Ω E).toSubgroup :=
  (QuotientGroup.mk' (closedFixingSubgroup K Ω E).toSubgroup).comp
    (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup.subtype

theorem baseFixingToAmbientQuotient_ker
    (E : IntermediateField K Ω) [IsGalois K E] :
    (baseFixingToAmbientQuotient K Ω E).ker =
      extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E) := by
  rw [extensionSubgroup_base_eq_subgroupOf]
  ext x
  change
    (QuotientGroup.mk' (closedFixingSubgroup K Ω E).toSubgroup x.1 = 1) ↔
      x.1 ∈ (closedFixingSubgroup K Ω E).toSubgroup
  exact QuotientGroup.eq_one_iff x.1

theorem baseFixingToAmbientQuotient_surjective
    (E : IntermediateField K Ω) [IsGalois K E] :
    Function.Surjective (baseFixingToAmbientQuotient K Ω E) := by
  intro q
  refine Quotient.inductionOn' q ?_
  intro σ
  have hσ :
      σ ∈ (closedFixingSubgroup K Ω
        (⊥ : IntermediateField K Ω)).toSubgroup := by
    change σ ∈ (⊥ : IntermediateField K Ω).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top σ
  exact ⟨⟨σ, hσ⟩, rfl⟩

def baseFixingExtensionQuotientEquivAmbient
    (E : IntermediateField K Ω) [IsGalois K E] :
    ((closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)) ≃*
      Gal(Ω / K) ⧸ (closedFixingSubgroup K Ω E).toSubgroup :=
  (QuotientGroup.quotientMulEquivOfEq
      (baseFixingToAmbientQuotient_ker K Ω E).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (baseFixingToAmbientQuotient K Ω E)
      (baseFixingToAmbientQuotient_surjective K Ω E))

@[simp]
theorem baseFixingExtensionQuotientEquivAmbient_mk
    (E : IntermediateField K Ω) [IsGalois K E]
    (σ : (closedFixingSubgroup K Ω
      (⊥ : IntermediateField K Ω)).toSubgroup) :
    baseFixingExtensionQuotientEquivAmbient K Ω E (QuotientGroup.mk σ) =
      QuotientGroup.mk σ.1 :=
  rfl

def baseFixingExtensionQuotientEquivGaloisGroup
    (E : IntermediateField K Ω) [IsGalois K E] :
    ((closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)) ≃*
      Gal(E / K) := by
  let H : ClosedSubgroup (Gal(Ω / K)) := closedFixingSubgroup K Ω E
  letI : H.toSubgroup.Normal := closedFixingSubgroup_normal K Ω E
  exact (baseFixingExtensionQuotientEquivAmbient K Ω E).trans
    ((InfiniteGalois.normalAutEquivQuotient H).trans
      (AlgEquiv.autCongr
        (IntermediateField.equivOfEq
          (InfiniteGalois.fixedField_fixingSubgroup E))))

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.RangeRestriction
section
noncomputable section

universe u x

open WithZero
open scoped NNReal Valued WithZero

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace WithZeroValuation

variable {R : Type u}
variable {Gamma : Type x} [LinearOrderedCommGroupWithZero Gamma]

section Field

variable [Field R]

def mrangeRestrict (v : Valuation R Gamma) :
    Valuation R (MonoidHom.mrange v.toMonoidWithZeroHom) where
  toFun r := ⟨v r, ⟨r, rfl⟩⟩
  map_one' := by
    ext
    exact map_one v
  map_zero' := by
    ext
    exact map_zero v
  map_mul' x y := by
    ext
    exact map_mul v x y
  map_add_le_max' x y := by
    rw [← Subtype.coe_le_coe]
    exact map_add_le_max v x y

@[simp]
theorem mrangeRestrict_apply (v : Valuation R Gamma) (x : R) :
    (mrangeRestrict v x : Gamma) = v x :=
  rfl

theorem mem_mrangeRestrict_valuationSubring_iff
    (v : Valuation R Gamma) (x : R) :
    x ∈ (mrangeRestrict v).valuationSubring ↔ x ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff,
    Valuation.mem_valuationSubring_iff]
  rw [← Subtype.coe_le_coe]
  rfl

noncomputable def valuationSubringEquivMrangeRestrict
    (v : Valuation R Gamma) :
    v.valuationSubring ≃+* (mrangeRestrict v).valuationSubring where
  toFun x :=
    ⟨x, (mem_mrangeRestrict_valuationSubring_iff v x).2 x.2⟩
  invFun x :=
    ⟨x, (mem_mrangeRestrict_valuationSubring_iff v x).1 x.2⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl
  map_mul' x y := by ext; rfl
  map_add' x y := by ext; rfl

@[simp]
theorem valuationSubringEquivMrangeRestrict_apply_coe
    (v : Valuation R Gamma) (x : v.valuationSubring) :
    ((valuationSubringEquivMrangeRestrict v x :
      (mrangeRestrict v).valuationSubring) : R) = x :=
  rfl

variable {K : Type u} [Field K]

theorem valuationSubringEquivMrangeRestrict_mem_maximalIdeal_iff
    (v : Valuation K Gamma) (x : v.valuationSubring) :
    valuationSubringEquivMrangeRestrict v x ∈
        IsLocalRing.maximalIdeal (mrangeRestrict v).valuationSubring ↔
      x ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
  rw [Valuation.mem_maximalIdeal_iff,
    Valuation.mem_maximalIdeal_iff]
  rw [← Subtype.coe_lt_coe]
  rfl

@[simp]
theorem valuationSubringEquivMrangeRestrict_map_maximalIdeal
    (v : Valuation K Gamma) :
    (IsLocalRing.maximalIdeal v.valuationSubring).map
        (valuationSubringEquivMrangeRestrict v :
          v.valuationSubring →+* (mrangeRestrict v).valuationSubring) =
      IsLocalRing.maximalIdeal (mrangeRestrict v).valuationSubring := by
  let e := valuationSubringEquivMrangeRestrict v
  ext y
  rw [Ideal.mem_map_iff_of_surjective
    (e : v.valuationSubring →+* (mrangeRestrict v).valuationSubring)
    e.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (valuationSubringEquivMrangeRestrict_mem_maximalIdeal_iff v x).2 hx
  · intro hy
    refine ⟨e.symm y, ?_, by simp [e]⟩
    exact
      (valuationSubringEquivMrangeRestrict_mem_maximalIdeal_iff v (e.symm y)).1
        (by simpa [e] using hy)

noncomputable def residueFieldEquivMrangeRestrict
    (v : Valuation K Gamma) :
    IsLocalRing.ResidueField v.valuationSubring ≃+*
      IsLocalRing.ResidueField (mrangeRestrict v).valuationSubring := by
  let e := valuationSubringEquivMrangeRestrict v
  letI : IsLocalHom
      (e : v.valuationSubring →+* (mrangeRestrict v).valuationSubring) :=
    IsLocalHom.of_surjective
      (e : v.valuationSubring →+* (mrangeRestrict v).valuationSubring)
      e.surjective
  exact IsLocalRing.ResidueField.mapEquiv e

end Field

end WithZeroValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.Core
section
open scoped NumberField RestrictedProduct WithZero
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

theorem count_toPrincipalIdeal (x : Kˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
        ((toPrincipalIdeal (𝓞 K) K x : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      -WithZero.log (v.valuation K (x : K)) := by
  obtain ⟨⟨n, d, hd⟩, hnd⟩ :=
    IsLocalization.surj (nonZeroDivisors (𝓞 K)) (x : K)
  let d' : nonZeroDivisors (𝓞 K) := ⟨d, hd⟩
  have hx :
      (x : K) = IsLocalization.mk' K n d' :=
    IsLocalization.eq_mk'_iff_mul_eq.mpr hnd
  have hn : n ≠ 0 := by
    intro hn
    have : (x : K) = 0 := by
      rw [hx, hn, IsFractionRing.mk'_eq_div, map_zero, zero_div]
    exact x.ne_zero this
  have hspan :
      (toPrincipalIdeal (𝓞 K) K x :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((algebraMap (𝓞 K) K) d)⁻¹ *
          (Ideal.span {n} :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [coe_toPrincipalIdeal, hx,
      FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton,
      IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v
      (Units.ne_zero (toPrincipalIdeal (𝓞 K) K x)) hspan,
    hx, v.valuation_of_mk']
  rw [v.intValuation_if_neg hn,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero d')]
  simp [d', sub_eq_add_neg, add_comm]

@[simp]
theorem fractionalIdeal_principalIdele (x : Kˣ) :
    fractionalIdeal (principalIdele K x) =
      toPrincipalIdeal (𝓞 K) K x := by
  apply FractionalIdealGroup.ext_count
  intro v
  rw [count_toPrincipalIdeal]
  change FractionalIdeal.count K v
      (((FractionalIdealGroup.factorization (K := K))
        (FiniteIdeleGroup.valuationVector
          (principalIdele K x).2) : FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      -WithZero.log (v.valuation K (x : K))
  rw [FractionalIdealGroup.count_factorization]
  change -WithZero.log
      (Valued.v (((principalIdele K x).2 v :
        (v.adicCompletion K)ˣ) : v.adicCompletion K)) =
      -WithZero.log (v.valuation K (x : K))
  rw [show ((((principalIdele K x).2 v :
      (v.adicCompletion K)ˣ) : v.adicCompletion K)) = (x : K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem classGroup_mk_eq_one_iff
    (I : FractionalIdealGroup K) :
    ClassGroup.mk K I = 1 ↔
      I ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  constructor
  · intro h
    have h' := congrArg (ClassGroup.equiv K) h
    simpa using h'
  · intro h
    apply (ClassGroup.equiv K).injective
    simpa using h

@[simp]
theorem idealClass_principalIdele (x : Kˣ) :
    idealClass (principalIdele K x) = 1 := by
  change ClassGroup.mk K
      (fractionalIdeal (principalIdele K x)) = 1
  rw [fractionalIdeal_principalIdele,
    classGroup_mk_eq_one_iff]
  exact ⟨x, rfl⟩

def ordinaryIdealClassSubgroup : Subgroup (IdeleGroup K) :=
  integralAtFinitePlaces (K := K) ⊔ principalSubgroup K

theorem ordinaryIdealClassSubgroup_eq_ker :
    ordinaryIdealClassSubgroup (K := K) =
      (idealClass (K := K)).ker := by
  ext a
  constructor
  · intro ha
    rw [ordinaryIdealClassSubgroup, Subgroup.mem_sup] at ha
    obtain ⟨u, hu, p, hp, rfl⟩ := ha
    obtain ⟨x, rfl⟩ := hp
    have hu' : fractionalIdeal u = 1 := by
      rw [← MonoidHom.mem_ker,
        fractionalIdeal_ker]
      exact hu
    change idealClass (u * principalIdele K x) = 1
    rw [map_mul, idealClass_principalIdele, mul_one]
    change ClassGroup.mk K (fractionalIdeal u) = 1
    rw [hu', map_one]
  · intro ha
    change ClassGroup.mk K (fractionalIdeal a) = 1 at ha
    rw [classGroup_mk_eq_one_iff] at ha
    obtain ⟨x, hx⟩ := ha
    let u : IdeleGroup K := a * (principalIdele K x)⁻¹
    have hu : u ∈ integralAtFinitePlaces (K := K) := by
      rw [← fractionalIdeal_ker, MonoidHom.mem_ker]
      change fractionalIdeal
          (a * (principalIdele K x)⁻¹) = 1
      rw [map_mul, map_inv, fractionalIdeal_principalIdele,
        ← hx, mul_inv_cancel]
    rw [ordinaryIdealClassSubgroup, Subgroup.mem_sup]
    refine ⟨u, hu, principalIdele K x, ⟨x, rfl⟩, ?_⟩
    dsimp [u]
    group

def quotientIntegralSupPrincipalEquiv :
    IdeleGroup K ⧸
        (integralAtFinitePlaces (K := K) ⊔ principalSubgroup K) ≃*
      ClassGroup (𝓞 K) := by
  let h : integralAtFinitePlaces (K := K) ⊔ principalSubgroup K =
      (idealClass (K := K)).ker := by
    simpa [ordinaryIdealClassSubgroup] using
      ordinaryIdealClassSubgroup_eq_ker (K := K)
  exact
    (QuotientGroup.congr
      (integralAtFinitePlaces (K := K) ⊔ principalSubgroup K)
      (idealClass (K := K)).ker (MulEquiv.refl (IdeleGroup K))
      (by simpa using h)).trans
        (quotientIdealClassKernelEquiv (K := K))

end IdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.NormCore
section
open scoped NumberField RestrictedProduct NNReal
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def nnnormUnitHom (F : Type*) [NormedField F] :
    Fˣ →* ℝ≥0ˣ :=
  Units.map (nnnormHom : F →*₀ ℝ≥0).toMonoidHom

@[simp]
theorem nnnormUnitHom_val (F : Type*) [NormedField F] (x : Fˣ) :
    ((nnnormUnitHom F x : ℝ≥0ˣ) : ℝ≥0) = ‖(x : F)‖₊ :=
  rfl

namespace InfiniteIdeleGroup

def archimedeanNorm :
    InfiniteIdeleGroup K →* ℝ≥0ˣ where
  toFun a := ∏ w : InfinitePlace K,
    nnnormUnitHom w.Completion (component w a) ^ w.mult
  map_one' := by
    apply Finset.prod_eq_one
    intro w _
    rw [map_one, map_one, one_pow]
  map_mul' a b := by
    simp only [map_mul, Finset.prod_mul_distrib, mul_pow]

@[simp]
theorem archimedeanNorm_apply (a : InfiniteIdeleGroup K) :
    archimedeanNorm a =
      ∏ w : InfinitePlace K,
        nnnormUnitHom w.Completion (component w a) ^ w.mult :=
  rfl

end InfiniteIdeleGroup

namespace FiniteIdeleGroup

def primeNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ≥0ˣ :=
  Units.mk0 (v.asIdeal.absNorm : ℝ≥0)
    (HeightOneSpectrum.absNorm_ne_zero v)

def primeNormPowerHom (v : HeightOneSpectrum (𝓞 K)) :
    Multiplicative ℤ →* ℝ≥0ˣ :=
  MonoidHom.mk' (fun n => primeNorm v ^ n.toAdd)
    fun m n => by simp [zpow_add]

def divisorNorm :
    Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) →* ℝ≥0ˣ :=
  MonoidHom.mk' (fun exps =>
      exps.toAdd.prod fun v n =>
        primeNormPowerHom v (Multiplicative.ofAdd n))
    fun _ _ => Finsupp.prod_hom_add_index
      (fun v => primeNormPowerHom v)

def absoluteNorm :
    FiniteIdeleGroup K →* ℝ≥0ˣ :=
  (divisorNorm (K := K)).comp (valuationVector (K := K))

@[simp]
theorem absoluteNorm_apply (a : FiniteIdeleGroup K) :
    absoluteNorm a =
      (valuationVector a).toAdd.prod fun v n =>
        primeNorm v ^ n := by
  rfl

end FiniteIdeleGroup

namespace IdeleGroup

def absoluteNorm :
    IdeleGroup K →* ℝ≥0ˣ :=
  MonoidHom.mk'
    (fun a => FiniteIdeleGroup.absoluteNorm a.2 *
      (InfiniteIdeleGroup.archimedeanNorm a.1)⁻¹)
    fun a b => by
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, mul_inv_rev]
      ac_rfl

@[simp]
theorem absoluteNorm_apply (a : IdeleGroup K) :
    absoluteNorm a =
      FiniteIdeleGroup.absoluteNorm a.2 *
        (InfiniteIdeleGroup.archimedeanNorm a.1)⁻¹ :=
  rfl

def normOneSubgroup : Subgroup (IdeleGroup K) :=
  (absoluteNorm (K := K)).ker

end IdeleGroup
end
end


-- ValuedFieldTheory.LocalField.GroupTheory.ContinuousQuotientEquiv
section
open scoped Topology

noncomputable section

namespace LocalFieldTheory.QuotientGroup

universe u v

variable {G : Type u} {H : Type v}
variable [Group G] [TopologicalSpace G]
variable [Group H] [TopologicalSpace H]

noncomputable def continuousCongr
    (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal]
    (e : G ≃ₜ* H) (h : N.map e.toMulEquiv.toMonoidHom = M) :
    G ⧸ N ≃ₜ* H ⧸ M := by
  let eAlg : G ⧸ N ≃* H ⧸ M :=
    QuotientGroup.congr (G' := N) (H' := M) e.toMulEquiv h
  refine
    { toMulEquiv := eAlg
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · refine (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 ?_
    change Continuous fun x : G => QuotientGroup.mk' M (e x)
    exact continuous_quotient_mk'.comp e.continuous_toFun
  · refine (QuotientGroup.isQuotientMap_mk M).continuous_iff.2 ?_
    have hsymm : M.map e.symm.toMulEquiv.toMonoidHom = N :=
      (Subgroup.map_symm_eq_iff_map_eq (K := N) (H := M)
        (e := e.toMulEquiv)).mpr h
    change Continuous fun y : H => QuotientGroup.mk' N (e.symm y)
    exact continuous_quotient_mk'.comp e.symm.continuous_toFun

@[simp] theorem continuousCongr_mk
    (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal]
    (e : G ≃ₜ* H) (h : N.map e.toMulEquiv.toMonoidHom = M) (g : G) :
    continuousCongr N M e h (QuotientGroup.mk' N g) =
      QuotientGroup.mk' M (e g) :=
  rfl

end LocalFieldTheory.QuotientGroup
end
end

