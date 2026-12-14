import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book078LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book079KummerTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book080AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book081LocalClassFieldTheory

-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.FiniteIntegralNormPreimage
section
open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open ValuationTheory.Completion

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

universe u

omit [NumberField L] [IsGalois K L] in

theorem exists_finitePlaceCompletionIntegerUnit_of_unitsEquiv_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (x₀ :
      (HeightOneSpectrum.adicAbv K v₀).Completionˣ)
    (x : (v₀.adicCompletion K)ˣ)
    (hx :
      finitePlaceCompletionUnitsContinuousMulEquiv v₀ x₀ = x)
    (hxUnit :
      x ∈ (v₀.adicCompletionIntegers K).units) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
    letI : Valued vK.Completion ℝ≥0 :=
      finitePlaceCompletionValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      finitePlaceCompletionValuativeRel vK hvKna
    ∃ x₀O : 𝒪[vK.Completion]ˣ,
      integerUnitsToFieldUnits vK.Completion x₀O = x₀ := by
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let : Valued vK.Completion ℝ≥0 :=
    finitePlaceCompletionValued vK hvKna
  let : ValuativeRel vK.Completion :=
    finitePlaceCompletionValuativeRel vK hvKna
  rw [Submonoid.mem_units_iff] at hxUnit
  have hx₀norm :
      ‖(x₀ : vK.Completion)‖ ≤ 1 := by
    have hval :=
      congrArg
        (fun q : (v₀.adicCompletion K)ˣ =>
          (q : v₀.adicCompletion K)) hx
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
    exact norm_le_one_of_mem_adicCompletionIntegers v₀ hxUnit.1
  have hx₀invnorm :
      ‖((x₀⁻¹ : vK.Completionˣ) : vK.Completion)‖ ≤ 1 := by
    have hval :=
      congrArg
        (fun q : (v₀.adicCompletion K)ˣ =>
          (q : v₀.adicCompletion K))
        (congrArg Inv.inv hx)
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
    exact norm_le_one_of_mem_adicCompletionIntegers v₀ hxUnit.2
  let x₀O : 𝒪[vK.Completion]ˣ :=
    { val :=
        ⟨x₀,
          (finitePlaceCompletion_mem_integers_iff_norm_le_one
            vK hvKna (x₀ : vK.Completion)).2 hx₀norm⟩
      inv :=
        ⟨x₀⁻¹,
          by
            simpa using
              (finitePlaceCompletion_mem_integers_iff_norm_le_one
                vK hvKna
                ((x₀⁻¹ : vK.Completionˣ) :
                  vK.Completion)).2 hx₀invnorm⟩
      val_inv := by
        apply Subtype.ext
        simp
      inv_val := by
        apply Subtype.ext
        simp }
  refine ⟨x₀O, ?_⟩
  apply Units.ext
  rfl

theorem v_eq_zero_of_normUnits_eq_integerUnitsToFieldUnits
    (F E : Type u)
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [Valuation.HasExtension
      (ValuativeRel.valuation F) (ValuativeRel.valuation E)]
    [IsIntegralClosure 𝒪[E] 𝒪[F] E]
    (xO : 𝒪[F]ˣ)
    (y : Eˣ)
    (hy :
      LocalFieldTheory.normUnits F E y =
        integerUnitsToFieldUnits F xO) :
    v E (Additive.ofMul y) = 0 := by
  have hNormValuation :=
    v_normUnits_eq_residue_finrank_mul_of_isGalois F E y
  rw [hy, v_integerUnitsToFieldUnits] at hNormValuation
  have hf :
      (Module.finrank 𝓀[F] 𝓀[E] : Int) ≠ 0 := by
    exact_mod_cast
      (Module.finrank_pos :
        0 < Module.finrank 𝓀[F] 𝓀[E]).ne'
  exact
    (mul_eq_zero.mp hNormValuation.symm).resolve_left hf

omit [NumberField K] [NumberField L] [IsGalois K L] in

theorem exists_absoluteValueCompletionIntegerUnit_of_localizedCompletion_norm_bounds
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (hvKna : IsNonarchimedean (vK : K → ℝ))
    (w : AbsoluteValueExtension vK L)
    (y : (LocalizedCompletion vK w)ˣ)
    (hy : ‖(y : LocalizedCompletion vK w)‖ ≤ 1)
    (hyInv :
      ‖((y⁻¹ : (LocalizedCompletion vK w)ˣ) :
        LocalizedCompletion vK w)‖ ≤ 1) :
    ∃ yO :
        (absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w))ˣ,
      ((Units.map
        (absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w)).subtype yO :
          w.1.Completionˣ) :
        w.1.Completion) =
      ((y : LocalizedCompletion vK w) :
        w.1.Completion) := by
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let eW :=
    localizedCompletionEquivCompletion vK hvK w
  let yW : w.1.Completionˣ :=
    Units.mapEquiv eW.toMulEquiv y
  have hyWMem :
      (yW : w.1.Completion) ∈
        absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w) := by
    rw [mem_absoluteValueCompletionIntegers_iff]
    change ‖eW (y : LocalizedCompletion vK w)‖ ≤ 1
    change ‖(y : LocalizedCompletion vK w)‖ ≤ 1
    exact hy
  have hyWInvMem :
      ((yW⁻¹ : w.1.Completionˣ) : w.1.Completion) ∈
        absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w) := by
    rw [mem_absoluteValueCompletionIntegers_iff]
    change
      ‖eW
        (((y⁻¹ : (LocalizedCompletion vK w)ˣ) :
          LocalizedCompletion vK w))‖ ≤ 1
    change
      ‖((y⁻¹ : (LocalizedCompletion vK w)ˣ) :
        LocalizedCompletion vK w)‖ ≤ 1
    exact hyInv
  let yO :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          vK hvKna w))ˣ :=
    { val := ⟨yW, hyWMem⟩
      inv := ⟨yW⁻¹, by simpa using hyWInvMem⟩
      val_inv := by
        apply Subtype.ext
        simp
      inv_val := by
        apply Subtype.ext
        simp }
  refine ⟨yO, ?_⟩
  rfl

noncomputable def singleFinitePlaceIntegralUnitFamily
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ) :
    ∀ u :
        AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K v₀) L,
      (absoluteValueCompletionIntegers u.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          u))ˣ := by
  classical
  exact fun u =>
    dite (w = u)
      (fun h => h ▸ y)
      (fun _ => 1)

noncomputable def singleRelativeLocalTensorDecompositionIntegralUnit
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ) :
    relativeLocalTensorDecompositionIntegralUnitSubgroup
      (K := K) (L := L) v₀ :=
  (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivPiUnits
    (K := K) (L := L) v₀).symm
      (singleFinitePlaceIntegralUnitFamily
        (K := K) (L := L) v₀ w y)

omit [NumberField L] [IsGalois K L] in

theorem finitePlaceLocalTensorDecompositionUnitsComponent_single
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ)
    (u :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L) :
    finitePlaceLocalTensorDecompositionUnitsComponent
        (K := K) (L := L) v₀ u
        (singleRelativeLocalTensorDecompositionIntegralUnit
          (K := K) (L := L) v₀ w y) =
      Units.map
        (absoluteValueCompletionIntegers u.1
          (absoluteValueExtension_isNonarchimedean
            (HeightOneSpectrum.adicAbv K v₀)
            (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
            u)).subtype
        (singleFinitePlaceIntegralUnitFamily
          (K := K) (L := L) v₀ w y u) := by
  have h :=
    congrFun
      ((relativeLocalTensorDecompositionIntegralUnitSubgroupEquivPiUnits
        (K := K) (L := L) v₀).apply_symm_apply
          (singleFinitePlaceIntegralUnitFamily
            (K := K) (L := L) v₀ w y)) u
  apply Units.ext
  exact congrArg Subtype.val
    (congrArg Units.val h)

omit [NumberField L] [IsGalois K L] in

theorem singleRelativeLocalTensorDecompositionIntegralUnit_isIntegral
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ) :
    RelativeLocalTensorDecompositionIntegralUnitAt
      (K := K) (L := L) v₀
      (singleRelativeLocalTensorDecompositionIntegralUnit
        (K := K) (L := L) v₀ w y) :=
  (mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff
    (K := K) (L := L) v₀
    (singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w y)).1
    (singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w y).property

omit [NumberField L] [IsGalois K L] in

theorem prod_norm_finitePlaceLocalTensorDecompositionUnitsComponent_single_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ)
    (x₀ :
      (HeightOneSpectrum.adicAbv K v₀).Completionˣ)
    [Fintype
      (AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)]
    [∀ u :
        AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K v₀) L,
      Algebra
        (HeightOneSpectrum.adicAbv K v₀).Completion
        u.1.Completion]
    [∀ u :
        AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K v₀) L,
      Module.Finite
        (HeightOneSpectrum.adicAbv K v₀).Completion
        u.1.Completion]
    (hNorm :
      Algebra.norm
          (HeightOneSpectrum.adicAbv K v₀).Completion
          ((Units.map
            (absoluteValueCompletionIntegers w.1
              (absoluteValueExtension_isNonarchimedean
                (HeightOneSpectrum.adicAbv K v₀)
                (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
                w)).subtype y :
              w.1.Completionˣ) :
            w.1.Completion) =
        (x₀ : (HeightOneSpectrum.adicAbv K v₀).Completion)) :
    (∏ u :
        AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K v₀) L,
      Algebra.norm
        (HeightOneSpectrum.adicAbv K v₀).Completion
        (finitePlaceLocalTensorDecompositionUnitsComponent
          (K := K) (L := L) v₀ u
          (singleRelativeLocalTensorDecompositionIntegralUnit
            (K := K) (L := L) v₀ w y) :
          u.1.Completion)) =
      (x₀ : (HeightOneSpectrum.adicAbv K v₀).Completion) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let z :
      (v₀.adicCompletion K ⊗[K] L)ˣ :=
    singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w y
  have hComponents :
      ∀ u : AbsoluteValueExtension vK L,
        finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v₀ u z =
          Units.map
            (absoluteValueCompletionIntegers u.1
              (absoluteValueExtension_isNonarchimedean
                vK hvKna u)).subtype
            (singleFinitePlaceIntegralUnitFamily
              (K := K) (L := L) v₀ w y u) :=
    finitePlaceLocalTensorDecompositionUnitsComponent_single
      (K := K) (L := L) v₀ w y
  rw [Finset.prod_eq_single w]
  · rw [hComponents]
    have hSelf :
        singleFinitePlaceIntegralUnitFamily
            (K := K) (L := L) v₀ w y w =
          y := by
      change
        dite (w = w)
            (fun h => h ▸ y)
            (fun _ => 1) =
          y
      rw [dite_eq_left rfl]
    rw [hSelf]
    exact hNorm
  · intro u _ hu
    rw [hComponents]
    have hwu : w ≠ u := Ne.symm hu
    have hAway :
        singleFinitePlaceIntegralUnitFamily
            (K := K) (L := L) v₀ w y u =
          1 := by
      change
        dite (w = u)
            (fun h => h ▸ y)
            (fun _ => 1) =
          1
      rw [dite_eq_right hwu]
    rw [hAway]
    simp
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

omit [NumberField L] in

theorem localTensorDetNorm_singleRelativeLocalTensorDecompositionIntegralUnit_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ)
    (x₀ :
      (HeightOneSpectrum.adicAbv K v₀).Completionˣ)
    (hNorm :
      let vK := HeightOneSpectrum.adicAbv K v₀
      letI hK :=
        AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI : Algebra vK.Completion w.1.Completion :=
        AbsoluteValue.completionAlgebra vK w.1 w.2
      Algebra.norm vK.Completion
        ((Units.map
          (absoluteValueCompletionIntegers w.1
            (absoluteValueExtension_isNonarchimedean
              vK
              (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
              w)).subtype y :
            w.1.Completionˣ) :
          w.1.Completion) =
        (x₀ : vK.Completion)) :
    localTensorDetNorm
        (K := K) (L := L)
        (HeightOneSpectrum.adicAbv K v₀)
        ((finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v₀).symm
          (singleRelativeLocalTensorDecompositionIntegralUnit
            (K := K) (L := L) v₀ w y)) =
      x₀ := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvK := RayClass.adicAbv_isNontrivial v₀
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  dsimp only at hNorm
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ u : AbsoluteValueExtension vK L,
      Algebra vK.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra vK u.1 u.2
  let : ∀ u : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion u.1.Completion :=
    fun u =>
      completionModuleFinite vK hvK u
  let z :
      (v₀.adicCompletion K ⊗[K] L)ˣ :=
    singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w y
  let zA :
      (LocalTensorAlgebra (L := L) vK)ˣ :=
    (finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v₀).symm z
  have hNormProduct :=
    RelativeIdeleGroup.localNorm_units_eq_prod
      vK hvK zA
  have hProduct :
      (∏ u : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v₀ u z :
              u.1.Completion)) =
        (x₀ : vK.Completion) :=
    prod_norm_finitePlaceLocalTensorDecompositionUnitsComponent_single_eq
      (K := K) (L := L) v₀ w y x₀ hNorm
  apply Units.ext
  change
    ((Units.map (Algebra.norm vK.Completion) zA :
        vK.Completionˣ) : vK.Completion) =
      (x₀ : vK.Completion)
  rw [hNormProduct]
  have hComponentEq :
      ∀ u : AbsoluteValueExtension vK L,
        completionTensorDecomposition_left
              (K := K) (L := L) vK hvK
              (zA : LocalTensorAlgebra (L := L) vK) u =
          (finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v₀ u z :
              u.1.Completion) := by
    intro u
    rfl
  simpa only [hComponentEq] using hProduct

omit [NumberField L] in
set_option maxHeartbeats 1000000 in
private theorem exists_localizedCompletionNormPreimage_with_norm_bounds
    (v₀ : HeightOneSpectrum (𝓞 K))
    (x : (v₀.adicCompletion K)ˣ)
    (hxNorm :
      x ∈ (localTensorNorm
        (K := K) (L := L) v₀).range)
    (hxUnit :
      x ∈ (v₀.adicCompletionIntegers K).units) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let w := chosenFinitePlaceExtension (L := L) v₀
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    let E := LocalizedCompletion vK w
    ∃ x₀ : vK.Completionˣ,
      ∃ y : Eˣ,
        LocalFieldTheory.normUnits vK.Completion E y = x₀ ∧
          finitePlaceCompletionUnitsContinuousMulEquiv v₀ x₀ = x ∧
            ‖(y : E)‖ ≤ 1 ∧
              ‖((y⁻¹ : Eˣ) : E)‖ ≤ 1 := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let w := chosenFinitePlaceExtension (L := L) v₀
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion E :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v₀)
  let : IsUltrametricDist vK.Completion :=
    completionIsUltrametricDist vK hvKna
  let : Valued vK.Completion ℝ≥0 :=
    finitePlaceCompletionValued vK hvKna
  let vC : Valuation vK.Completion ℝ≥0 := Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    finitePlaceCompletionValuativeRel vK hvKna
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2 inferInstance
  let vB := ValuativeRel.valuation vK.Completion
  let : vB.IsNontrivial := inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let : FiniteDimensional vK.Completion w.1.Completion :=
    completionModuleFinite vK hvK w
  let : ContinuousSMul vK.Completion w.1.Completion :=
    continuousSMul_of_algebraMap _ _
      (AbsoluteValue.completionMap_isometry vK w.1 w.2).continuous
  let : LocallyCompactSpace w.1.Completion :=
    LocallyCompactSpace.of_finiteDimensional_of_complete
      vK.Completion w.1.Completion
  let eE : E ≃ᵢ w.1.Completion :=
    { toEquiv :=
        (localizedCompletionEquivCompletion vK hvK w).toEquiv
      isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  let : LocallyCompactSpace E :=
    (eE.toHomeomorph.locallyCompactSpace_iff).2 inferInstance
  let : IsUltrametricDist E :=
    localizedCompletionIsUltrametricDist vK w hvKna
  let : Valued E ℝ≥0 :=
    localizedCompletionFinitePlaceValued vK w hvKna
  let : ValuativeRel E :=
    localizedCompletionFinitePlaceValuativeRel vK w hvKna
  let vENorm : Valuation E ℝ≥0 := Valued.v
  let : vENorm.Compatible :=
    Valuation.Compatible.ofValuation vENorm
  let vE := ValuativeRel.valuation E
  let : Valuation.HasExtension vB vE :=
    localizedCompletionValuationHasExtension vK w hvKna
  let : vE.IsNontrivial :=
    Valuation.IsNontrivial.of_hasExtension vB vE
  let : ValuativeRel.IsNontrivial E :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vE).2 inferInstance
  let : IsValuativeTopology E :=
    isValuativeTopology_of_valued_ofValuation E ℝ≥0
  let : IsNonarchimedeanLocalField E :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let : Algebra 𝒪[vK.Completion] E :=
    Algebra.ofSubsemiring 𝒪[vK.Completion]
  let : IsIntegralClosure 𝒪[E] 𝒪[vK.Completion] E :=
    localizedCompletionIsIntegralClosureWithExtension
      vK w hvK hvKna
  let : Module.Finite 𝒪[vK.Completion] 𝒪[E] :=
    integerRing_moduleFinite_of_isIntegralClosure
      vK.Completion E
  let e :=
    finitePlaceCompletionUnitsContinuousMulEquiv v₀
  have hxChosen :
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v₀ := by
    rw [← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v₀]
    exact hxNorm
  change
    x ∈ (localNormSubgroup vK.Completion E).map
      e.toMonoidHom at hxChosen
  rcases hxChosen with ⟨x₀, hx₀, hx₀map⟩
  have hx₀' :
      x₀ ∈ localNormSubgroup vK.Completion E :=
    hx₀
  rcases
      MonoidHom.mem_range.mp hx₀' with
    ⟨y, hy⟩
  have hx₀val :
      e x₀ = x :=
    hx₀map
  obtain ⟨x₀O, hx₀O⟩ :=
    exists_finitePlaceCompletionIntegerUnit_of_unitsEquiv_eq
      (K := K) v₀ x₀ x hx₀val hxUnit
  have hyValuation :
      v E (Additive.ofMul y) = 0 := by
    apply
      v_eq_zero_of_normUnits_eq_integerUnitsToFieldUnits
        vK.Completion E x₀O y
    exact hy.trans hx₀O.symm
  have hyValuationMap :
      valuationMap E (Additive.ofMul y) = 0 :=
    hyValuation
  let yO : 𝒪[E]ˣ :=
    integerUnitOfValuationMapZero E y hyValuationMap
  have hyO :
      integerUnitsToFieldUnits E yO = y :=
    integerUnitOfValuationMapZero_spec E y hyValuationMap
  have hyMem : (y : E) ∈ 𝒪[E] := by
    have hval :=
      congrArg (fun q : Eˣ => (q : E)) hyO
    rw [← hval]
    exact yO.val.property
  have hyInvMem :
      ((y⁻¹ : Eˣ) : E) ∈ 𝒪[E] := by
    have hInv :
        integerUnitsToFieldUnits E (yO⁻¹) = y⁻¹ := by
      rw [map_inv, hyO]
    have hval :=
      congrArg (fun q : Eˣ => (q : E)) hInv
    rw [← hval]
    exact (yO⁻¹).val.property
  have hyNorm : ‖(y : E)‖ ≤ 1 :=
    (localizedCompletion_mem_integers_iff_norm_le_one
      vK w hvKna (y : E)).1 hyMem
  have hyInvNorm : ‖((y⁻¹ : Eˣ) : E)‖ ≤ 1 :=
    (localizedCompletion_mem_integers_iff_norm_le_one
      vK w hvKna _).1 hyInvMem
  exact ⟨x₀, y, hy, hx₀val, hyNorm, hyInvNorm⟩

omit [NumberField L] in
private theorem exists_singleFinitePlaceIntegralUnit_norm_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (x : (v₀.adicCompletion K)ˣ)
    (hxNorm :
      x ∈ (localTensorNorm
        (K := K) (L := L) v₀).range)
    (hxUnit :
      x ∈ (v₀.adicCompletionIntegers K).units) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let w := chosenFinitePlaceExtension (L := L) v₀
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    ∃ x₀ : vK.Completionˣ,
      ∃ yO :
          (absoluteValueCompletionIntegers w.1
            (absoluteValueExtension_isNonarchimedean
              vK hvKna w))ˣ,
        Algebra.norm vK.Completion
            ((Units.map
              (absoluteValueCompletionIntegers w.1
                (absoluteValueExtension_isNonarchimedean
                  vK hvKna w)).subtype yO :
                w.1.Completionˣ) :
              w.1.Completion) =
            (x₀ : vK.Completion) ∧
          finitePlaceCompletionUnitsContinuousMulEquiv v₀ x₀ = x := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let w := chosenFinitePlaceExtension (L := L) v₀
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  obtain ⟨x₀, y, hy, hx₀val, hyNorm, hyInvNorm⟩ :=
    exists_localizedCompletionNormPreimage_with_norm_bounds
      (K := K) (L := L) v₀ x hxNorm hxUnit
  obtain ⟨yO, hyO⟩ :=
    exists_absoluteValueCompletionIntegerUnit_of_localizedCompletion_norm_bounds
      (K := K) (L := L) vK hvK hvKna w y hyNorm hyInvNorm
  let eW :=
    localizedCompletionEquivCompletion vK hvK w
  have hNormTransport :
      Algebra.norm vK.Completion
          ((y : E) : w.1.Completion) =
        (x₀ : vK.Completion) := by
    change
      Algebra.norm vK.Completion
          (eW (y : E)) =
        (x₀ : vK.Completion)
    rw [Algebra.norm_eq_of_algEquiv eW]
    exact congrArg Units.val hy
  have hNorm :
      Algebra.norm vK.Completion
          ((Units.map
            (absoluteValueCompletionIntegers w.1
              (absoluteValueExtension_isNonarchimedean
                vK hvKna w)).subtype yO :
              w.1.Completionˣ) :
            w.1.Completion) =
        (x₀ : vK.Completion) := by
    calc
      _ = Algebra.norm vK.Completion
          ((y : E) : w.1.Completion) :=
        congrArg (Algebra.norm vK.Completion) hyO
      _ = (x₀ : vK.Completion) := hNormTransport
  exact ⟨x₀, yO, hNorm, hx₀val⟩

omit [NumberField L] in

theorem exists_localTensorDecompositionIntegralUnit_localTensorNorm_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (x : (v₀.adicCompletion K)ˣ)
    (hxNorm :
      x ∈ (localTensorNorm
        (K := K) (L := L) v₀).range)
    (hxUnit :
      x ∈ (v₀.adicCompletionIntegers K).units) :
    ∃ z : (v₀.adicCompletion K ⊗[K] L)ˣ,
      localTensorNorm
          (K := K) (L := L) v₀ z = x ∧
        RelativeLocalTensorDecompositionIntegralUnitAt
          (K := K) (L := L) v₀ z := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let w := chosenFinitePlaceExtension (L := L) v₀
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  obtain ⟨x₀, yWO, hNorm, hx₀val⟩ :=
    exists_singleFinitePlaceIntegralUnit_norm_eq
      (K := K) (L := L) v₀ x hxNorm hxUnit
  let z : (v₀.adicCompletion K ⊗[K] L)ˣ :=
    singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w yWO
  have hzIntegral :
      RelativeLocalTensorDecompositionIntegralUnitAt
        (K := K) (L := L) v₀ z :=
    singleRelativeLocalTensorDecompositionIntegralUnit_isIntegral
      (K := K) (L := L) v₀ w yWO
  refine ⟨z, ?_, hzIntegral⟩
  let zA :
      (LocalTensorAlgebra (L := L) vK)ˣ :=
    (finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v₀).symm z
  have hTensorNormSingle :
      localTensorDetNorm
          (K := K) (L := L) vK
          ((finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v₀).symm
            (singleRelativeLocalTensorDecompositionIntegralUnit
              (K := K) (L := L) v₀ w yWO)) =
        x₀ :=
      localTensorDetNorm_singleRelativeLocalTensorDecompositionIntegralUnit_eq
        (K := K) (L := L) v₀ w yWO x₀ hNorm
  have hTensorNorm :
      localTensorDetNorm
          (K := K) (L := L) vK zA = x₀ := by
    simpa only [zA, z] using hTensorNormSingle
  let e :=
    finitePlaceCompletionUnitsContinuousMulEquiv v₀
  calc
    localTensorNorm
        (K := K) (L := L) v₀ z =
      localTensorNorm
          (K := K) (L := L) v₀
          (finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v₀ zA) := by
        congr 1
        exact
          ((finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v₀).apply_symm_apply z).symm
    _ =
      e
        (localTensorDetNorm
          (K := K) (L := L) vK zA) :=
      (finitePlaceLocalTensorNorm_commutes
        (K := K) (L := L) v₀ zA).symm
    _ = e x₀ := congrArg e hTensorNorm
    _ = x := hx₀val
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SupportedBridge
section
open scoped Classical NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def finitePlacesAbove
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 L)) :=
  (Set.Finite.preimage_finitePlaceBelow
    (K := K) (L := L) S.finite_toSet).toFinset

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem mem_finitePlacesAbove_iff
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (W : HeightOneSpectrum (𝓞 L)) :
    W ∈ finitePlacesAbove (K := K) (L := L) S ↔
      finitePlaceBelow (K := K) W ∈ S := by
  simp [finitePlacesAbove]

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem finitePlaceBelow_finitePlaceEquiv
    (σ : L ≃ₐ[K] L)
    (W : HeightOneSpectrum (𝓞 L)) :
    finitePlaceBelow (K := K) (finitePlaceEquiv K L σ W) =
      finitePlaceBelow (K := K) W := by
  apply HeightOneSpectrum.ext
  rw [finitePlaceBelow_asIdeal, finitePlaceBelow_asIdeal,
    finitePlaceEquiv_asIdeal]
  ext x
  rw [Ideal.mem_under, Ideal.mem_under]
  have hfix :
      NumberField.RingOfIntegers.mapAlgEquiv σ
          (algebraMap (𝓞 K) (𝓞 L) x) =
        algebraMap (𝓞 K) (𝓞 L) x := by
    apply NumberField.RingOfIntegers.ext
    exact σ.commutes (x : K)
  conv_lhs => rw [← hfix]
  exact
    (Ideal.apply_mem_of_equiv_iff
      (I := W.asIdeal)
      (f :=
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv)
      (x := algebraMap (𝓞 K) (𝓞 L) x))

omit [FiniteDimensional K L] [IsGalois K L] in

theorem finitePlacesAbove_isGaloisStable
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsGaloisStableFinitePlaces K L
      (finitePlacesAbove (K := K) (L := L) S) := by
  intro σ W
  simp only [mem_finitePlacesAbove_iff]
  change
    finitePlaceBelow (K := K) W ∈ S ↔
      finitePlaceBelow (K := K)
        (finitePlaceEquiv K L σ W) ∈ S
  rw [finitePlaceBelow_finitePlaceEquiv]

omit [IsGalois K L] in

theorem relativeIdeleBaseChange_mem_supportedAt_iff
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : RelativeIdeleGroup K L) :
    z ∈ relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S ↔
      relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z ∈
        IdeleGroup.supportedAt (K := L)
          (finitePlacesAbove (K := K) (L := L) S : Set _) := by
  rw [mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff,
    IdeleGroup.mem_supportedAt_iff]
  constructor
  · intro hz W hW
    have hbelow :
        finitePlaceBelow (K := K) W ∉ S := by
      intro hmem
      exact hW ((mem_finitePlacesAbove_iff
        (K := K) (L := L) S W).2 hmem)
    have hlocal :=
      (relativeLocalTensorDecompositionIntegralUnitAt_iff_aboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W) z)).1
        (hz (finitePlaceBelow (K := K) W) hbelow) ⟨W, rfl⟩
    rw [relativeIdeleBaseChangeMulEquiv_finite,
      relativeFiniteIdeleToFiniteIdele_apply,
      relativeFiniteTensorPiMulEquiv_apply]
    exact hlocal
  · intro hz w hw
    apply
      (relativeLocalTensorDecompositionIntegralUnitAt_iff_aboveAdic
        (K := K) (L := L) w
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z)).2
    intro W
    rcases W with ⟨W, hWbelow⟩
    subst w
    have hW :
        W ∉ (finitePlacesAbove (K := K) (L := L) S :
          Set (HeightOneSpectrum (𝓞 L))) := by
      intro hmem
      exact hw ((mem_finitePlacesAbove_iff
        (K := K) (L := L) S W).1 hmem)
    have hlocal := hz W hW
    rw [relativeIdeleBaseChangeMulEquiv_finite,
      relativeFiniteIdeleToFiniteIdele_apply,
      relativeFiniteTensorPiMulEquiv_apply] at hlocal
    exact hlocal

omit [IsGalois K L] in

theorem relativeIdeleLocalTensorDecompositionSupportedSubgroup_map_baseChange
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S).map
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).toMonoidHom =
      IdeleGroup.supportedAt (K := L)
        (finitePlacesAbove (K := K) (L := L) S : Set _) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact
      (relativeIdeleBaseChange_mem_supportedAt_iff
        (K := K) (L := L) S z).1 hz
  · intro hy
    refine ⟨(relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)).symm y, ?_, ?_⟩
    · apply
        (relativeIdeleBaseChange_mem_supportedAt_iff
          (K := K) (L := L) S _).2
      simpa using hy
    · exact
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)).apply_symm_apply y

omit [IsGalois K L] in

theorem relativeIdeleSupported_sup_principal_eq_top
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hOrdinary :
      IdeleGroup.supportedAt (K := L)
          (finitePlacesAbove (K := K) (L := L) S : Set _) ⊔
        IdeleGroup.principalSubgroup L = ⊤) :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S ⊔
        RelativeIdeleGroup.principalSubgroup K L =
  ⊤ := by
  apply
    Subgroup.map_injective
      (f :=
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)).toMonoidHom)
      (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)).injective
  rw [Subgroup.map_sup,
    relativeIdeleLocalTensorDecompositionSupportedSubgroup_map_baseChange,
    relativeIdelePrincipalSubgroup_map_baseChange,
    hOrdinary,
    Subgroup.map_top_of_surjective
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).toMonoidHom
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).surjective]

theorem principalIdele_mem_supportedAt_iff_sUnit
    (T : Finset (HeightOneSpectrum (𝓞 L)))
    (x : Lˣ) :
    IdeleGroup.principalIdele L x ∈
        IdeleGroup.supportedAt (K := L) (T : Set _) ↔
      x ∈ SUnitGroup (K := L) T := by
  rw [IdeleGroup.mem_supportedAt_iff, mem_SUnitGroup_iff]
  constructor
  · intro hx W hW
    have hunit := hx W (by simpa using hW)
    rw [
      HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
        at hunit
    change
      Valued.v
          (((IdeleGroup.finiteComponent W
            (IdeleGroup.principalIdele L x) :
              (W.adicCompletion L)ˣ) :
            W.adicCompletion L)) = 1 at hunit
    rw [IdeleGroup.finiteComponent_principalIdele,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hunit
    exact hunit
  · intro hx W hW
    rw [
      HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    change
      Valued.v
          (((IdeleGroup.finiteComponent W
            (IdeleGroup.principalIdele L x) :
              (W.adicCompletion L)ˣ) :
            W.adicCompletion L)) = 1
    rw [IdeleGroup.finiteComponent_principalIdele,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hx W (by simpa using hW)

noncomputable def sUnitToRelativePrincipalSupportedIntersection
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S) →*
      (RelativeIdeleGroup.principalSubgroup K L).subgroupOf
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S) where
  toFun x := by
    have hOrdinary :
        IdeleGroup.principalIdele L (x : Lˣ) ∈
          IdeleGroup.supportedAt (K := L)
            (finitePlacesAbove (K := K) (L := L) S : Set _) :=
      (principalIdele_mem_supportedAt_iff_sUnit
        (L := L)
        (finitePlacesAbove (K := K) (L := L) S)
        (x : Lˣ)).2 x.property
    have hRelative :
        RelativeIdeleGroup.principalIdele K L (x : Lˣ) ∈
          relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S := by
      apply
        (relativeIdeleBaseChange_mem_supportedAt_iff
          (K := K) (L := L) S _).2
      simpa using hOrdinary
    exact
      ⟨⟨RelativeIdeleGroup.principalIdele K L (x : Lˣ),
          hRelative⟩,
        ⟨(x : Lˣ), rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    simp

noncomputable def sUnitEquivRelativePrincipalSupportedIntersection
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S) ≃*
      (RelativeIdeleGroup.principalSubgroup K L).subgroupOf
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S) :=
  MulEquiv.ofBijective
    (sUnitToRelativePrincipalSupportedIntersection
      (K := K) (L := L) S)
    ⟨by
      intro x y hxy
      apply Subtype.ext
      apply IdeleGroup.principalIdele_injective L
      have hRelative :=
        congrArg
          (fun z :
            (RelativeIdeleGroup.principalSubgroup K L).subgroupOf
              (relativeIdeleLocalTensorDecompositionSupportedSubgroup
                (K := K) (L := L) S) =>
            ((z :
                relativeIdeleLocalTensorDecompositionSupportedSubgroup
                  (K := K) (L := L) S) :
              RelativeIdeleGroup K L))
          hxy
      change
        RelativeIdeleGroup.principalIdele K L (x : Lˣ) =
          RelativeIdeleGroup.principalIdele K L (y : Lˣ)
        at hRelative
      have hOrdinary :=
        congrArg
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L))
          hRelative
      simpa using hOrdinary,
    by
      intro y
      obtain ⟨x, hx⟩ := y.property
      have hRelative :
          RelativeIdeleGroup.principalIdele K L x ∈
            relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S := by
        rw [hx]
        exact y.1.property
      have hOrdinary :=
        (relativeIdeleBaseChange_mem_supportedAt_iff
          (K := K) (L := L) S
          (RelativeIdeleGroup.principalIdele K L x)).1 hRelative
      have hxS :
          x ∈ SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S) := by
        apply
          (principalIdele_mem_supportedAt_iff_sUnit
            (L := L)
            (finitePlacesAbove (K := K) (L := L) S) x).1
        simpa using hOrdinary
      refine ⟨⟨x, hxS⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hx⟩

noncomputable abbrev relativePrincipalSupportedIntersectionAction
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction (L ≃ₐ[K] L)
      ((RelativeIdeleGroup.principalSubgroup K L).subgroupOf
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S)) := by
  letI :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  exact
    CyclicCohomology.stableSubgroupMulDistribMulAction
      ((RelativeIdeleGroup.principalSubgroup K L).subgroupOf
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S))
      (by
        intro σ z hz
        change
          (((σ • z :
              relativeIdeleLocalTensorDecompositionSupportedSubgroup
                (K := K) (L := L) S) :
            RelativeIdeleGroup K L)) ∈
              RelativeIdeleGroup.principalSubgroup K L
        rw [
          relativeIdeleLocalTensorDecompositionSupportedSubgroupAction_coe]
        obtain ⟨x, hx⟩ := hz
        refine
          ⟨Units.map σ.toRingEquiv.toMonoidHom x, ?_⟩
        calc
          RelativeIdeleGroup.principalIdele K L
              (Units.map σ.toRingEquiv.toMonoidHom x) =
              σ • RelativeIdeleGroup.principalIdele K L x :=
            (RelativeIdeleGroup.smul_principalIdele
              K L σ x).symm
          _ = σ • (z : RelativeIdeleGroup K L) :=
            congrArg (fun a : RelativeIdeleGroup K L => σ • a) hx)

omit [IsGalois K L] in

theorem
    sUnitEquivRelativePrincipalSupportedIntersection_smul
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (x :
      SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S)) :
    letI :=
      sUnitMulDistribMulAction K L
        (finitePlacesAbove (K := K) (L := L) S)
        (finitePlacesAbove_isGaloisStable
          (K := K) (L := L) S)
    letI :=
      relativePrincipalSupportedIntersectionAction
        (K := K) (L := L) S
    sUnitEquivRelativePrincipalSupportedIntersection
        (K := K) (L := L) S (σ • x) =
      σ •
        sUnitEquivRelativePrincipalSupportedIntersection
          (K := K) (L := L) S x := by
  let :=
    sUnitMulDistribMulAction K L
      (finitePlacesAbove (K := K) (L := L) S)
      (finitePlacesAbove_isGaloisStable
        (K := K) (L := L) S)
  let :=
    relativePrincipalSupportedIntersectionAction
      (K := K) (L := L) S
  apply Subtype.ext
  apply Subtype.ext
  change
    RelativeIdeleGroup.principalIdele K L
        (((σ • x :
          SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S)) :
          Lˣ)) =
      σ • RelativeIdeleGroup.principalIdele K L (x : Lˣ)
  rw [sUnit_smul_coe]
  exact
    (RelativeIdeleGroup.smul_principalIdele
      K L σ (x : Lˣ)).symm

noncomputable def ramifiedBaseFinitePlaces :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)).toFinset

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem mem_ramifiedBaseFinitePlaces_iff
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ ramifiedBaseFinitePlaces (K := K) (L := L) ↔
      ∃ W : HeightOneSpectrum (𝓞 L),
        W.asIdeal.LiesOver v.asIdeal ∧
          ¬ Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
  simp [ramifiedBaseFinitePlaces]

noncomputable def ideleClassHerbrandSupport :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact
    (IdeleGroup.sufficientlyLargeFiniteSet (K := L)).image
        (finitePlaceBelow (K := K)) ∪
      ramifiedBaseFinitePlaces (K := K) (L := L)

omit [FiniteDimensional K L] [IsGalois K L] in

theorem sufficientlyLargeFiniteSet_subset_finitePlacesAbove_support :
    (IdeleGroup.sufficientlyLargeFiniteSet (K := L) :
        Set (HeightOneSpectrum (𝓞 L))) ⊆
      ((finitePlacesAbove
          (K := K) (L := L)
          (ideleClassHerbrandSupport (K := K) (L := L)) :
            Finset (HeightOneSpectrum (𝓞 L))) :
        Set (HeightOneSpectrum (𝓞 L))) := by
  intro W hW
  change W ∈ finitePlacesAbove
    (K := K) (L := L)
    (ideleClassHerbrandSupport (K := K) (L := L))
  rw [mem_finitePlacesAbove_iff]
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨W, hW, rfl⟩

omit [FiniteDimensional K L] [IsGalois K L] in

theorem supportedAboveHerbrandSupport_sup_principal_eq_top :
    IdeleGroup.supportedAt (K := L)
        (finitePlacesAbove
          (K := K) (L := L)
          (ideleClassHerbrandSupport (K := K) (L := L)) : Set _) ⊔
      IdeleGroup.principalSubgroup L = ⊤ := by
  apply top_unique
  rw [← IdeleGroup.supportedAt_sup_principalSubgroup_eq_top
    (K := L)]
  exact sup_le_sup
    (IdeleGroup.supportedAt_mono
      (sufficientlyLargeFiniteSet_subset_finitePlacesAbove_support
      (K := K) (L := L)))
    le_rfl

omit [IsGalois K L] in

theorem relativeSupportedAboveHerbrandSupport_sup_principal_eq_top :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L)
          (ideleClassHerbrandSupport (K := K) (L := L)) ⊔
        RelativeIdeleGroup.principalSubgroup K L =
      ⊤ :=
  relativeIdeleSupported_sup_principal_eq_top
    (K := K) (L := L)
    (ideleClassHerbrandSupport (K := K) (L := L))
    (supportedAboveHerbrandSupport_sup_principal_eq_top
      (K := K) (L := L))

omit [FiniteDimensional K L] [IsGalois K L] in

theorem isUnramifiedAt_of_notMem_ideleClassHerbrandSupport
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉ ideleClassHerbrandSupport (K := K) (L := L))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : finitePlaceBelow (K := K) W = v) :
    Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
  classical
  by_contra hram
  apply hv
  apply Finset.mem_union_right
  rw [mem_ramifiedBaseFinitePlaces_iff]
  refine ⟨W, ?_, hram⟩
  exact ⟨(congrArg HeightOneSpectrum.asIdeal hW).symm⟩
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.TorsionQuotientEquiv
section
open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation

noncomputable def torsionQuotientEquivOfZHatMulDecomposition
    (G T : Type*) [CommGroup G] [CommGroup T]
    [TopologicalSpace G] [TopologicalSpace T]
    [IsTopologicalGroup G] [IsTopologicalGroup T]
    [CompactSpace G]
    (E : G ≃ₜ* Multiplicative ZHat × T)
    (hT : Dense (CommGroup.torsion T : Set T)) :
    G ⧸ (CommGroup.torsion G).topologicalClosure ≃ₜ*
      Multiplicative ZHat := by
  let fstHom :
      Multiplicative ZHat × T →*
        Multiplicative ZHat :=
    MonoidHom.fst _ _
  let freePart : G →* Multiplicative ZHat :=
    fstHom.comp E.toMonoidHom
  have hpreTorsion :
      E ⁻¹'
          (CommGroup.torsion
              (Multiplicative ZHat × T) :
            Set (Multiplicative ZHat × T)) =
        (CommGroup.torsion G : Set G) := by
    ext x
    change IsOfFinOrder (E x) ↔ IsOfFinOrder x
    exact Function.Injective.isOfFinOrder_iff
      (f := E.toMonoidHom) E.injective
  have hpreClosure :
      E ⁻¹'
          closure
            (CommGroup.torsion
                (Multiplicative ZHat × T) :
              Set (Multiplicative ZHat × T)) =
        closure (CommGroup.torsion G : Set G) := by
    calc
      E ⁻¹'
          closure
            (CommGroup.torsion
                (Multiplicative ZHat × T) :
              Set (Multiplicative ZHat × T)) =
          closure
            (E ⁻¹'
              (CommGroup.torsion
                  (Multiplicative ZHat × T) :
                Set (Multiplicative ZHat × T))) :=
        E.toHomeomorph.preimage_closure _
      _ = closure (CommGroup.torsion G : Set G) := by
        rw [hpreTorsion]
  have hkerFst :
      fstHom.ker =
        (CommGroup.torsion
          (Multiplicative ZHat × T)).topologicalClosure := by
    rw [ClassFormation.topologicalClosure_torsion_zHatMul_prod T hT]
    ext x
    rcases x with ⟨x, y⟩
    change x = 1 ↔
      x ∈ (⊥ : Subgroup (Multiplicative ZHat)) ∧
        y ∈ (⊤ : Subgroup T)
    simp
  have hker :
      freePart.ker =
        (CommGroup.torsion G).topologicalClosure := by
    ext x
    change fstHom (E x) = 1 ↔
      x ∈ closure (CommGroup.torsion G : Set G)
    rw [← MonoidHom.mem_ker, hkerFst]
    exact Set.ext_iff.mp hpreClosure x
  have hsurj : Function.Surjective freePart := by
    intro z
    refine ⟨E.symm (z, 1), ?_⟩
    change fstHom (E (E.symm (z, 1))) = z
    rw [E.apply_symm_apply]
    rfl
  let e :
      G ⧸ (CommGroup.torsion G).topologicalClosure ≃*
        Multiplicative ZHat :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        freePart hsurj)
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivOfCompactToT2
        e
        (by
          rw [←
            QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
          exact continuous_fst.comp E.continuous_toFun)

end KummerTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Norm
section
open scoped NumberField TensorProduct RestrictedProduct
open NumberField IsDedekindDomain

noncomputable section

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField L] [IsGalois K L] in

theorem exists_relativeIdele_norm_eq_of_localTensorPreimages
    (a : IdeleGroup K)
    (zInfinite :
      ∀ w : InfinitePlace K,
        (w.Completion ⊗[K] L)ˣ)
    (zFinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        (w.adicCompletion K ⊗[K] L)ˣ)
    (hInfinite :
      ∀ w : InfinitePlace K,
        infiniteTensorDetNorm (K := K) (L := L) w
            (zInfinite w) =
          IdeleGroup.infiniteComponent w a)
    (hFinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        localTensorNorm
            (K := K) (L := L) w (zFinite w) =
          IdeleGroup.finiteComponent w a)
    (hIntegral :
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        RelativeBasisIntegralUnitAt
          (K := K) (L := L) w (zFinite w)) :
    ∃ z : RelativeIdeleGroup K L,
      RelativeIdeleGroup.norm K L z = a := by
  let d : RelativeLocalIdeleData (K := K) (L := L) :=
    { infinite := zInfinite
      finite := zFinite
      eventually_integral := fun i =>
        hIntegral.mono fun w hw =>
          relativeBasisIntegralAt_repr_mem
            (K := K) (L := L) w _ hw.1 i
      eventually_inverse_integral := fun i =>
        hIntegral.mono fun w hw =>
          relativeBasisIntegralAt_repr_mem
            (K := K) (L := L) w _ hw.2 i }
  refine
    ⟨relativeIdeleOfLocalData (K := K) (L := L) d, ?_⟩
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeIdeleOfLocalData
              (K := K) (L := L) d)) =
        IdeleGroup.infiniteComponent w a
    rw [RelativeIdeleGroup.infiniteComponent_norm,
      relativeIdeleOfLocalData_infiniteComponent]
    exact hInfinite w
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeIdeleOfLocalData
              (K := K) (L := L) d)) =
        IdeleGroup.finiteComponent w a
    rw [RelativeIdeleGroup.finiteComponent_norm,
      relativeIdeleOfLocalData_finiteComponent]
    exact hFinite w

omit [NumberField L] [IsGalois K L] in

theorem idele_mem_relativeNorm_range_of_localNorms_with_integralPreimages
    (a : IdeleGroup K)
    (hInfinite :
      ∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a ∈
          infiniteTensorNormSubgroup
            (K := K) (L := L) w)
    (zFinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        (w.adicCompletion K ⊗[K] L)ˣ)
    (hFinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        localTensorNorm
            (K := K) (L := L) w (zFinite w) =
          IdeleGroup.finiteComponent w a)
    (hIntegral :
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        RelativeBasisIntegralUnitAt
          (K := K) (L := L) w (zFinite w)) :
    a ∈ (RelativeIdeleGroup.norm K L).range := by
  have hInfinite' :
      ∀ w : InfinitePlace K,
        ∃ z : (w.Completion ⊗[K] L)ˣ,
          infiniteTensorDetNorm (K := K) (L := L) w z =
            IdeleGroup.infiniteComponent w a := by
    intro w
    simpa [infiniteTensorNormSubgroup] using hInfinite w
  choose zInfinite hNorm using hInfinite'
  obtain ⟨z, hz⟩ :=
    exists_relativeIdele_norm_eq_of_localTensorPreimages
      (K := K) (L := L) a zInfinite zFinite hNorm hFinite hIntegral
  exact ⟨z, hz⟩

omit [NumberField L] [IsGalois K L] in

theorem finiteComponent_mem_localTensorNorm_range_of_mem_relativeNorm_range
    (a : IdeleGroup K)
    (ha : a ∈ (RelativeIdeleGroup.norm K L).range)
    (w : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup.finiteComponent w a ∈
      (localTensorNorm
        (K := K) (L := L) w).range := by
  obtain ⟨z, rfl⟩ := ha
  exact
    ⟨RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z,
      (RelativeIdeleGroup.finiteComponent_norm
        (K := K) (L := L) w z).symm⟩

omit [NumberField L] [IsGalois K L] in

theorem infiniteComponent_mem_infiniteTensorNormSubgroup_of_mem_relativeNorm_range
    (a : IdeleGroup K)
    (ha : a ∈ (RelativeIdeleGroup.norm K L).range)
    (w : InfinitePlace K) :
    IdeleGroup.infiniteComponent w a ∈
      infiniteTensorNormSubgroup
        (K := K) (L := L) w := by
  obtain ⟨z, rfl⟩ := ha
  exact
    ⟨RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w z,
      (RelativeIdeleGroup.infiniteComponent_norm
        (K := K) (L := L) w z).symm⟩

theorem mem_relativeIdeleNorm_range_iff_localTensorNorms
    (a : IdeleGroup K) :
    a ∈ (RelativeIdeleGroup.norm K L).range ↔
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a ∈
          infiniteTensorNormSubgroup
            (K := K) (L := L) w) ∧
      (∀ w : HeightOneSpectrum (𝓞 K),
        IdeleGroup.finiteComponent w a ∈
          (localTensorNorm
            (K := K) (L := L) w).range) := by
  constructor
  · intro ha
    exact
      ⟨fun w =>
          infiniteComponent_mem_infiniteTensorNormSubgroup_of_mem_relativeNorm_range
            (K := K) (L := L) a ha w,
        fun w =>
          finiteComponent_mem_localTensorNorm_range_of_mem_relativeNorm_range
            (K := K) (L := L) a ha w⟩
  · rintro ⟨hInfinite, hFinite⟩
    have hChoice :
        ∀ w : HeightOneSpectrum (𝓞 K),
          ∃ z : (w.adicCompletion K ⊗[K] L)ˣ,
            localTensorNorm
                (K := K) (L := L) w z =
              IdeleGroup.finiteComponent w a ∧
            (IdeleGroup.finiteComponent w a ∈
                (w.adicCompletionIntegers K).units →
              RelativeLocalTensorDecompositionIntegralUnitAt
                (K := K) (L := L) w z) := by
      intro w
      by_cases hwUnit :
          IdeleGroup.finiteComponent w a ∈
            (w.adicCompletionIntegers K).units
      · obtain ⟨z, hz, hzIntegral⟩ :=
          exists_localTensorDecompositionIntegralUnit_localTensorNorm_eq
            (K := K) (L := L) w
            (IdeleGroup.finiteComponent w a)
            (hFinite w) hwUnit
        exact ⟨z, hz, fun _ => hzIntegral⟩
      · obtain ⟨z, hz⟩ := hFinite w
        exact ⟨z, hz, fun h => (hwUnit h).elim⟩
    choose zFinite hFiniteNorm hFiniteIntegral using hChoice
    have hEventuallyUnit :
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          IdeleGroup.finiteComponent w a ∈
            (w.adicCompletionIntegers K).units := by
      simpa [IdeleGroup.finiteComponent_apply] using
        FiniteIdeleGroup.eventually_mem_localUnits a.2
    have hIntegral :
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          RelativeBasisIntegralUnitAt
            (K := K) (L := L) w (zFinite w) := by
      filter_upwards [
        hEventuallyUnit,
        (integralTensorComparisonBadPlaces
          (K := K) (L := L)).eventually_cofinite_notMem] with
          w hwUnit hwBad
      exact
        localTensorDecompositionIntegralUnit_imp_relativeBasisIntegralUnitAt_of_notMem
          (K := K) (L := L) w hwBad
          (hFiniteIntegral w hwUnit)
    exact
      idele_mem_relativeNorm_range_of_localNorms_with_integralPreimages
        (K := K) (L := L) a hInfinite zFinite hFiniteNorm hIntegral
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.TorsionQuotientMk
section
open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation

@[simp]
theorem torsionQuotientEquivOfZHatMulDecomposition_mk
    (G T : Type*) [CommGroup G] [CommGroup T]
    [TopologicalSpace G] [TopologicalSpace T]
    [IsTopologicalGroup G] [IsTopologicalGroup T]
    [CompactSpace G]
    (E : G ≃ₜ* Multiplicative ZHat × T)
    (hT : Dense (CommGroup.torsion T : Set T))
    (g : G) :
    torsionQuotientEquivOfZHatMulDecomposition
        G T E hT (QuotientGroup.mk g) =
      (E g).1 := by
  rfl

end KummerTheory
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.Monogeneity
section
noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ResidueField
namespace Higher

open scoped Polynomial

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [FiniteDimensional K L] [base.valuation.HasExtension target.valuation]
variable [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in

theorem map_maximalIdeal_eq_pow_ramificationIdx_dvf :
    Ideal.map (algebraMap base.valuationSubring target.valuationSubring)
        base.maximalIdeal =
      target.maximalIdeal ^
        Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal := by
  let i := algebraMap base.valuationSubring target.valuationSubring
  let p := base.maximalIdeal
  let P := target.maximalIdeal
  have hi : Function.Injective i := by
    intro a b hab
    apply Subtype.ext
    apply (algebraMap K L).injective
    exact congrArg Subtype.val hab
  have hp0 : p ≠ ⊥ :=
    IsDiscreteValuationRing.not_a_field base.valuationSubring
  have hmap0 : Ideal.map i p ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hi).not.mpr hp0
  obtain ⟨pi, hpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  obtain ⟨m, hm⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hmap0 hpi
  have hmapPow : Ideal.map i p = P ^ m := by
    rw [hm, show P = IsLocalRing.maximalIdeal target.valuationSubring from rfl,
      hpi.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hnot : ¬ Ideal.map i p ≤ P ^ (m + 1) := by
    rw [hmapPow]
    exact not_le_of_gt
      (Ideal.pow_succ_lt_pow
        (IsDiscreteValuationRing.not_a_field target.valuationSubring) m)
  have he : Ideal.ramificationIdx' p P = m :=
    Ideal.ramificationIdx'_spec (by rw [hmapPow]) hnot
  change Ideal.map i p = P ^ Ideal.ramificationIdx' p P
  rw [he]
  exact hmapPow

omit [FiniteDimensional K L] [IsGalois K L] in

theorem residueField_finiteDimensional_of_moduleFinite_dvf
    [Module.Finite base.valuationSubring target.valuationSubring] :
    FiniteDimensional base.residueField target.residueField := by
  refine FiniteDimensional.of_finrank_pos
    (K := base.residueField) (V := target.residueField) ?_
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_liesOver_of_hasExtension
      (L := L) base.valuation target.valuation
  change 0 < Module.finrank
    (base.valuationSubring ⧸ base.maximalIdeal)
    (target.valuationSubring ⧸ target.maximalIdeal)
  have h := target.maximalIdeal.inertiaDeg_pos base.valuationSubring
  rw [Ideal.inertiaDeg_eq_of_isMaximal base.maximalIdeal target.maximalIdeal] at h
  exact h

omit [FiniteDimensional K L] [IsGalois K L] in

theorem exists_base_polynomial_lift_residue_eq_dvf
    (fbar : base.residueField[X]) :
    ∃ P : base.valuationSubring[X], P.map base.residueMap = fbar :=
  Polynomial.map_surjective base.residueMap base.residue_surjective fbar

omit [FiniteDimensional K L] [IsGalois K L] in

theorem base_polynomial_lift_target_reduction_eq_dvf
    {P : base.valuationSubring[X]} {fbar : base.residueField[X]}
    (hP : P.map base.residueMap = fbar) :
    (P.map (algebraMap base.valuationSubring target.valuationSubring)).map
        target.residueMap =
      fbar.map (algebraMap base.residueField target.residueField) := by
  rw [← hP]
  ext k
  rw [algebraMap_eq_map_algebraMap]
  simp only [Polynomial.coeff_map]
  exact
    (IsLocalRing.ResidueField.map_residue
      (algebraMap base.valuationSubring target.valuationSubring)
      (P.coeff k)).symm

omit [FiniteDimensional K L] [IsGalois K L] in

theorem polynomial_eval_mem_maximalIdeal_of_reduced_eval_eq_zero_dvf
    {P : Polynomial target.valuationSubring} {a : target.valuationSubring}
    (hroot : (P.map target.residueMap).eval (target.residueMap a) = 0) :
    P.eval a ∈ target.maximalIdeal := by
  rw [← target.residue_eq_zero_iff]
  calc
    target.residueMap (P.eval a) =
        (P.map target.residueMap).eval (target.residueMap a) := by
      exact
        (Polynomial.eval_map_apply
          (f := target.residueMap) (p := P) a).symm
    _ = 0 := hroot

omit [FiniteDimensional K L] [IsGalois K L] in

theorem polynomial_derivative_eval_isUnit_of_reduced_ne_zero_dvf
    {P : Polynomial target.valuationSubring} {a : target.valuationSubring}
    (hsimple :
      ((P.map target.residueMap).derivative).eval
        (target.residueMap a) ≠ 0) :
    IsUnit (P.derivative.eval a) := by
  apply (target.residue_ne_zero_iff_isUnit (P.derivative.eval a)).1
  calc
    target.residueMap (P.derivative.eval a) =
        (P.derivative.map target.residueMap).eval
          (target.residueMap a) := by
      exact
        (Polynomial.eval_map_apply
          (f := target.residueMap) (p := P.derivative) a).symm
    _ = ((P.map target.residueMap).derivative).eval
          (target.residueMap a) := by
      rw [Polynomial.derivative_map]
    _ ≠ 0 := hsimple

omit [FiniteDimensional K L] [IsGalois K L] in

theorem polynomial_eval_add_uniformizer_isUniformizer_dvf
    {P : Polynomial target.valuationSubring}
    {a pi : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hdeep : P.eval a ∈ target.maximalIdeal ^ 2)
    (hderiv : IsUnit (P.derivative.eval a)) :
    target.valuation.IsUniformizer
      ((P.eval (a + pi) : target.valuationSubring) : L) := by
  let q : Polynomial target.valuationSubring :=
    P /ₘ (Polynomial.X - Polynomial.C a)
  have hdecomp :
      P = Polynomial.C (P.eval a) +
        (Polynomial.X - Polynomial.C a) * q := by
    dsimp [q]
    calc
      P = P %ₘ (Polynomial.X - Polynomial.C a) +
          (Polynomial.X - Polynomial.C a) *
            (P /ₘ (Polynomial.X - Polynomial.C a)) :=
        (Polynomial.modByMonic_add_div P
          (Polynomial.X - Polynomial.C a)).symm
      _ = Polynomial.C (P.eval a) +
          (Polynomial.X - Polynomial.C a) *
            (P /ₘ (Polynomial.X - Polynomial.C a)) := by
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval]
  have hEval :
      P.eval (a + pi) = P.eval a + pi * q.eval (a + pi) := by
    rw [hdecomp]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub]
  have hqEval : q.eval a = P.derivative.eval a := by
    simpa [q] using
      ValuationTheory.DiscreteValuationField.divByMonic_X_sub_C_eval_eq_derivative_eval
        (p := P) a
  have hqUnit : IsUnit (q.eval a) := by
    simpa [hqEval] using hderiv
  have hpiMem : pi ∈ target.maximalIdeal :=
    target.uniformizer_mem_maximalIdeal hpi
  have hPMem : P.eval (a + pi) ∈ target.maximalIdeal := by
    have haMem : P.eval a ∈ target.maximalIdeal := by
      simpa using
        Ideal.pow_le_pow_right (show 1 ≤ 2 by norm_num) hdeep
    rw [hEval]
    exact Ideal.add_mem _ haMem
      (Ideal.mul_mem_right (q.eval (a + pi)) target.maximalIdeal hpiMem)
  have hqdiff :
      q.eval (a + pi) - q.eval a ∈ target.maximalIdeal := by
    have harg : (a + pi) - a ∈ target.maximalIdeal := by
      simpa using hpiMem
    simpa using
      polynomial_eval₂_sub_mem_of_sub_mem
        (f := RingHom.id target.valuationSubring)
        (I := target.maximalIdeal)
        (x := a + pi) (y := a) harg q
  have hpiqdiff :
      pi * (q.eval (a + pi) - q.eval a) ∈ target.maximalIdeal ^ 2 := by
    simpa [pow_two] using
      (Ideal.mul_mem_mul hpiMem hqdiff :
        pi * (q.eval (a + pi) - q.eval a) ∈
          target.maximalIdeal * target.maximalIdeal)
  have herr :
      P.eval (a + pi) - pi * q.eval a ∈ target.maximalIdeal ^ 2 := by
    have hre :
        P.eval (a + pi) - pi * q.eval a =
          P.eval a + pi * (q.eval (a + pi) - q.eval a) := by
      rw [hEval]
      ring
    rw [hre]
    exact Ideal.add_mem _ hdeep hpiqdiff
  have hnot : P.eval (a + pi) ∉ target.maximalIdeal ^ 2 := by
    intro hsquare
    have hmain : pi * q.eval a ∈ target.maximalIdeal ^ 2 := by
      have hsub := Ideal.sub_mem _ hsquare herr
      convert hsub using 1
      ring
    exact target.uniformizer_mul_unit_not_mem_maximalIdeal_sq
      hpi hqUnit hmain
  exact target.isUniformizer_of_mem_maximalIdeal_of_not_mem_maximalIdeal_sq
    hPMem hnot

omit [FiniteDimensional K L] [IsGalois K L] in

theorem exists_residue_eq_polynomial_eval_isUniformizer_dvf
    {P : Polynomial target.valuationSubring}
    {a pi : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hP : P.eval a ∈ target.maximalIdeal)
    (hderiv : IsUnit (P.derivative.eval a)) :
    ∃ y : target.valuationSubring,
      target.residueMap y = target.residueMap a ∧
        target.valuation.IsUniformizer ((P.eval y : target.valuationSubring) : L) := by
  by_cases hdeep : P.eval a ∈ target.maximalIdeal ^ 2
  · refine ⟨a + pi, ?_, ?_⟩
    · rw [residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := target.valuationSubring)]
      simpa using target.uniformizer_mem_maximalIdeal hpi
    · exact polynomial_eval_add_uniformizer_isUniformizer_dvf
        (target := target) hpi hdeep hderiv
  · exact
      ⟨a, rfl,
        target.isUniformizer_of_mem_maximalIdeal_of_not_mem_maximalIdeal_sq
          hP hdeep⟩

omit [FiniteDimensional K L] [IsGalois K L] in

theorem base_polynomial_aeval_residue_eq_dvf
    (P : base.valuationSubring[X]) (a : target.valuationSubring) :
    target.residueMap (Polynomial.aeval a P) =
      ((P.map base.residueMap).map
        (algebraMap base.residueField target.residueField)).eval
          (target.residueMap a) := by
  calc
    target.residueMap (Polynomial.aeval a P) =
        ((P.map
          (algebraMap base.valuationSubring target.valuationSubring)).map
            target.residueMap).eval (target.residueMap a) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact
        (Polynomial.eval_map_apply
          (f := target.residueMap)
          (p := P.map
            (algebraMap base.valuationSubring target.valuationSubring))
          a).symm
    _ =
        ((P.map base.residueMap).map
          (algebraMap base.residueField target.residueField)).eval
            (target.residueMap a) := by
      rw [base_polynomial_lift_target_reduction_eq_dvf
        (base := base) (target := target)
        (P := P) (fbar := P.map base.residueMap) rfl]

omit [FiniteDimensional K L] [IsGalois K L] in

theorem exists_mem_adjoin_residue_eq_dvf
    [Algebra.IsAlgebraic base.residueField target.residueField]
    {a : target.valuationSubring}
    (hprim :
      IntermediateField.adjoin base.residueField
          ({target.residueMap a} : Set target.residueField) =
        (⊤ : IntermediateField base.residueField target.residueField))
    (zbar : target.residueField) :
    ∃ z : target.valuationSubring,
      z ∈ Algebra.adjoin base.valuationSubring
          ({a} : Set target.valuationSubring) ∧
        target.residueMap z = zbar := by
  have htop :
      Algebra.adjoin base.residueField
          ({target.residueMap a} : Set target.residueField) =
        (⊤ : Subalgebra base.residueField target.residueField) :=
    Algebra.adjoin_eq_top_of_primitive_element
      (Algebra.IsAlgebraic.isAlgebraic (target.residueMap a)) hprim
  have hz :
      zbar ∈ Algebra.adjoin base.residueField
          ({target.residueMap a} : Set target.residueField) := by
    simp [htop]
  rcases Algebra.adjoin_mem_exists_aeval
      base.residueField (target.residueMap a) hz with
    ⟨fbar, hfbar⟩
  rcases exists_base_polynomial_lift_residue_eq_dvf
      (base := base) fbar with
    ⟨P, hP⟩
  refine ⟨Polynomial.aeval a P, ?_, ?_⟩
  · exact
      Polynomial.aeval_mem_adjoin_singleton
        (R := base.valuationSubring) (p := P) a
  · rw [base_polynomial_aeval_residue_eq_dvf
      (base := base) (target := target) P a, hP]
    simpa [Polynomial.aeval_def] using hfbar

omit [FiniteDimensional K L] [IsGalois K L] in

theorem exists_mem_adjoin_sub_mem_maximalIdeal_dvf
    [Algebra.IsAlgebraic base.residueField target.residueField]
    {a : target.valuationSubring}
    (hprim :
      IntermediateField.adjoin base.residueField
          ({target.residueMap a} : Set target.residueField) =
        (⊤ : IntermediateField base.residueField target.residueField))
    (z : target.valuationSubring) :
    ∃ y : target.valuationSubring,
      y ∈ Algebra.adjoin base.valuationSubring
          ({a} : Set target.valuationSubring) ∧
        z - y ∈ target.maximalIdeal := by
  rcases exists_mem_adjoin_residue_eq_dvf
      (base := base) (target := target) hprim
      (target.residueMap z) with
    ⟨y, hy, hyres⟩
  refine ⟨y, hy, ?_⟩
  rw [← target.residue_eq_zero_iff, map_sub, hyres, sub_self]

omit [FiniteDimensional K L] [IsGalois K L] in

theorem exists_mem_adjoin_sub_mem_maximalIdeal_pow_dvf
    [Algebra.IsAlgebraic base.residueField target.residueField]
    {P : base.valuationSubring[X]} {a : target.valuationSubring}
    (hprim :
      IntermediateField.adjoin base.residueField
          ({target.residueMap a} : Set target.residueField) =
        (⊤ : IntermediateField base.residueField target.residueField))
    (hpi :
      target.valuation.IsUniformizer
        (Polynomial.aeval a P : L))
    (n : ℕ) (z : target.valuationSubring) :
    ∃ y : target.valuationSubring,
      y ∈ Algebra.adjoin base.valuationSubring
          ({a} : Set target.valuationSubring) ∧
        z - y ∈ target.maximalIdeal ^ n := by
  let pi : target.valuationSubring := Polynomial.aeval a P
  let A : Subalgebra base.valuationSubring target.valuationSubring :=
    Algebra.adjoin base.valuationSubring ({a} : Set target.valuationSubring)
  have hpiA : pi ∈ A := by
    exact
      Polynomial.aeval_mem_adjoin_singleton
        (R := base.valuationSubring) (p := P) a
  induction n generalizing z with
  | zero =>
      refine ⟨0, A.zero_mem, ?_⟩
      simp
  | succ n ih =>
      rcases ih z with ⟨y, hyA, hdiff⟩
      have hdiv : pi ^ n ∣ z - y := by
        exact
          (target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
            (pi := pi) (x := z - y) hpi n).1
            (by simpa [pi] using hdiff)
      rcases hdiv with ⟨b, hb⟩
      rcases exists_mem_adjoin_sub_mem_maximalIdeal_dvf
          (base := base) (target := target) (a := a) hprim b with
        ⟨c, hcA, hbc⟩
      refine ⟨y + pi ^ n * c, ?_, ?_⟩
      · exact A.add_mem hyA (A.mul_mem (A.pow_mem hpiA n) hcA)
      · have hpiPow : pi ^ n ∈ target.maximalIdeal ^ n := by
          exact
            (target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
              (pi := pi) (x := pi ^ n) hpi n).2
              ⟨1, by rw [mul_one]⟩
        have hmul :
            pi ^ n * (b - c) ∈
              target.maximalIdeal ^ n * target.maximalIdeal :=
          Ideal.mul_mem_mul hpiPow hbc
        have hre : z - (y + pi ^ n * c) = pi ^ n * (b - c) := by
          calc
            z - (y + pi ^ n * c) = (z - y) - pi ^ n * c := by ring
            _ = pi ^ n * b - pi ^ n * c := by rw [hb]
            _ = pi ^ n * (b - c) := by ring
        rw [hre]
        simpa [pow_succ] using hmul

omit [FiniteDimensional K L] [IsGalois K L] in

theorem exists_primitive_residue_lift_polynomial_uniformizer_dvf
    [FiniteDimensional base.residueField target.residueField]
    [Algebra.IsSeparable base.residueField target.residueField] :
    ∃ P : base.valuationSubring[X], ∃ a : target.valuationSubring,
      IntermediateField.adjoin base.residueField
          ({target.residueMap a} : Set target.residueField) =
        (⊤ : IntermediateField base.residueField target.residueField) ∧
      target.valuation.IsUniformizer (Polynomial.aeval a P : L) ∧
      IsUnit
        ((P.map
          (algebraMap base.valuationSubring target.valuationSubring)).derivative.eval a) := by
  rcases Field.exists_primitive_element
      base.residueField target.residueField with
    ⟨xbar, hprim⟩
  have hsep : IsSeparable base.residueField xbar :=
    Algebra.IsSeparable.isSeparable base.residueField xbar
  let fbar : base.residueField[X] := minpoly base.residueField xbar
  rcases exists_base_polynomial_lift_residue_eq_dvf
      (base := base) fbar with
    ⟨P, hP⟩
  rcases target.residue_surjective xbar with ⟨a0, ha0⟩
  rcases target.exists_uniformizer with ⟨pi, hpi⟩
  let Q : target.valuationSubring[X] :=
    P.map (algebraMap base.valuationSubring target.valuationSubring)
  have hred :
      Q.map target.residueMap =
        fbar.map (algebraMap base.residueField target.residueField) := by
    exact base_polynomial_lift_target_reduction_eq_dvf
      (base := base) (target := target) hP
  have hrootbar :
      (fbar.map
        (algebraMap base.residueField target.residueField)).eval xbar = 0 := by
    dsimp [fbar]
    rw [Polynomial.eval_map_algebraMap]
    exact minpoly.aeval base.residueField xbar
  have hsimplebar :
      ((fbar.map
        (algebraMap base.residueField target.residueField)).derivative).eval
          xbar ≠ 0 := by
    dsimp [fbar]
    rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact hsep.aeval_derivative_ne_zero
      (minpoly.aeval base.residueField xbar)
  have hroot :
      (Q.map target.residueMap).eval (target.residueMap a0) = 0 := by
    rw [hred, ha0]
    exact hrootbar
  have hsimple :
      ((Q.map target.residueMap).derivative).eval
          (target.residueMap a0) ≠ 0 := by
    rw [hred, ha0]
    exact hsimplebar
  have hQmem : Q.eval a0 ∈ target.maximalIdeal :=
    polynomial_eval_mem_maximalIdeal_of_reduced_eval_eq_zero_dvf
      (target := target) hroot
  have hQderiv : IsUnit (Q.derivative.eval a0) :=
    polynomial_derivative_eval_isUnit_of_reduced_ne_zero_dvf
      (target := target) hsimple
  rcases exists_residue_eq_polynomial_eval_isUniformizer_dvf
      (target := target) (P := Q) (a := a0) (pi := pi)
      hpi hQmem hQderiv with
    ⟨a, hares, hauniform⟩
  have hsimpleA :
      ((Q.map target.residueMap).derivative).eval
          (target.residueMap a) ≠ 0 := by
    rw [hares]
    exact hsimple
  have hderivA : IsUnit (Q.derivative.eval a) :=
    polynomial_derivative_eval_isUnit_of_reduced_ne_zero_dvf
      (target := target) hsimpleA
  refine ⟨P, a, ?_, ?_, ?_⟩
  · rw [hares, ha0]
    exact hprim
  · have heval : Q.eval a = Polynomial.aeval a P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [← heval]
    exact hauniform
  · exact hderivA

theorem exists_valuationSubring_generator_data_of_uniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    [Algebra.IsSeparable base.residueField target.residueField] :
    ∃ P : base.valuationSubring[X], ∃ a : target.valuationSubring,
      IntermediateField.adjoin base.residueField
          ({target.residueMap a} : Set target.residueField) =
        (⊤ : IntermediateField base.residueField target.residueField) ∧
      target.valuation.IsUniformizer (Polynomial.aeval a P : L) ∧
      IsUnit
        ((P.map
          (algebraMap base.valuationSubring target.valuationSubring)).derivative.eval a) ∧
      Algebra.adjoin base.valuationSubring
          ({a} : Set target.valuationSubring) =
        (⊤ : Subalgebra base.valuationSubring target.valuationSubring) := by
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    target_valuationSubring_moduleFinite_of_uniqueExtension
      (base := base) (target := target) huniq
  let : FiniteDimensional base.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite_dvf
      (base := base) (target := target)
  rcases exists_primitive_residue_lift_polynomial_uniformizer_dvf
      (base := base) (target := target) with
    ⟨P, a, hprim, hpi, hderiv⟩
  let A : Subalgebra base.valuationSubring target.valuationSubring :=
    Algebra.adjoin base.valuationSubring ({a} : Set target.valuationSubring)
  let e : ℕ :=
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal
  have hmap :
      Ideal.map (algebraMap base.valuationSubring target.valuationSubring)
          base.maximalIdeal =
        target.maximalIdeal ^ e := by
    exact map_maximalIdeal_eq_pow_ramificationIdx_dvf
      (base := base) (target := target)
  have htop :
      (⊤ : Submodule base.valuationSubring target.valuationSubring) ≤
        A.toSubmodule ⊔
          base.maximalIdeal •
            (⊤ : Submodule base.valuationSubring target.valuationSubring) := by
    intro z _hz
    rcases exists_mem_adjoin_sub_mem_maximalIdeal_pow_dvf
        (base := base) (target := target) (P := P) (a := a)
        hprim hpi e z with
      ⟨y, hyA, hdiff⟩
    have hySub : y ∈ A.toSubmodule := by
      simpa [A] using hyA
    have hdiffMap :
        z - y ∈
          Ideal.map
            (algebraMap base.valuationSubring target.valuationSubring)
            base.maximalIdeal := by
      rw [hmap]
      exact hdiff
    have hdiffSmul :
        z - y ∈
          base.maximalIdeal •
            (⊤ : Submodule base.valuationSubring target.valuationSubring) := by
      simpa [Ideal.smul_top_eq_map] using hdiffMap
    have hsum :
        y + (z - y) ∈
          A.toSubmodule ⊔
            base.maximalIdeal •
              (⊤ : Submodule base.valuationSubring target.valuationSubring) :=
      Submodule.add_mem_sup hySub hdiffSmul
    have hsumEq : y + (z - y) = z := by ring
    rw [hsumEq] at hsum
    exact hsum
  have hjac :
      base.maximalIdeal ≤
        Ideal.jacobson (⊥ : Ideal base.valuationSubring) := by
    simpa using
      (IsLocalRing.maximalIdeal_le_jacobson
        (⊥ : Ideal base.valuationSubring))
  have hle :
      (⊤ : Submodule base.valuationSubring target.valuationSubring) ≤
        A.toSubmodule :=
    Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := base.maximalIdeal) (N := A.toSubmodule)
      (N' := (⊤ : Submodule base.valuationSubring target.valuationSubring))
      Module.Finite.fg_top hjac htop
  have hA : A.toSubmodule = ⊤ := le_antisymm le_top hle
  exact ⟨P, a, hprim, hpi, hderiv, Algebra.toSubmodule_eq_top.mp hA⟩

theorem exists_valuationSubring_adjoin_eq_top_of_uniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    [Algebra.IsSeparable base.residueField target.residueField] :
    ∃ a : target.valuationSubring,
      Algebra.adjoin base.valuationSubring
          ({a} : Set target.valuationSubring) =
        (⊤ : Subalgebra base.valuationSubring target.valuationSubring) := by
  rcases exists_valuationSubring_generator_data_of_uniqueExtension
      (base := base) (target := target) huniq with
    ⟨_P, a, _hprim, _hpi, _hderiv, ha⟩
  exact ⟨a, ha⟩

end Higher
end RamificationTheory.HilbertRamification
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.CyclotomicQuotient
section
open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation

noncomputable def zHatUnitsTorsionQuotientEquiv :
    ZHatˣ ⧸ (CommGroup.torsion ZHatˣ).topologicalClosure ≃ₜ*
      Multiplicative ZHat :=
  torsionQuotientEquivOfZHatMulDecomposition
    ZHatˣ CyclotomicFinitePart
      zHatUnitsDecomposition
        dense_torsion_cyclotomicFinitePart

end KummerTheory
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.UniformizerGradedHom
section
noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

open ValuationTheory.DiscreteValuationField.ResidueField

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [FiniteDimensional K L] [base.valuation.HasExtension target.valuation]
variable [IsGalois K L]

def dvfHigherPrincipalUnitGroup
    (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L) (n : ℕ) :
    Subgroup target.valuationSubringˣ where
  carrier := {a | (a : target.valuationSubring) - 1 ∈ target.maximalIdeal ^ n}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have hre :
        ((a * b : target.valuationSubringˣ) : target.valuationSubring) - 1 =
          (a : target.valuationSubring) *
              ((b : target.valuationSubring) - 1) +
            ((a : target.valuationSubring) - 1) := by
      simp
      ring
    change
      ((a * b : target.valuationSubringˣ) : target.valuationSubring) - 1 ∈
        target.maximalIdeal ^ n
    rw [hre]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ hb) ha
  inv_mem' := by
    intro a ha
    have hre :
        ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) - 1 =
          -(((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) *
            ((a : target.valuationSubring) - 1)) := by
      calc
        ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) - 1 =
            ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) -
              ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) *
                (a : target.valuationSubring) := by simp
        _ = _ := by ring
    change
      ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) - 1 ∈
        target.maximalIdeal ^ n
    rw [hre]
    exact (target.maximalIdeal ^ n).neg_mem
      (Ideal.mul_mem_left _ _ ha)

@[simp] theorem mem_dvfHigherPrincipalUnitGroup_iff
    (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L)
    (n : ℕ) (a : target.valuationSubringˣ) :
    a ∈ dvfHigherPrincipalUnitGroup target n ↔
      (a : target.valuationSubring) - 1 ∈ target.maximalIdeal ^ n :=
  Iff.rfl

theorem dvfHigherPrincipalUnitGroup_antitone
    (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L) :
    Antitone (dvfHigherPrincipalUnitGroup target) := by
  intro m n hmn a ha
  exact Ideal.pow_le_pow_right hmn ha

abbrev dvfPrincipalUnitGradedPiece
    (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L) (n : ℕ) :=
  dvfHigherPrincipalUnitGroup target n ⧸
    (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
      (dvfHigherPrincipalUnitGroup target n)

abbrev lowerRamificationGradedPiece
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (n : ℕ) :=
  lowerRamificationGroup
      (base := base) (target := target) huniq (n : ℝ) ⧸
    (lowerRamificationGroup
      (base := base) (target := target) huniq ((n + 1 : ℕ) : ℝ)).subgroupOf
      (lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ))

abbrev dvfValuationSubringUnitAut
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) :
    target.valuationSubringˣ →* target.valuationSubringˣ :=
  Units.map
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma).toMonoidHom

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp] theorem dvfValuationSubringUnitAut_apply
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) (a : target.valuationSubringˣ) :
    ((dvfValuationSubringUnitAut
      (base := base) (target := target) huniq sigma a :
        target.valuationSubringˣ) : target.valuationSubring) =
      valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma
        (a : target.valuationSubring) :=
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in

theorem exists_dvfUniformizerQuotientUnit
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : Gal(L/K)) :
    ∃ a : target.valuationSubringˣ,
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma pi =
        (a : target.valuationSubring) * pi := by
  let sigmaPi :=
    valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma pi
  have hpiMem : pi ∈ target.maximalIdeal :=
    target.uniformizer_mem_maximalIdeal hpi
  have hpiDvd : pi ∣ sigmaPi := by
    have hsigmaMem : sigmaPi ∈ target.maximalIdeal ^ 1 := by
      exact
        (valuationSubringAutOfUniqueExtension_mem_maximalIdeal_pow_iff
          (base := base) (target := target) huniq sigma 1 pi).2
          (by simpa using hpiMem)
    rw [← Ideal.mem_span_singleton]
    have hsigmaMem' : sigmaPi ∈ target.maximalIdeal := by
      simpa using hsigmaMem
    rw [target.maximalIdeal_eq_span_uniformizer hpi] at hsigmaMem'
    exact hsigmaMem'
  have hsigmaDvd : sigmaPi ∣ pi := by
    have hinvMem :
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma⁻¹ pi ∈
          target.maximalIdeal ^ 1 :=
      (valuationSubringAutOfUniqueExtension_mem_maximalIdeal_pow_iff
        (base := base) (target := target) huniq sigma⁻¹ 1 pi).2
        (by simpa using hpiMem)
    have hdiv :
        pi ∣ valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma⁻¹ pi := by
      rw [← Ideal.mem_span_singleton]
      have hinvMem' :
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma⁻¹ pi ∈
            target.maximalIdeal := by
        simpa using hinvMem
      rw [target.maximalIdeal_eq_span_uniformizer hpi] at hinvMem'
      exact hinvMem'
    rcases hdiv with ⟨b, hb⟩
    refine
      ⟨valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma b, ?_⟩
    calc
      pi =
          valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma⁻¹ pi) := by
        rw [valuationSubringAutOfUniqueExtension_apply_inv_apply]
      _ = valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma (pi * b) := by
        rw [hb]
      _ = sigmaPi *
          valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma b := by
        simp [sigmaPi]
  rcases hpiDvd with ⟨a, ha⟩
  rcases hsigmaDvd with ⟨b, hb⟩
  have hpi0 : pi ≠ 0 := by
    intro hzero
    have hzeroL :=
      congrArg (fun z : target.valuationSubring => (z : L)) hzero
    exact hpi.ne_zero (by simpa using hzeroL)
  have hab : a * b = 1 := by
    apply mul_left_cancel₀ hpi0
    calc
      pi * (a * b) = (pi * a) * b := by rw [mul_assoc]
      _ = sigmaPi * b := by rw [← ha]
      _ = pi := hb.symm
      _ = pi * 1 := by rw [mul_one]
  refine ⟨⟨a, b, hab, ?_⟩, ?_⟩
  · simpa [mul_comm] using hab
  · change sigmaPi = a * pi
    simpa [mul_comm] using ha

noncomputable def dvfUniformizerQuotientUnit
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : Gal(L/K)) : target.valuationSubringˣ :=
  Classical.choose
    (exists_dvfUniformizerQuotientUnit
      (base := base) (target := target) huniq hpi sigma)

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp] theorem dvfUniformizerQuotientUnit_mul_uniformizer
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : Gal(L/K)) :
    valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma pi =
      (dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi sigma :
          target.valuationSubring) * pi :=
  Classical.choose_spec
    (exists_dvfUniformizerQuotientUnit
      (base := base) (target := target) huniq hpi sigma)

omit [FiniteDimensional K L] [IsGalois K L] in

theorem dvfUniformizerQuotientUnit_mul_eq
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma tau : Gal(L/K)) :
    dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi (sigma * tau) =
      dvfValuationSubringUnitAut
          (base := base) (target := target) huniq sigma
          (dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi tau) *
        dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi sigma := by
  apply Units.ext
  have hpi0 : pi ≠ 0 := by
    intro hzero
    have hzeroL :=
      congrArg (fun z : target.valuationSubring => (z : L)) hzero
    exact hpi.ne_zero (by simpa using hzeroL)
  apply mul_right_cancel₀ hpi0
  calc
    ((dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi (sigma * tau) :
          target.valuationSubringˣ) : target.valuationSubring) * pi =
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq (sigma * tau) pi := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi hpi (sigma * tau)]
    _ = valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau pi) := by
      rw [valuationSubringAutOfUniqueExtension_mul_apply]
    _ = valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          ((dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi tau :
                target.valuationSubringˣ) : target.valuationSubring) *
            valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma pi := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi hpi tau]
      simp
    _ =
        ((dvfValuationSubringUnitAut
              (base := base) (target := target) huniq sigma
              (dvfUniformizerQuotientUnit
                (base := base) (target := target) huniq pi hpi tau) *
            dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi sigma :
            target.valuationSubringˣ) : target.valuationSubring) * pi := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi hpi sigma]
      simp [mul_assoc]

omit [FiniteDimensional K L] [IsGalois K L] in

theorem dvfUniformizerQuotientUnit_mem_iff_uniformizer_sub_mem
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ) (sigma : Gal(L/K)) :
    dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi sigma ∈
      dvfHigherPrincipalUnitGroup target n ↔
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma pi - pi ∈
        target.maximalIdeal ^ (n + 1) := by
  let a : target.valuationSubring :=
    (dvfUniformizerQuotientUnit
      (base := base) (target := target) huniq pi hpi sigma :
        target.valuationSubring)
  change a - 1 ∈ target.maximalIdeal ^ n ↔ _
  have hmul :
      (a - 1) * pi =
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma pi - pi := by
    dsimp [a]
    rw [dvfUniformizerQuotientUnit_mul_uniformizer
      (base := base) (target := target) huniq pi hpi sigma]
    ring
  constructor
  · intro ha
    rw [← hmul]
    rw [target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      (pi := pi) (x := (a - 1) * pi) hpi (n + 1)]
    rw [target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      (pi := pi) (x := a - 1) hpi n] at ha
    rcases ha with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    calc
      (a - 1) * pi = (pi ^ n * b) * pi := by rw [hb]
      _ = pi ^ (n + 1) * b := by rw [pow_succ]; ring
  · intro hdiff
    rw [← hmul] at hdiff
    rw [target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      (pi := pi) (x := (a - 1) * pi) hpi (n + 1)] at hdiff
    rw [target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      (pi := pi) (x := a - 1) hpi n]
    rcases hdiff with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hpi0 : pi ≠ 0 := by
      intro hzero
      have hzeroL :=
        congrArg (fun z : target.valuationSubring => (z : L)) hzero
      exact hpi.ne_zero (by simpa using hzeroL)
    apply mul_right_cancel₀ hpi0
    calc
      (a - 1) * pi = pi ^ (n + 1) * b := hb
      _ = (pi ^ n * b) * pi := by rw [pow_succ]; ring

omit [FiniteDimensional K L] [IsGalois K L] in

theorem dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    {n : ℕ} {sigma : Gal(L/K)}
    (hsigma :
      sigma ∈ lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi sigma ∈
      dvfHigherPrincipalUnitGroup target n := by
  exact
    (dvfUniformizerQuotientUnit_mem_iff_uniformizer_sub_mem
      (base := base) (target := target) huniq hpi n sigma).2
      ((mem_lowerRamificationGroup_nat_iff
        (base := base) (target := target) huniq n sigma).1 hsigma pi)

omit [FiniteDimensional K L] [IsGalois K L] in

theorem dvfValuationSubringUnitAut_div_mem_succ
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {n : ℕ} {sigma : Gal(L/K)}
    (hsigma :
      sigma ∈ lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ))
    (a : target.valuationSubringˣ) :
    dvfValuationSubringUnitAut
        (base := base) (target := target) huniq sigma a / a ∈
      dvfHigherPrincipalUnitGroup target (n + 1) := by
  rw [mem_dvfHigherPrincipalUnitGroup_iff]
  have hdiff :
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          (a : target.valuationSubring) -
        (a : target.valuationSubring) ∈
      target.maximalIdeal ^ (n + 1) :=
    (mem_lowerRamificationGroup_nat_iff
      (base := base) (target := target) huniq n sigma).1 hsigma a
  have hre :
      ((dvfValuationSubringUnitAut
          (base := base) (target := target) huniq sigma a / a :
            target.valuationSubringˣ) : target.valuationSubring) - 1 =
        ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) *
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma
              (a : target.valuationSubring) -
            (a : target.valuationSubring)) := by
    simp [div_eq_mul_inv]
    have hinv :
        ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) *
          (a : target.valuationSubring) = 1 := by
      exact_mod_cast Units.inv_mul a
    rw [mul_sub, hinv]
    ring
  rw [hre]
  exact Ideal.mul_mem_left _ _ hdiff

theorem exists_dvf_unit_mul_uniformizer_eq_uniformizer
    {pi pi' : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hpi' : target.valuation.IsUniformizer (pi' : L)) :
    ∃ a : target.valuationSubringˣ,
      pi' = (a : target.valuationSubring) * pi := by
  rcases Valuation.associated_of_isUniformizer
      (v := target.valuation) hpi hpi' with
    ⟨a, ha⟩
  exact ⟨a, by rw [← ha, mul_comm]⟩

omit [FiniteDimensional K L] [IsGalois K L] in

theorem dvfUniformizerQuotientUnit_eq_of_uniformizer_eq_unit_mul
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi pi' : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hpi' : target.valuation.IsUniformizer (pi' : L))
    (a : target.valuationSubringˣ)
    (hpiA : pi' = (a : target.valuationSubring) * pi)
    (sigma : Gal(L/K)) :
    dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi' hpi' sigma =
      dvfValuationSubringUnitAut
          (base := base) (target := target) huniq sigma a *
        dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi sigma * a⁻¹ := by
  apply Units.ext
  have hpi'0 : pi' ≠ 0 := by
    intro hzero
    have hzeroL :=
      congrArg (fun z : target.valuationSubring => (z : L)) hzero
    exact hpi'.ne_zero (by simpa using hzeroL)
  apply mul_right_cancel₀ hpi'0
  calc
    ((dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi' hpi' sigma :
          target.valuationSubringˣ) : target.valuationSubring) * pi' =
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma pi' := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi' hpi' sigma]
    _ = valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          ((a : target.valuationSubring) * pi) := by
      rw [hpiA]
    _ =
        (dvfValuationSubringUnitAut
            (base := base) (target := target) huniq sigma a :
            target.valuationSubringˣ) *
          valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma pi := by
      simp
    _ =
        (dvfValuationSubringUnitAut
            (base := base) (target := target) huniq sigma a :
            target.valuationSubringˣ) *
          ((dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi sigma :
              target.valuationSubringˣ) : target.valuationSubring) * pi := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi hpi sigma]
      ring
    _ =
        ((dvfValuationSubringUnitAut
              (base := base) (target := target) huniq sigma a *
            dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi sigma * a⁻¹ :
            target.valuationSubringˣ) : target.valuationSubring) * pi' := by
      rw [hpiA]
      simp [mul_assoc, mul_comm]

noncomputable def dvfUniformizerRepresentativeHom
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ) :
    lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ) →*
      dvfPrincipalUnitGradedPiece target n where
  toFun sigma :=
    QuotientGroup.mk'
      ((dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
        (dvfHigherPrincipalUnitGroup target n))
      ⟨dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K)),
        dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
          (base := base) (target := target) huniq hpi sigma.property⟩
  map_one' := by
    let oneN :
        lowerRamificationGroup
          (base := base) (target := target) huniq (n : ℝ) := 1
    let u1 : dvfHigherPrincipalUnitGroup target n :=
      ⟨dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi 1,
        dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
          (base := base) (target := target) huniq hpi oneN.property⟩
    change
      QuotientGroup.mk'
          ((dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
            (dvfHigherPrincipalUnitGroup target n)) u1 = 1
    apply
      (QuotientGroup.eq_one_iff
        (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
          (dvfHigherPrincipalUnitGroup target n)) u1).2
    change
      dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi 1 ∈
        dvfHigherPrincipalUnitGroup target (n + 1)
    exact
      dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
        (base := base) (target := target) huniq hpi
        (lowerRamificationGroup
          (base := base) (target := target) huniq
          ((n + 1 : ℕ) : ℝ)).one_mem
  map_mul' := by
    intro sigma tau
    apply
      (QuotientGroup.eq_iff_div_mem
        (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
          (dvfHigherPrincipalUnitGroup target n))).2
    change
      dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi
            ((sigma : Gal(L/K)) * (tau : Gal(L/K))) /
          (dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi
              (sigma : Gal(L/K)) *
            dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi
              (tau : Gal(L/K))) ∈
        dvfHigherPrincipalUnitGroup target (n + 1)
    have hact :=
      dvfValuationSubringUnitAut_div_mem_succ
        (base := base) (target := target) huniq sigma.property
        (dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (tau : Gal(L/K)))
    rw [dvfUniformizerQuotientUnit_mul_eq
      (base := base) (target := target) huniq pi hpi
      (sigma : Gal(L/K)) (tau : Gal(L/K))]
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hact

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp] theorem dvfUniformizerRepresentativeHom_apply
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ)
    (sigma :
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    dvfUniformizerRepresentativeHom
        (base := base) (target := target) huniq pi hpi n sigma =
      QuotientGroup.mk'
        ((dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
          (dvfHigherPrincipalUnitGroup target n))
        ⟨dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi
            (sigma : Gal(L/K)),
          dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
            (base := base) (target := target) huniq hpi sigma.property⟩ :=
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in

theorem dvfUniformizerRepresentativeHom_apply_eq_of_uniformizers
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi pi' : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hpi' : target.valuation.IsUniformizer (pi' : L))
    (n : ℕ)
    (sigma :
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    dvfUniformizerRepresentativeHom
        (base := base) (target := target) huniq pi' hpi' n sigma =
      dvfUniformizerRepresentativeHom
        (base := base) (target := target) huniq pi hpi n sigma := by
  rcases exists_dvf_unit_mul_uniformizer_eq_uniformizer
      (target := target) hpi hpi' with
    ⟨a, hpiA⟩
  apply
    (QuotientGroup.eq_iff_div_mem
      (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
        (dvfHigherPrincipalUnitGroup target n))).2
  change
    dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi' hpi'
          (sigma : Gal(L/K)) /
        dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K)) ∈
      dvfHigherPrincipalUnitGroup target (n + 1)
  have hact :=
    dvfValuationSubringUnitAut_div_mem_succ
      (base := base) (target := target) huniq sigma.property a
  rw [dvfUniformizerQuotientUnit_eq_of_uniformizer_eq_unit_mul
    (base := base) (target := target) huniq hpi hpi' a hpiA
    (sigma : Gal(L/K))]
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hact

noncomputable def uniformizerGradedHom
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ) :
    lowerRamificationGradedPiece (base := base) (target := target) huniq n →*
      dvfPrincipalUnitGradedPiece target n :=
  QuotientGroup.lift
    ((lowerRamificationGroup
      (base := base) (target := target) huniq
      ((n + 1 : ℕ) : ℝ)).subgroupOf
      (lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)))
    (dvfUniformizerRepresentativeHom
      (base := base) (target := target) huniq pi hpi n)
    (by
      intro sigma hsigma
      rw [MonoidHom.mem_ker]
      change
        QuotientGroup.mk'
            ((dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
              (dvfHigherPrincipalUnitGroup target n))
            ⟨dvfUniformizerQuotientUnit
                (base := base) (target := target) huniq pi hpi
                (sigma : Gal(L/K)),
              dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
                (base := base) (target := target) huniq hpi sigma.property⟩ =
          1
      apply
        (QuotientGroup.eq_one_iff
          (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
            (dvfHigherPrincipalUnitGroup target n))
          ⟨dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi
              (sigma : Gal(L/K)),
            dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
              (base := base) (target := target) huniq hpi sigma.property⟩).2
      change
        dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi
            (sigma : Gal(L/K)) ∈
          dvfHigherPrincipalUnitGroup target (n + 1)
      exact
        dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
          (base := base) (target := target) huniq hpi
          (by simpa [Subgroup.mem_subgroupOf] using hsigma))

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp] theorem uniformizerGradedHom_mk
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ)
    (sigma :
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    uniformizerGradedHom
        (base := base) (target := target) huniq pi hpi n
        (QuotientGroup.mk'
          ((lowerRamificationGroup
            (base := base) (target := target) huniq
            ((n + 1 : ℕ) : ℝ)).subgroupOf
            (lowerRamificationGroup
              (base := base) (target := target) huniq (n : ℝ))) sigma) =
      dvfUniformizerRepresentativeHom
        (base := base) (target := target) huniq pi hpi n sigma :=
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in

theorem uniformizerGradedHom_eq_of_uniformizers
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi pi' : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hpi' : target.valuation.IsUniformizer (pi' : L))
    (n : ℕ) :
    uniformizerGradedHom
        (base := base) (target := target) huniq pi' hpi' n =
      uniformizerGradedHom
        (base := base) (target := target) huniq pi hpi n := by
  apply MonoidHom.ext
  intro q
  obtain ⟨sigma, rfl⟩ :=
    QuotientGroup.mk'_surjective
      ((lowerRamificationGroup
        (base := base) (target := target) huniq
        ((n + 1 : ℕ) : ℝ)).subgroupOf
        (lowerRamificationGroup
          (base := base) (target := target) huniq (n : ℝ))) q
  exact
    dvfUniformizerRepresentativeHom_apply_eq_of_uniformizers
      (base := base) (target := target) huniq hpi hpi' n sigma

omit [FiniteDimensional K L] [IsGalois K L] in

theorem uniformizerGradedHom_mk_eq_one_iff
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ)
    (sigma :
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    uniformizerGradedHom
        (base := base) (target := target) huniq pi hpi n
        (QuotientGroup.mk'
          ((lowerRamificationGroup
            (base := base) (target := target) huniq
            ((n + 1 : ℕ) : ℝ)).subgroupOf
            (lowerRamificationGroup
              (base := base) (target := target) huniq (n : ℝ))) sigma) = 1 ↔
      dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K)) ∈
        dvfHigherPrincipalUnitGroup target (n + 1) := by
  rw [uniformizerGradedHom_mk]
  exact
    QuotientGroup.eq_one_iff
      (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
        (dvfHigherPrincipalUnitGroup target n))
      ⟨dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K)),
        dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
          (base := base) (target := target) huniq hpi sigma.property⟩

def valuationSubringAlgEquivOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) :
    target.valuationSubring ≃ₐ[base.valuationSubring]
      target.valuationSubring :=
  { valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma with
    commutes' := by
      intro a
      apply Subtype.ext
      simp [valuationSubringAutOfUniqueExtension] }

theorem polynomial_argument_sub_mem_succ_dvf
    {P : Polynomial target.valuationSubring}
    {a b : target.valuationSubring} {n : ℕ}
    (hderiv : IsUnit (P.derivative.eval a))
    (hab : b - a ∈ target.maximalIdeal ^ (n + 1))
    (hP : P.eval b - P.eval a ∈ target.maximalIdeal ^ (n + 2)) :
    b - a ∈ target.maximalIdeal ^ (n + 2) := by
  let q : Polynomial target.valuationSubring :=
    P /ₘ (Polynomial.X - Polynomial.C a)
  have hdecomp :
      P = Polynomial.C (P.eval a) +
        (Polynomial.X - Polynomial.C a) * q := by
    dsimp [q]
    calc
      P = P %ₘ (Polynomial.X - Polynomial.C a) +
          (Polynomial.X - Polynomial.C a) *
            (P /ₘ (Polynomial.X - Polynomial.C a)) :=
        (Polynomial.modByMonic_add_div P
          (Polynomial.X - Polynomial.C a)).symm
      _ = Polynomial.C (P.eval a) +
          (Polynomial.X - Polynomial.C a) *
            (P /ₘ (Polynomial.X - Polynomial.C a)) := by
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval]
  have hEval :
      P.eval b - P.eval a = (b - a) * q.eval b := by
    rw [hdecomp]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub]
  have hqEval : q.eval a = P.derivative.eval a := by
    simpa [q] using
      ValuationTheory.DiscreteValuationField.divByMonic_X_sub_C_eval_eq_derivative_eval
        (p := P) a
  have hqUnitA : IsUnit (q.eval a) := by
    simpa [hqEval] using hderiv
  have hqdiff :
      q.eval b - q.eval a ∈ target.maximalIdeal ^ (n + 1) := by
    simpa using
      polynomial_eval₂_sub_mem_of_sub_mem
        (f := RingHom.id target.valuationSubring)
        (I := target.maximalIdeal ^ (n + 1))
        (x := b) (y := a) hab q
  have hqdiffM : q.eval b - q.eval a ∈ target.maximalIdeal := by
    simpa using
      Ideal.pow_le_pow_right (Nat.succ_pos n) hqdiff
  have hres :
      target.residueMap (q.eval b) =
        target.residueMap (q.eval a) := by
    rw [residue_eq_residue_iff_sub_mem_maximalIdeal
      (R := target.valuationSubring)]
    exact hqdiffM
  have hresA : target.residueMap (q.eval a) ≠ 0 :=
    (target.residue_ne_zero_iff_isUnit (q.eval a)).2 hqUnitA
  have hresB : target.residueMap (q.eval b) ≠ 0 := by
    rw [hres]
    exact hresA
  have hqUnitB : IsUnit (q.eval b) :=
    (target.residue_ne_zero_iff_isUnit (q.eval b)).1 hresB
  have hmul :
      q.eval b * (b - a) ∈ target.maximalIdeal ^ (n + 2) := by
    simpa [hEval, mul_comm] using hP
  exact
    ((target.maximalIdeal ^ (n + 2)).unit_mul_mem_iff_mem hqUnitB).1
      hmul

omit [FiniteDimensional K L] [IsGalois K L] in

theorem valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin_graded
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {generator : target.valuationSubring} {r : ℕ} {sigma : Gal(L/K)}
    (hgenerator :
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma generator -
        generator ∈ target.maximalIdeal ^ r)
    {a : target.valuationSubring}
    (ha :
      a ∈ Algebra.adjoin base.valuationSubring
        ({generator} : Set target.valuationSubring)) :
    valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a -
        a ∈ target.maximalIdeal ^ r := by
  let e :=
    valuationSubringAlgEquivOfUniqueExtension
      (base := base) (target := target) huniq sigma
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
      rw [Set.mem_singleton_iff] at ha
      subst a
      exact hgenerator
  | algebraMap a =>
      rw [show
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma
            (algebraMap base.valuationSubring target.valuationSubring a) =
          algebraMap base.valuationSubring target.valuationSubring a from
        e.commutes a, sub_self]
      exact Ideal.zero_mem _
  | add a b _ha _hb ha hb =>
      have hre :
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma (a + b) -
            (a + b) =
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a - a) +
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma b - b) := by
        simp
        ring
      rw [hre]
      exact Ideal.add_mem _ ha hb
  | mul a b _ha _hb ha hb =>
      have hre :
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma (a * b) -
            a * b =
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a *
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq sigma b - b) +
            (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq sigma a - a) * b := by
        simp
        ring
      rw [hre]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ hb)
        (Ideal.mul_mem_right _ _ ha)

theorem uniformizerGradedHom_injective_of_residue_isSeparable
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    [Algebra.IsSeparable base.residueField target.residueField]
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ) :
    Function.Injective
      (uniformizerGradedHom
        (base := base) (target := target) huniq pi hpi n) := by
  rcases exists_valuationSubring_generator_data_of_uniqueExtension
      (base := base) (target := target) huniq with
    ⟨P, generator, _hprim, hpiGenerator, hderiv, hgenerator⟩
  let piGenerator : target.valuationSubring :=
    Polynomial.aeval generator P
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm
  · intro q hq
    obtain ⟨sigma, rfl⟩ :=
      QuotientGroup.mk'_surjective
        ((lowerRamificationGroup
          (base := base) (target := target) huniq
          ((n + 1 : ℕ) : ℝ)).subgroupOf
          (lowerRamificationGroup
            (base := base) (target := target) huniq (n : ℝ))) q
    have hmapPi :
        uniformizerGradedHom
            (base := base) (target := target) huniq pi hpi n
            (QuotientGroup.mk'
              ((lowerRamificationGroup
                (base := base) (target := target) huniq
                ((n + 1 : ℕ) : ℝ)).subgroupOf
                (lowerRamificationGroup
                  (base := base) (target := target) huniq (n : ℝ))) sigma) =
          1 :=
      MonoidHom.mem_ker.mp hq
    have hmapGenerator :
        uniformizerGradedHom
            (base := base) (target := target) huniq
            piGenerator hpiGenerator n
            (QuotientGroup.mk'
              ((lowerRamificationGroup
                (base := base) (target := target) huniq
                ((n + 1 : ℕ) : ℝ)).subgroupOf
                (lowerRamificationGroup
                  (base := base) (target := target) huniq (n : ℝ))) sigma) =
          1 := by
      rw [uniformizerGradedHom_eq_of_uniformizers
        (base := base) (target := target) huniq hpi hpiGenerator n]
      exact hmapPi
    have hu :
        dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq
            piGenerator hpiGenerator (sigma : Gal(L/K)) ∈
          dvfHigherPrincipalUnitGroup target (n + 1) :=
      (uniformizerGradedHom_mk_eq_one_iff
        (base := base) (target := target) huniq
        piGenerator hpiGenerator n sigma).1 hmapGenerator
    let e :=
      valuationSubringAlgEquivOfUniqueExtension
        (base := base) (target := target) huniq (sigma : Gal(L/K))
    let Q : Polynomial target.valuationSubring :=
      P.map (algebraMap base.valuationSubring target.valuationSubring)
    have hx :
        e generator - generator ∈ target.maximalIdeal ^ (n + 1) :=
      (mem_lowerRamificationGroup_nat_iff
        (base := base) (target := target) huniq n (sigma : Gal(L/K))).1
        sigma.property generator
    have hpiDeep :
        e piGenerator - piGenerator ∈ target.maximalIdeal ^ (n + 2) := by
      exact
        (dvfUniformizerQuotientUnit_mem_iff_uniformizer_sub_mem
          (base := base) (target := target) huniq
          hpiGenerator (n + 1) (sigma : Gal(L/K))).1 hu
    have hmap :
        e (Polynomial.aeval generator P) =
          Polynomial.aeval (e generator) P := by
      simpa [e] using
        (Polynomial.aeval_algHom_apply e.toAlgHom generator P).symm
    have hQeval :
        Q.eval (e generator) - Q.eval generator =
          e piGenerator - piGenerator := by
      calc
        Q.eval (e generator) - Q.eval generator =
            Polynomial.aeval (e generator) P -
              Polynomial.aeval generator P := by
          simp [Q, Polynomial.aeval_def]
        _ = e (Polynomial.aeval generator P) -
              Polynomial.aeval generator P := by
          rw [← hmap]
        _ = e piGenerator - piGenerator := rfl
    have hQdeep :
        Q.eval (e generator) - Q.eval generator ∈
          target.maximalIdeal ^ (n + 2) := by
      rw [hQeval]
      exact hpiDeep
    have hxDeep :
        e generator - generator ∈ target.maximalIdeal ^ (n + 2) :=
      polynomial_argument_sub_mem_succ_dvf
        (target := target) (P := Q)
        (a := generator) (b := e generator) (n := n)
        (by simpa [Q] using hderiv) hx hQdeep
    have hnext :
        (sigma : Gal(L/K)) ∈
          lowerRamificationGroup
            (base := base) (target := target) huniq ((n + 1 : ℕ) : ℝ) := by
      rw [mem_lowerRamificationGroup_nat_iff]
      intro a
      apply
        valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin_graded
          (base := base) (target := target) huniq
          (generator := generator) (r := n + 2)
          (sigma := (sigma : Gal(L/K)))
      · exact hxDeep
      · rw [hgenerator]
        simp
    exact
      (QuotientGroup.eq_one_iff
        (N := (lowerRamificationGroup
          (base := base) (target := target) huniq
          ((n + 1 : ℕ) : ℝ)).subgroupOf
          (lowerRamificationGroup
            (base := base) (target := target) huniq (n : ℝ)))
        sigma).2 (by
          simpa [Subgroup.mem_subgroupOf] using hnext)
  · exact bot_le

end Higher
end RamificationTheory.HilbertRamification
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.FreeCoordinate
section
open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.Padic

@[simp]
theorem zHatUnitsDecomposition_freeCoordinate
    (u : ZHatˣ) (p : Nat.Primes) :
    zHatToPadicInt p
        (Multiplicative.toAdd
          (zHatUnitsDecomposition u).1) =
      Multiplicative.toAdd
        (((padicUnitDecomposition p.1).symm
          (zHatUnitsContinuousMulEquivPrimeProduct u p)).2) := by
  let y : ProfiniteIntegerPrimeProduct :=
    fun q =>
      Multiplicative.toAdd
        (((padicUnitDecomposition q.1).symm
          (zHatUnitsContinuousMulEquivPrimeProduct u q)).2)
  change
    zHatToPadicInt p
        (zHatContinuousAddEquivPrimeProduct.symm y) =
      y p
  exact
    congrFun
      (zHatContinuousAddEquivPrimeProduct.apply_symm_apply y) p

end KummerTheory
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.FiniteOrder
section
open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.Padic

theorem zHatUnit_padicCoordinate_isOfFinOrder_of_freeCoordinate_eq_zero
    (u : ZHatˣ) (p : Nat.Primes)
    (hfree :
      zHatToPadicInt p
          (Multiplicative.toAdd
            (zHatUnitsDecomposition u).1) = 0) :
    IsOfFinOrder
      (zHatUnitsContinuousMulEquivPrimeProduct u p) := by
  let a :=
    ((padicUnitDecomposition p.1).symm
      (zHatUnitsContinuousMulEquivPrimeProduct u p)).1
  have hsecond :
      ((padicUnitDecomposition p.1).symm
        (zHatUnitsContinuousMulEquivPrimeProduct u p)).2 = 1 := by
    apply Multiplicative.ext
    simpa using
      (zHatUnitsDecomposition_freeCoordinate u p).symm.trans hfree
  have hpair :
      IsOfFinOrder
        (a, (1 : Multiplicative ℤ_[p.1])) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨orderOf a, orderOf_pos a, ?_⟩
    ext
    · exact pow_orderOf_eq_one a
    · simp
  have hsource :
      (a, (1 : Multiplicative ℤ_[p.1])) =
        (padicUnitDecomposition p.1).symm
          (zHatUnitsContinuousMulEquivPrimeProduct u p) := by
    apply Prod.ext
    · rfl
    · exact hsecond.symm
  have himage :
      IsOfFinOrder
        (padicUnitDecomposition p.1
          (a, (1 : Multiplicative ℤ_[p.1]))) :=
    (Function.Injective.isOfFinOrder_iff
      (f := (padicUnitDecomposition p.1).toMonoidHom)
      (padicUnitDecomposition p.1).injective).2 hpair
  rw [hsource,
    (padicUnitDecomposition p.1).apply_symm_apply] at himage
  exact himage

end KummerTheory
end
end

