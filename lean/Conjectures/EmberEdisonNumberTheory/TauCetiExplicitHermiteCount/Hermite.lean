import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitHermiteCount.SimpleGenerators

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adapted module headers for Goldbach.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/HermiteCount/Basic.lean
-/

open Module Polynomial NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.hermiteTheorem TauCeti.IntermediateField
open scoped IntermediateField

namespace NumberField




 
noncomputable def coeffBoundOfDiscrBdd (N : ℕ) : ℕ :=
  ⌈(max (Real.sqrt (1 + (boundOfDiscBdd N : ℝ) ^ 2)) 1) ^ rankOfDiscrBdd N
      * ((rankOfDiscrBdd N).choose (rankOfDiscrBdd N / 2) : ℝ)⌉₊



 
private theorem exists_primitive_element_infinitePlace_le {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hK : |discr K| ≤ (N : ℤ)) :
    ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧
      ∀ w : InfinitePlace K, w (a : K) ≤ max (Real.sqrt (1 + (boundOfDiscBdd N : ℝ) ^ 2)) 1 := by
  classical
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hBM : (boundOfDiscBdd N : ℝ) ≤ Real.sqrt (1 + (boundOfDiscBdd N : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  
  
  by_cases hw₀ : IsReal w₀
  · have hlt : minkowskiBound K 1 < convexBodyLTFactor K * boundOfDiscBdd N := by
      calc minkowskiBound K 1 < boundOfDiscBdd N := minkowskiBound_lt_boundOfDiscBdd hK
        _ = 1 * boundOfDiscBdd N := (one_mul _).symm
        _ ≤ convexBodyLTFactor K * boundOfDiscBdd N := by
            gcongr; exact mod_cast one_le_convexBodyLTFactor K
    obtain ⟨a, ha₁, ha₂⟩ := exists_primitive_element_lt_of_isReal K hw₀ hlt
    refine ⟨a, ha₁, fun w => ?_⟩
    have hw : w (a : K) < max (boundOfDiscBdd N : ℝ) 1 := by
      have := ha₂ w; rwa [NNReal.coe_max, NNReal.coe_one] at this
    exact hw.le.trans (max_le_max hBM le_rfl)
  · rw [not_isReal_iff_isComplex] at hw₀
    have hlt : minkowskiBound K 1 < convexBodyLT'Factor K * boundOfDiscBdd N := by
      calc minkowskiBound K 1 < boundOfDiscBdd N := minkowskiBound_lt_boundOfDiscBdd hK
        _ = 1 * boundOfDiscBdd N := (one_mul _).symm
        _ ≤ convexBodyLT'Factor K * boundOfDiscBdd N := by
            gcongr; exact mod_cast one_le_convexBodyLT'Factor K
    obtain ⟨a, ha₁, ha₂⟩ := exists_primitive_element_lt_of_isComplex K hw₀ hlt
    exact ⟨a, ha₁, fun w => (ha₂ w).le.trans (le_max_left _ _)⟩




 
private theorem abs_coeff_minpoly_le_coeffBoundOfDiscrBdd {K : Type*} [Field K] [NumberField K]
    {N : ℕ} {a : 𝓞 K} (hrank : finrank ℚ K ≤ rankOfDiscrBdd N)
    (hnorm : ∀ φ : K →+* ℂ, ‖φ (a : K)‖ ≤ max (Real.sqrt (1 + (boundOfDiscBdd N : ℝ) ^ 2)) 1)
    (i : ℕ) : |(minpoly ℤ (a : K)).coeff i| ≤ (coeffBoundOfDiscrBdd N : ℤ) := by
  rw [← @Int.cast_le ℝ]
  refine (Eq.trans_le ?_ (Embeddings.coeff_bdd_of_norm_le hnorm i)).trans ?_
  · simp only [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ a.isIntegral_coe, coeff_map,
      eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
  · rw [max_eq_left (le_max_right _ _)]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ (le_max_right _ _) hrank) ?_
      (by positivity) (by positivity)) (Nat.le_ceil _)
    exact_mod_cast (Nat.choose_le_choose _ hrank).trans (Nat.choose_le_middle _ _)

variable (A : Type*) [Field A] [CharZero A]





 
theorem exists_mem_rootSet_eq_adjoin_of_abs_discr_le [DecidableEq A] {N : ℕ}
    (K : IntermediateField ℚ A) (hK₀ : FiniteDimensional ℚ K)
    (hK : haveI : NumberField K := @NumberField.mk _ _ inferInstance hK₀
      |discr K| ≤ (N : ℤ)) :
    ∃ x ∈ (⋃ (f : ℤ[X]) (_ : f.natDegree ≤ rankOfDiscrBdd N ∧
        ∀ i, |f.coeff i| ≤ (coeffBoundOfDiscrBdd N : ℤ)),
        ((f.map (algebraMap ℤ A)).roots.toFinset : Set A)),
      (K : IntermediateField ℚ A) = ℚ⟮x⟯ := by
  classical
  have : CharZero K := SubsemiringClass.instCharZero K
  have : NumberField K := @NumberField.mk _ _ inferInstance hK₀
  obtain ⟨a, ha₁, haM⟩ := exists_primitive_element_infinitePlace_le hK
  refine ⟨a, ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨minpoly ℤ (a : K), Set.mem_iUnion.mpr
      ⟨⟨natDegree_le_rankOfDiscrBdd hK a ha₁, abs_coeff_minpoly_le_coeffBoundOfDiscrBdd
        (rank_le_rankOfDiscrBdd hK) ((le_iff_le (a : K) _).mp haM)⟩, ?_⟩⟩
    
    have hroot : ((minpoly ℤ (a : K)).map (algebraMap ℤ A)).IsRoot (a : A) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      let inclusion : K →ₐ[ℤ] A := IsScalarTower.toAlgHom ℤ K A
      change aeval (inclusion (a : K)) (minpoly ℤ (a : K)) = 0
      rw [Polynomial.aeval_algHom_apply inclusion, minpoly.aeval, map_zero]
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr
      ⟨((minpoly.monic a.isIntegral_coe).map (algebraMap ℤ A)).ne_zero, hroot⟩))
  · exact ((IntermediateField.lift_adjoin_simple ℚ K (a : K)).symm.trans
      ((congr_arg (IntermediateField.lift (F := K)) ha₁).trans
        (IntermediateField.lift_top ℚ K))).symm

variable (N : ℕ)





 
theorem ncard_setOf_finiteDimensional_abs_discr_le_le :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |discr K| ≤ (N : ℤ)}.ncard ≤
      (2 * coeffBoundOfDiscrBdd N + 1) ^ (rankOfDiscrBdd N + 1) * rankOfDiscrBdd N := by
  classical
  set D := rankOfDiscrBdd N
  set C := coeffBoundOfDiscrBdd N
  set S := {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
      haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
      |discr K| ≤ (N : ℤ)}
  have hsub : Subtype.val '' S ⊆ (fun x : A ↦ (ℚ⟮x⟯ : IntermediateField ℚ A)) '' ⋃ (f : ℤ[X])
      (_ : f.natDegree ≤ D ∧ ∀ i, |f.coeff i| ≤ (C : ℤ)),
      ((f.map (algebraMap ℤ A)).roots.toFinset : Set A) := by
    rintro E ⟨⟨K, hK₀⟩, hKmem, rfl⟩
    obtain ⟨x, hx, hKx⟩ := exists_mem_rootSet_eq_adjoin_of_abs_discr_le A K hK₀ hKmem
    exact ⟨x, hx, hKx.symm⟩
  calc S.ncard = (Subtype.val '' S).ncard :=
        (Set.ncard_image_of_injective S Subtype.val_injective).symm
    _ ≤ _ := Set.ncard_le_ncard hsub
        (finite_image_adjoin_simple_biUnion_roots_natDegree_le_abs_intCoeff_le A D C)
    _ ≤ (2 * C + 1) ^ (D + 1) * D :=
        ncard_image_adjoin_simple_biUnion_roots_natDegree_le_abs_intCoeff_le A D C




 
def hermiteCountBound (D C : ℕ) : ℕ :=
  (2 * C + 1) ^ (D + 1) * D

@[simp]
theorem hermiteCountBound_def (D C : ℕ) :
    hermiteCountBound D C = (2 * C + 1) ^ (D + 1) * D :=
  by simp [hermiteCountBound]

theorem hermiteCountBound_zero_left (C : ℕ) : hermiteCountBound 0 C = 0 := by
  simp [hermiteCountBound]

theorem hermiteCountBound_zero_right (D : ℕ) : hermiteCountBound D 0 = D := by
  simp [hermiteCountBound]


 
theorem hermiteCountBound_mono {D₁ D₂ C₁ C₂ : ℕ} (hD : D₁ ≤ D₂) (hC : C₁ ≤ C₂) :
    hermiteCountBound D₁ C₁ ≤ hermiteCountBound D₂ C₂ := by
  unfold hermiteCountBound
  gcongr
  omega




 
theorem ncard_setOf_finiteDimensional_abs_discr_le_le_hermiteCountBound (N : ℕ) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |discr K| ≤ (N : ℤ)}.ncard ≤
      hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N) := by
  simpa [hermiteCountBound] using
    ncard_setOf_finiteDimensional_abs_discr_le_le (A := A) N







 
theorem ncard_setOf_finiteDimensional_abs_discr_le_le_of_bounds (N D C : ℕ)
    (hD : rankOfDiscrBdd N ≤ D) (hC : coeffBoundOfDiscrBdd N ≤ C) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |discr K| ≤ (N : ℤ)}.ncard ≤
      hermiteCountBound D C :=
  (ncard_setOf_finiteDimensional_abs_discr_le_le_hermiteCountBound (A := A) N).trans
    (hermiteCountBound_mono hD hC)


 
private theorem setOf_finiteDimensional_abs_discr_le_subset_of_le {N M : ℕ} (hNM : N ≤ M) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |discr K| ≤ (N : ℤ)} ⊆
      {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |discr K| ≤ (M : ℤ)} := by
  intro K hK
  have : NumberField K := @NumberField.mk _ _ inferInstance K.prop
  exact @le_trans ℤ _ |discr K| (N : ℤ) (M : ℤ) hK (by exact_mod_cast hNM)



 
theorem ncard_setOf_finiteDimensional_abs_discr_le_le_of_threshold_le {N M : ℕ} (hNM : N ≤ M) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |discr K| ≤ (N : ℤ)}.ncard ≤
      hermiteCountBound (rankOfDiscrBdd M) (coeffBoundOfDiscrBdd M) :=
  (Set.ncard_le_ncard (setOf_finiteDimensional_abs_discr_le_subset_of_le (A := A) hNM)
      (NumberField.finite_of_discr_bdd A M)).trans
    (ncard_setOf_finiteDimensional_abs_discr_le_le_hermiteCountBound (A := A) M)




 
theorem ncard_setOf_finiteDimensional_abs_discr_le_le_of_threshold_bounds {N M D C : ℕ}
    (hNM : N ≤ M) (hD : rankOfDiscrBdd M ≤ D) (hC : coeffBoundOfDiscrBdd M ≤ C) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |discr K| ≤ (N : ℤ)}.ncard ≤ hermiteCountBound D C :=
  (ncard_setOf_finiteDimensional_abs_discr_le_le_of_threshold_le (A := A) hNM).trans
    (hermiteCountBound_mono hD hC)


 
private theorem setOf_finiteDimensional_natAbs_discr_le_subset_abs_discr_le (N : ℕ) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        (discr K).natAbs ≤ N} ⊆
      {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |discr K| ≤ (N : ℤ)} := by
  intro K hK
  have : NumberField K := @NumberField.mk _ _ inferInstance K.prop
  
  
  change |discr K| ≤ (N : ℤ)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hK




 
theorem ncard_setOf_finiteDimensional_natAbs_discr_le_le_of_threshold_le {N M : ℕ} (hNM : N ≤ M) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        (discr K).natAbs ≤ N}.ncard ≤
      hermiteCountBound (rankOfDiscrBdd M) (coeffBoundOfDiscrBdd M) :=
  (Set.ncard_le_ncard
      (setOf_finiteDimensional_natAbs_discr_le_subset_abs_discr_le (A := A) N)
      (NumberField.finite_of_discr_bdd A N)).trans
    (ncard_setOf_finiteDimensional_abs_discr_le_le_of_threshold_le (A := A) hNM)



 
theorem ncard_setOf_finiteDimensional_natAbs_discr_le_le_hermiteCountBound (N : ℕ) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        (discr K).natAbs ≤ N}.ncard ≤
      hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N) :=
  ncard_setOf_finiteDimensional_natAbs_discr_le_le_of_threshold_le (A := A) le_rfl





 
theorem ncard_setOf_finiteDimensional_natAbs_discr_le_le_of_threshold_bounds {N M D C : ℕ}
    (hNM : N ≤ M) (hD : rankOfDiscrBdd M ≤ D) (hC : coeffBoundOfDiscrBdd M ≤ C) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        (discr K).natAbs ≤ N}.ncard ≤ hermiteCountBound D C :=
  (ncard_setOf_finiteDimensional_natAbs_discr_le_le_of_threshold_le (A := A) hNM).trans
    (hermiteCountBound_mono hD hC)




 
theorem ncard_setOf_finiteDimensional_natAbs_discr_le_le_of_bounds (N D C : ℕ)
    (hD : rankOfDiscrBdd N ≤ D) (hC : coeffBoundOfDiscrBdd N ≤ C) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        (discr K).natAbs ≤ N}.ncard ≤ hermiteCountBound D C :=
  ncard_setOf_finiteDimensional_natAbs_discr_le_le_of_threshold_bounds
    (A := A) le_rfl hD hC

end NumberField
