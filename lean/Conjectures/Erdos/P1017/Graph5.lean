import Conjectures.Erdos.P1017.Graph4
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.
-- Graphon portions copyright (c) 2026 Cameron Freer. Apache-2.0. Adapted.

-- Compactness
section
open MeasureTheory Set Filter Finset
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
namespace Graphon
section Quotient
variable [IsProbabilityMeasure μ]
def WeaklyIsomorphic (U W : Graphon α μ) : Prop :=
  cutDistance U W = 0
theorem WeaklyIsomorphic.refl (W : Graphon α μ) : WeaklyIsomorphic W W :=
  cutDistance_self W
theorem WeaklyIsomorphic.symm {U W : Graphon α μ}
    (h : WeaklyIsomorphic U W) : WeaklyIsomorphic W U := by
  unfold WeaklyIsomorphic at *
  rw [cutDistance_symm]
  exact h
theorem WeaklyIsomorphic.trans [StandardBorelSpace α] [NullSingletonClass μ] {U V W : Graphon α μ}
    (hUV : WeaklyIsomorphic U V) (hVW : WeaklyIsomorphic V W) :
    WeaklyIsomorphic U W := by
  unfold WeaklyIsomorphic at *
  have h_tri := cutDistance_triangle U V W
  have h_nonneg := cutDistance_nonneg U W
  linarith
theorem weaklyIsomorphic_equivalence [StandardBorelSpace α] [NullSingletonClass μ] :
    Equivalence (WeaklyIsomorphic (α := α) (μ := μ)) :=
  ⟨WeaklyIsomorphic.refl, WeaklyIsomorphic.symm, @WeaklyIsomorphic.trans _ _ _ _ _ _⟩
theorem WeakIso.weaklyIsomorphic {U W : Graphon α μ} (h : WeakIso U W) :
    WeaklyIsomorphic U W := by
  unfold WeaklyIsomorphic cutDistance
  obtain ⟨φ, hφ, hU⟩ := h
  apply le_antisymm
  · apply csInf_le
    · use 0
      intro d ⟨ψ₁, ψ₂, hψ₁, hψ₂, hd⟩
      rw [hd]
      exact cutNormDiff_nonneg (Graphon.pullback U ψ₁ hψ₁) (Graphon.pullback W ψ₂ hψ₂)
    · refine ⟨id, φ, MeasurePreserving.id μ, hφ, ?_⟩
      simp only [pullback_id]
      rw [hU]
      exact (cutNormDiff_self (Graphon.pullback W φ hφ)).symm
  · exact cutDistance_nonneg U W
end Quotient
section TotalBoundedness
variable [IsProbabilityMeasure μ] [StandardBorelSpace α]
noncomputable def mkStepFun (P : MeasurablePartition α μ) (c : Set α → Set α → ℝ) :
    α × α → ℝ :=
  fun p => ∑ S ∈ P.parts, ∑ T ∈ P.parts,
    (S ×ˢ T).indicator (fun _ => c S T) p
omit [StandardBorelSpace α] in
theorem mkStepFun_measurable (P : MeasurablePartition α μ) (c : Set α → Set α → ℝ) :
    Measurable (mkStepFun P c) := by
  unfold mkStepFun
  apply Finset.measurable_sum; intro S hS
  apply Finset.measurable_sum; intro T hT
  exact measurable_const.indicator ((P.measurableSet_part hS).prod (P.measurableSet_part hT))
omit [StandardBorelSpace α] in
theorem mkStepFun_eq_at (P : MeasurablePartition α μ) (c : Set α → Set α → ℝ)
    {p : α × α} {S : Set α} (hS : S ∈ P.parts) {T : Set α} (hT : T ∈ P.parts)
    (hp : p ∈ S ×ˢ T) : mkStepFun P c p = c S T := by
  unfold mkStepFun
  rw [Finset.sum_eq_single_of_mem S hS, Finset.sum_eq_single_of_mem T hT]
  · exact Set.indicator_of_mem hp _
  · intro T' hT'_mem hT'_ne; apply Set.indicator_of_notMem; intro hp'
    exact Set.disjoint_left.mp (P.pairwiseDisjoint (Finset.mem_coe.mpr hT)
      (Finset.mem_coe.mpr hT'_mem) hT'_ne.symm) (Set.mem_prod.mp hp).2 (Set.mem_prod.mp hp').2
  · intro S' hS'_mem hS'_ne; apply Finset.sum_eq_zero; intro T' _
    apply Set.indicator_of_notMem; intro hp'
    exact Set.disjoint_left.mp (P.pairwiseDisjoint (Finset.mem_coe.mpr hS)
      (Finset.mem_coe.mpr hS'_mem) hS'_ne.symm) (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp').1
omit [StandardBorelSpace α] in
private theorem mkStepFun_symm (P : MeasurablePartition α μ) (c : Set α → Set α → ℝ)
    (hc : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T = c T S) (p : α × α) :
    mkStepFun P c p.swap = mkStepFun P c p := by
  simp only [mkStepFun]
  have h_swap : ∀ (S T : Set α) (v : ℝ),
      (S ×ˢ T).indicator (fun _ => v) p.swap = (T ×ˢ S).indicator (fun _ => v) p := by
    intro S T v
    by_cases hp : p.swap ∈ S ×ˢ T
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem]
      exact Set.mem_prod.mpr ⟨(Set.mem_prod.mp hp).2, (Set.mem_prod.mp hp).1⟩
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem]; intro h
      exact hp (Set.mem_prod.mpr ⟨(Set.mem_prod.mp h).2, (Set.mem_prod.mp h).1⟩)
  simp_rw [h_swap]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro A hA
  apply Finset.sum_congr rfl; intro B hB
  congr 1; ext _; exact hc B hB A hA
omit [StandardBorelSpace α] in
private theorem mkStepFun_mem_Icc_ae (P : MeasurablePartition α μ) (c : Set α → Set α → ℝ)
    (hc : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T ∈ Set.Icc 0 1) :
    ∀ᵐ p ∂(μ.prod μ), mkStepFun P c p ∈ Set.Icc 0 1 := by
  have h_fst : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ P.parts, p.1 ∈ S :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst P.ae_covers
  have h_snd : ∀ᵐ p ∂(μ.prod μ), ∃ T ∈ P.parts, p.2 ∈ T :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd P.ae_covers
  filter_upwards [h_fst, h_snd] with p ⟨S, hS, hpS⟩ ⟨T, hT, hpT⟩
  rw [mkStepFun_eq_at P c hS hT (Set.mem_prod.mpr ⟨hpS, hpT⟩)]
  exact hc S hS T hT
omit [StandardBorelSpace α] in
noncomputable def mkStepGraphon (P : MeasurablePartition α μ) (c : Set α → Set α → ℝ)
    (hc_symm : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T = c T S)
    (hc_mem : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T ∈ Set.Icc 0 1) :
    Graphon α μ where
  toSymmKernel := {
    toAEEqFun := AEEqFun.mk (mkStepFun P c) (mkStepFun_measurable P c).aestronglyMeasurable
    symm' := by
      filter_upwards [AEEqFun.coeFn_mk (mkStepFun P c)
        (mkStepFun_measurable P c).aestronglyMeasurable,
        ae_prod_swap (AEEqFun.coeFn_mk (mkStepFun P c)
          (mkStepFun_measurable P c).aestronglyMeasurable)] with p hp hp_swap
      rw [hp_swap, hp]; exact mkStepFun_symm P c hc_symm p
  }
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_mk (mkStepFun P c)
      (mkStepFun_measurable P c).aestronglyMeasurable,
      mkStepFun_mem_Icc_ae P c hc_mem] with p hp h_Icc
    rw [hp]; exact h_Icc
omit [StandardBorelSpace α] in
theorem cutNormDiff_mkStepGraphon_le (P : MeasurablePartition α μ)
    (c c' : Set α → Set α → ℝ)
    (hc_symm : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T = c T S)
    (hc_mem : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T ∈ Set.Icc 0 1)
    (hc'_symm : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c' S T = c' T S)
    (hc'_mem : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c' S T ∈ Set.Icc 0 1)
    (δ : ℝ) (hδ : ∀ S ∈ P.parts, ∀ T ∈ P.parts, |c S T - c' S T| ≤ δ) :
    cutNormDiff (mkStepGraphon P c hc_symm hc_mem)
               (mkStepGraphon P c' hc'_symm hc'_mem) ≤ δ := by
  have hδ_nn : 0 ≤ δ := by
    have h_ne : P.parts.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h_ae := P.ae_covers
      have : ∀ᵐ _ ∂μ, False := by
        filter_upwards [h_ae] with x ⟨S, hS, _⟩
        simp [h] at hS
      exact absurd this (by
        rw [Filter.eventually_false_iff_eq_bot]
        exact (IsProbabilityMeasure.ae_neBot (μ := μ)).ne)
    obtain ⟨S, hS⟩ := h_ne
    exact le_trans (abs_nonneg _) (hδ S hS S hS)
  have h_diff_ae : ∀ᵐ p ∂(μ.prod μ), |mkStepFun P c p - mkStepFun P c' p| ≤ δ := by
    have h_fst : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ P.parts, p.1 ∈ S :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst P.ae_covers
    have h_snd : ∀ᵐ p ∂(μ.prod μ), ∃ T ∈ P.parts, p.2 ∈ T :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd P.ae_covers
    filter_upwards [h_fst, h_snd] with p ⟨S, hS, hpS⟩ ⟨T, hT, hpT⟩
    have hp : p ∈ S ×ˢ T := Set.mem_prod.mpr ⟨hpS, hpT⟩
    rw [mkStepFun_eq_at P c hS hT hp, mkStepFun_eq_at P c' hS hT hp]
    exact hδ S hS T hT
  set U := mkStepGraphon P c hc_symm hc_mem
  set W := mkStepGraphon P c' hc'_symm hc'_mem
  have hU_eq : ∀ᵐ p ∂(μ.prod μ), U.toAEEqFun p = mkStepFun P c p :=
    AEEqFun.coeFn_mk (mkStepFun P c) (mkStepFun_measurable P c).aestronglyMeasurable
  have hW_eq : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = mkStepFun P c' p :=
    AEEqFun.coeFn_mk (mkStepFun P c') (mkStepFun_measurable P c').aestronglyMeasurable
  have h_ae_bound : ∀ᵐ p ∂(μ.prod μ), |U.toAEEqFun p - W.toAEEqFun p| ≤ δ := by
    filter_upwards [hU_eq, hW_eq, h_diff_ae] with p hU hW hdiff
    rw [hU, hW]; exact hdiff
  unfold cutNormDiff
  apply Real.iSup_le _ hδ_nn; intro S'
  apply Real.iSup_le _ hδ_nn; intro _
  apply Real.iSup_le _ hδ_nn; intro T'
  apply Real.iSup_le _ hδ_nn; intro _
  simp only [rectIntegralDiff]
  calc |∫ p in S' ×ˢ T', (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ)|
      ≤ ∫ p in S' ×ˢ T', |U.toAEEqFun p - W.toAEEqFun p| ∂(μ.prod μ) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in S' ×ˢ T', δ ∂(μ.prod μ) := by
        apply setIntegral_mono_ae_restrict
        · exact ((SymmKernel.graphon_integrable U).sub
            (SymmKernel.graphon_integrable W)).abs.integrableOn
        · exact integrable_const δ
        · exact ae_restrict_of_ae h_ae_bound
    _ = (μ.prod μ).real (S' ×ˢ T') * δ := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ_nn
        rw [Measure.real]
        have h_le : (μ.prod μ) (S' ×ˢ T') ≤ 1 := by
          calc (μ.prod μ) (S' ×ˢ T') ≤ (μ.prod μ) univ := measure_mono (subset_univ _)
            _ = 1 := (inferInstance : IsProbabilityMeasure (μ.prod μ)).measure_univ
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by
          simp only [ENNReal.ofReal_one]; exact h_le)
    _ = δ := one_mul δ
section
variable [NullSingletonClass μ]
theorem cutNormDiff_le_of_ae_agree_off_strip (U W : Graphon α μ)
    (E : Set α) (hE : MeasurableSet E)
    (h_agree : ∀ᵐ p ∂(μ.prod μ), p.1 ∉ E → p.2 ∉ E →
        U.toAEEqFun p = W.toAEEqFun p) :
    cutNormDiff U W ≤ 2 * (μ E).toReal := by
  unfold cutNormDiff
  have h_bound_nn : 0 ≤ 2 * (μ E).toReal := by positivity
  apply Real.iSup_le _ h_bound_nn; intro S
  apply Real.iSup_le _ h_bound_nn; intro hS
  apply Real.iSup_le _ h_bound_nn; intro T
  apply Real.iSup_le _ h_bound_nn; intro hT
  simp only [rectIntegralDiff]
  set f := fun p : α × α => U.toAEEqFun p - W.toAEEqFun p with hf_def
  have hf_int : Integrable f (μ.prod μ) :=
    (SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable W)
  have hf_le_one : ∀ᵐ p ∂(μ.prod μ), |f p| ≤ 1 := by
    filter_upwards [U.ae_mem_Icc, W.ae_mem_Icc] with p hU hW
    rw [abs_le]; exact ⟨by linarith [hU.1, hW.2], by linarith [hU.2, hW.1]⟩
  have hSE := hS.inter hE
  have hSdE := hS.diff hE
  have hTE := hT.inter hE
  have hTdE := hT.diff hE
  have h_ST_decomp : S ×ˢ T = ((S ∩ E) ×ˢ T) ∪ ((S \ E) ×ˢ T) := by
    rw [← Set.union_prod, Set.inter_union_sdiff]
  have h_SdET_decomp : (S \ E) ×ˢ T = ((S \ E) ×ˢ (T ∩ E)) ∪ ((S \ E) ×ˢ (T \ E)) := by
    rw [← Set.prod_union, Set.inter_union_sdiff]
  have h_disj1 : Disjoint ((S ∩ E) ×ˢ T) ((S \ E) ×ˢ T) :=
    disjoint_inf_sdiff.set_prod_left T T
  have h_disj2 : Disjoint ((S \ E) ×ˢ (T ∩ E)) ((S \ E) ×ˢ (T \ E)) :=
    disjoint_inf_sdiff.set_prod_right (S \ E) (S \ E)
  have h_int1 : IntegrableOn f ((S ∩ E) ×ˢ T) (μ.prod μ) := hf_int.integrableOn
  have h_int2 : IntegrableOn f ((S \ E) ×ˢ T) (μ.prod μ) := hf_int.integrableOn
  have h_int3 : IntegrableOn f ((S \ E) ×ˢ (T ∩ E)) (μ.prod μ) := hf_int.integrableOn
  have h_int4 : IntegrableOn f ((S \ E) ×ˢ (T \ E)) (μ.prod μ) := hf_int.integrableOn
  have h_zero : ∫ p in (S \ E) ×ˢ (T \ E), f p ∂(μ.prod μ) = 0 := by
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [h_agree] with p hp hpmem
    have hp1 : p.1 ∉ E := hpmem.1.2
    have hp2 : p.2 ∉ E := hpmem.2.2
    simp [hf_def, hp hp1 hp2]
  have hE_ne_top : μ E ≠ ⊤ := measure_ne_top μ E
  have h_piece1 : |∫ p in (S ∩ E) ×ˢ T, f p ∂(μ.prod μ)| ≤ (μ E).toReal := by
    calc |∫ p in (S ∩ E) ×ˢ T, f p ∂(μ.prod μ)|
        ≤ ∫ p in (S ∩ E) ×ˢ T, |f p| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ in (S ∩ E) ×ˢ T, (1 : ℝ) ∂(μ.prod μ) := by
          apply setIntegral_mono_ae_restrict
          · exact hf_int.abs.integrableOn
          · exact integrable_const 1
          · exact ae_restrict_of_ae hf_le_one
      _ = ((μ.prod μ) ((S ∩ E) ×ˢ T)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
      _ = (μ (S ∩ E) * μ T).toReal := by rw [Measure.prod_prod]
      _ ≤ (μ E * 1).toReal := by
          apply ENNReal.toReal_mono (by rw [mul_one]; exact hE_ne_top)
          exact mul_le_mul' (measure_mono Set.inter_subset_right)
            (by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _))
      _ = (μ E).toReal := by rw [mul_one]
  have h_piece2 : |∫ p in (S \ E) ×ˢ (T ∩ E), f p ∂(μ.prod μ)| ≤ (μ E).toReal := by
    calc |∫ p in (S \ E) ×ˢ (T ∩ E), f p ∂(μ.prod μ)|
        ≤ ∫ p in (S \ E) ×ˢ (T ∩ E), |f p| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ in (S \ E) ×ˢ (T ∩ E), (1 : ℝ) ∂(μ.prod μ) := by
          apply setIntegral_mono_ae_restrict
          · exact hf_int.abs.integrableOn
          · exact integrable_const 1
          · exact ae_restrict_of_ae hf_le_one
      _ = ((μ.prod μ) ((S \ E) ×ˢ (T ∩ E))).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
      _ = (μ (S \ E) * μ (T ∩ E)).toReal := by rw [Measure.prod_prod]
      _ ≤ (1 * μ E).toReal := by
          apply ENNReal.toReal_mono (by rw [one_mul]; exact hE_ne_top)
          exact mul_le_mul'
            (by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _))
            (measure_mono Set.inter_subset_right)
      _ = (μ E).toReal := by rw [one_mul]
  have h_split2 : ∫ p in (S \ E) ×ˢ T, f p ∂(μ.prod μ) =
      (∫ p in (S \ E) ×ˢ (T ∩ E), f p ∂(μ.prod μ)) +
      (∫ p in (S \ E) ×ˢ (T \ E), f p ∂(μ.prod μ)) := by
    rw [h_SdET_decomp, setIntegral_union h_disj2 (hSdE.prod hTdE) h_int3 h_int4]
  have h_main_split : ∫ p in S ×ˢ T, f p ∂(μ.prod μ) =
      (∫ p in (S ∩ E) ×ˢ T, f p ∂(μ.prod μ)) +
      (∫ p in (S \ E) ×ˢ T, f p ∂(μ.prod μ)) := by
    rw [h_ST_decomp]; exact setIntegral_union h_disj1 (hSdE.prod hT) h_int1 h_int2
  calc |∫ p in S ×ˢ T, f p ∂(μ.prod μ)|
      = |(∫ p in (S ∩ E) ×ˢ T, f p ∂(μ.prod μ)) +
         ((∫ p in (S \ E) ×ˢ (T ∩ E), f p ∂(μ.prod μ)) +
          (∫ p in (S \ E) ×ˢ (T \ E), f p ∂(μ.prod μ)))| := by
        rw [h_main_split, h_split2]
    _ = |(∫ p in (S ∩ E) ×ˢ T, f p ∂(μ.prod μ)) +
         (∫ p in (S \ E) ×ˢ (T ∩ E), f p ∂(μ.prod μ))| := by
        rw [h_zero, add_zero]
    _ ≤ |∫ p in (S ∩ E) ×ˢ T, f p ∂(μ.prod μ)| +
        |∫ p in (S \ E) ×ˢ (T ∩ E), f p ∂(μ.prod μ)| := abs_add_le _ _
    _ ≤ (μ E).toReal + (μ E).toReal := add_le_add h_piece1 h_piece2
    _ = 2 * (μ E).toReal := by ring
theorem stepGraphon_reround_to_equipartition
    (P : MeasurablePartition α μ) (c : Set α → Set α → ℝ)
    (hc_symm : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T = c T S)
    (hc_mem : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T ∈ Set.Icc 0 1)
    {q : ℕ} (hq : 0 < q) :
    ∃ (Q : MeasurablePartition α μ) (cQ : Set α → Set α → ℝ)
      (hcQ_symm : ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, cQ A B = cQ B A)
      (hcQ_mem : ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, cQ A B ∈ Set.Icc 0 1),
      Q.parts.card = q ∧
      (∀ A ∈ Q.parts, μ A = (1 : ℝ≥0∞) / q) ∧
      cutNormDiff (mkStepGraphon P c hc_symm hc_mem) (mkStepGraphon Q cQ hcQ_symm hcQ_mem)
        ≤ 2 * (P.parts.card : ℝ) / q := by
  classical
  obtain ⟨Q, hQcard, hQmu, bad, hbad_meas, hbad_le, hrefine⟩ :=
    exists_equipartition_almost_refining P hq
  have hQne : Q.parts.Nonempty := by rw [← Finset.card_pos, hQcard]; exact hq
  obtain ⟨A₀, hA₀⟩ := hQne
  obtain ⟨S₀, hS₀, -⟩ := hrefine A₀ hA₀
  choose par hpar_mem hpar_sub using hrefine
  set parentOf : Set α → Set α := fun A => if hA : A ∈ Q.parts then par A hA else S₀
    with hpar_def
  have hparentOf_mem : ∀ A, parentOf A ∈ P.parts := by
    intro A
    simp only [hpar_def]
    by_cases hA : A ∈ Q.parts
    · rw [dif_pos hA]; exact hpar_mem A hA
    · rw [dif_neg hA]; exact hS₀
  have hparentOf_sub : ∀ A, A ∈ Q.parts → A \ bad ⊆ parentOf A := by
    intro A hA
    simp only [hpar_def]
    rw [dif_pos hA]; exact hpar_sub A hA
  set cQ : Set α → Set α → ℝ := fun A B => c (parentOf A) (parentOf B) with hcQ_def
  have hcQ_symm : ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, cQ A B = cQ B A := by
    intro A _ B _
    simp only [hcQ_def]
    exact hc_symm _ (hparentOf_mem A) _ (hparentOf_mem B)
  have hcQ_mem : ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, cQ A B ∈ Set.Icc 0 1 := by
    intro A _ B _
    simp only [hcQ_def]
    exact hc_mem _ (hparentOf_mem A) _ (hparentOf_mem B)
  refine ⟨Q, cQ, hcQ_symm, hcQ_mem, hQcard, hQmu, ?_⟩
  have hU_eq : ∀ᵐ p ∂(μ.prod μ),
      (mkStepGraphon P c hc_symm hc_mem).toAEEqFun p = mkStepFun P c p :=
    AEEqFun.coeFn_mk (mkStepFun P c) (mkStepFun_measurable P c).aestronglyMeasurable
  have hW_eq : ∀ᵐ p ∂(μ.prod μ),
      (mkStepGraphon Q cQ hcQ_symm hcQ_mem).toAEEqFun p = mkStepFun Q cQ p :=
    AEEqFun.coeFn_mk (mkStepFun Q cQ) (mkStepFun_measurable Q cQ).aestronglyMeasurable
  have hAcov : ∀ᵐ p ∂(μ.prod μ), ∃ A ∈ Q.parts, p.1 ∈ A :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst Q.ae_covers
  have hBcov : ∀ᵐ p ∂(μ.prod μ), ∃ B ∈ Q.parts, p.2 ∈ B :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd Q.ae_covers
  refine le_trans (cutNormDiff_le_of_ae_agree_off_strip _ _ bad hbad_meas ?_) ?_
  ·
    filter_upwards [hU_eq, hW_eq, hAcov, hBcov] with p hPeq hQeq hAc hBc h1 h2
    obtain ⟨A, hA, hpA⟩ := hAc
    obtain ⟨B, hB, hpB⟩ := hBc
    have hp1par : p.1 ∈ parentOf A := hparentOf_sub A hA ⟨hpA, h1⟩
    have hp2par : p.2 ∈ parentOf B := hparentOf_sub B hB ⟨hpB, h2⟩
    rw [hPeq, hQeq,
      mkStepFun_eq_at P c (hparentOf_mem A) (hparentOf_mem B)
        (Set.mem_prod.mpr ⟨hp1par, hp2par⟩),
      mkStepFun_eq_at Q cQ hA hB (Set.mem_prod.mpr ⟨hpA, hpB⟩)]
  ·
    have hqE : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
    have hne : ((P.parts.card : ℝ≥0∞) / q) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hqE
    have hbad_toReal : (μ bad).toReal ≤ (P.parts.card : ℝ) / q := by
      calc (μ bad).toReal ≤ ((P.parts.card : ℝ≥0∞) / q).toReal :=
            ENNReal.toReal_mono hne hbad_le
        _ = (P.parts.card : ℝ) / q := by
            rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [mul_div_assoc]
    linarith [hbad_toReal]
end
theorem totallyBounded [NullSingletonClass μ] (ε : ℝ) (hε : ε > 0) :
    ∃ (S : Finset (Graphon α μ)), ∀ W : Graphon α μ, ∃ V ∈ S, cutDistance W V ≤ ε := by
  classical
  set ε₃ := ε / 3 with hε₃_def
  have hε₃ : ε₃ > 0 := by positivity
  set N := Nat.ceil (3 / ε) with hN_def
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have h1N_le : (1 : ℝ) / N ≤ ε₃ := by
    rw [hε₃_def]
    have hN_le : (3 / ε : ℝ) ≤ N := Nat.le_ceil (3 / ε)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN_pos) (by norm_num : (0:ℝ) < 3), one_mul]
    calc (3 : ℝ) = ε * (3 / ε) := by field_simp
      _ ≤ ε * N := by apply mul_le_mul_of_nonneg_left hN_le hε.le
  set m₀ := regularityBound ε₃ with hm₀_def
  set q := Nat.ceil (6 * (m₀ : ℝ) / ε) + 1 with hq_def
  have hq : 0 < q := by omega
  have hq_real : (0 : ℝ) < q := by exact_mod_cast hq
  have hεq : 6 * (m₀ : ℝ) ≤ ε * q := by
    have h1 : (6 * (m₀ : ℝ) / ε) ≤ q := by
      have hc := Nat.le_ceil (6 * (m₀ : ℝ) / ε)
      rw [hq_def]; push_cast; linarith
    calc 6 * (m₀ : ℝ) = ε * (6 * (m₀ : ℝ) / ε) := by field_simp
      _ ≤ ε * q := by apply mul_le_mul_of_nonneg_left h1 hε.le
  have h2m0q : 2 * (m₀ : ℝ) / q ≤ ε₃ := by
    rw [div_le_iff₀ hq_real, hε₃_def]; nlinarith [hεq]
  obtain ⟨E, hEcard, hEmu, -⟩ :=
    exists_equipartition_almost_refining (trivialPartition (α := α) (μ := μ)) hq
  set eqE := (E.parts.equivFinOfCardEq hEcard).symm with heqE_def
  set ιE : Fin q → Set α := fun i => (eqE i : Set α) with hιE_def
  have hιE_mem : ∀ i, ιE i ∈ E.parts := fun i => (eqE i).2
  have hιE_inj : Function.Injective ιE := fun i j h => eqE.injective (Subtype.ext h)
  have hιE_mu : ∀ i, μ (ιE i) = (1 : ℝ≥0∞) / q := fun i => hEmu _ (hιE_mem i)
  let toCoeff : (↑E.parts → ↑E.parts → Fin (N + 1)) → Set α → Set α → ℝ :=
    fun f S T =>
      if hS : S ∈ E.parts then
        if hT : T ∈ E.parts then
          ((f ⟨S, hS⟩ ⟨T, hT⟩ : ℕ) + (f ⟨T, hT⟩ ⟨S, hS⟩ : ℕ)) / (2 * N)
        else 0
      else 0
  have htoCoeff_symm : ∀ f, ∀ S ∈ E.parts, ∀ T ∈ E.parts,
      toCoeff f S T = toCoeff f T S := by
    intro f S hS T hT
    simp only [toCoeff, hS, hT, dif_pos]
    ring
  have htoCoeff_mem : ∀ f, ∀ S ∈ E.parts, ∀ T ∈ E.parts,
      toCoeff f S T ∈ Set.Icc 0 1 := by
    intro f S hS T hT
    simp only [toCoeff, hS, hT, dif_pos, Set.mem_Icc]
    refine ⟨by positivity, ?_⟩
    have h1 : (f ⟨S, hS⟩ ⟨T, hT⟩ : ℕ) ≤ N := by omega
    have h2 : (f ⟨T, hT⟩ ⟨S, hS⟩ : ℕ) ≤ N := by omega
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
    have h1' : (↑(f ⟨S, hS⟩ ⟨T, hT⟩ : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h1
    have h2' : (↑(f ⟨T, hT⟩ ⟨S, hS⟩ : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2
    linarith
  let netMap : (↑E.parts → ↑E.parts → Fin (N + 1)) → Graphon α μ :=
    fun f => mkStepGraphon E (toCoeff f) (htoCoeff_symm f) (htoCoeff_mem f)
  let net : Finset (Graphon α μ) := Finset.univ.image netMap
  use net
  intro W
  obtain ⟨P_W, hP_W_card, hP_W_close⟩ := regularity W ε₃ hε₃
  have h_cd_step : cutDistance W (stepify P_W W) ≤ ε₃ :=
    (cutDistance_le_cutNormDiff W (stepify P_W W)).trans hP_W_close
  have hRA_symm : ∀ S ∈ P_W.parts, ∀ T ∈ P_W.parts,
      rectAverage W S T = rectAverage W T S := by
    intro S hS T hT
    exact rectAverage_symm W S T (P_W.measurableSet_part hS) (P_W.measurableSet_part hT)
  have hRA_mem : ∀ S ∈ P_W.parts, ∀ T ∈ P_W.parts,
      rectAverage W S T ∈ Set.Icc 0 1 := by
    intro S hS T hT
    exact rectAverage_mem_Icc W S T (P_W.measurableSet_part hS) (P_W.measurableSet_part hT)
  set V_avg := mkStepGraphon P_W (rectAverage W) hRA_symm hRA_mem with hV_avg_def
  have h_stepify_eq_avg : ∀ᵐ p ∂(μ.prod μ),
      (stepify P_W W).toAEEqFun p = V_avg.toAEEqFun p := by
    have h_fun_eq : stepifyFun P_W W = mkStepFun P_W (rectAverage W) := rfl
    have h1 := stepify_ae P_W W
    have h2 : ∀ᵐ p ∂(μ.prod μ), V_avg.toAEEqFun p = mkStepFun P_W (rectAverage W) p :=
      AEEqFun.coeFn_mk _ _
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, h_fun_eq, hp2]
  have h_cn_zero : cutNormDiff (stepify P_W W) V_avg = 0 := by
    unfold cutNormDiff rectIntegralDiff
    apply le_antisymm
    · apply Real.iSup_le _ le_rfl
      intro S'; apply Real.iSup_le _ le_rfl
      intro hS'; apply Real.iSup_le _ le_rfl
      intro T'; apply Real.iSup_le _ le_rfl
      intro hT'
      have h_ae : ∀ᵐ p ∂(μ.prod μ),
          (stepify P_W W).toAEEqFun p - V_avg.toAEEqFun p = 0 := by
        filter_upwards [h_stepify_eq_avg] with p hp
        rw [hp, sub_self]
      have h_zero : ∫ p in S' ×ˢ T',
          ((stepify P_W W).toAEEqFun p - V_avg.toAEEqFun p) ∂(μ.prod μ) = 0 := by
        rw [setIntegral_congr_ae (hS'.prod hT') (h_ae.mono (fun p hp _ => hp))]
        simp
      rw [h_zero]; simp
    · exact cutNormDiff_nonneg _ _
  have h_cd_stepavg : cutDistance (stepify P_W W) V_avg ≤ 0 :=
    (cutDistance_le_cutNormDiff _ _).trans (le_of_eq h_cn_zero)
  obtain ⟨Q, cQ, hcQ_symm, hcQ_mem, hQcard, hQmu, hbound⟩ :=
    stepGraphon_reround_to_equipartition P_W (rectAverage W) hRA_symm hRA_mem hq
  set V_Q := mkStepGraphon Q cQ hcQ_symm hcQ_mem with hV_Q_def
  rw [← hV_avg_def] at hbound
  have h_cd_reround : cutDistance V_avg V_Q ≤ ε₃ := by
    calc cutDistance V_avg V_Q ≤ cutNormDiff V_avg V_Q := cutDistance_le_cutNormDiff _ _
      _ ≤ 2 * (P_W.parts.card : ℝ) / q := hbound
      _ ≤ 2 * (m₀ : ℝ) / q := by gcongr
      _ ≤ ε₃ := h2m0q
  let roundCQ : Set α → Set α → ℝ := fun S T =>
    if hS : S ∈ Q.parts then
      if hT : T ∈ Q.parts then
        (Nat.floor (cQ S T * N) : ℝ) / N
      else 0
    else 0
  have hroundCQ_symm : ∀ S ∈ Q.parts, ∀ T ∈ Q.parts, roundCQ S T = roundCQ T S := by
    intro S hS T hT
    simp only [roundCQ, hS, hT, dif_pos]
    rw [hcQ_symm S hS T hT]
  have hroundCQ_mem : ∀ S ∈ Q.parts, ∀ T ∈ Q.parts, roundCQ S T ∈ Set.Icc 0 1 := by
    intro S hS T hT
    simp only [roundCQ, hS, hT, dif_pos, Set.mem_Icc]
    have hc := hcQ_mem S hS T hT
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Nat.cast_pos.mpr hN_pos)]
    have : cQ S T * N ≤ N := by nlinarith [hc.2]
    exact_mod_cast Nat.floor_le_of_le (by exact_mod_cast this)
  have hroundCQ_close : ∀ S ∈ Q.parts, ∀ T ∈ Q.parts,
      |cQ S T - roundCQ S T| ≤ 1 / (N : ℝ) := by
    intro S hS T hT
    simp only [roundCQ, hS, hT, dif_pos]
    have hc := hcQ_mem S hS T hT
    have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h_nn : 0 ≤ cQ S T * N := mul_nonneg hc.1 (Nat.cast_nonneg N)
    have h_floor_le : (Nat.floor (cQ S T * N) : ℝ) ≤ cQ S T * N := Nat.floor_le h_nn
    have h_lt : cQ S T * ↑N < (Nat.floor (cQ S T * ↑N) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h_sub_nn : 0 ≤ cQ S T - (↑⌊cQ S T * ↑N⌋₊ : ℝ) / N := by
        rw [sub_nonneg, div_le_iff₀ hN_pos']; linarith
      have h_inv_pos : (0 : ℝ) < 1 / N := div_pos one_pos hN_pos'
      linarith
    · rw [sub_le_iff_le_add,
        show 1 / (↑N : ℝ) + (↑⌊cQ S T * ↑N⌋₊ : ℝ) / ↑N =
          (↑⌊cQ S T * ↑N⌋₊ + 1) / ↑N from by ring, le_div_iff₀ hN_pos']
      linarith
  set V_QR := mkStepGraphon Q roundCQ hroundCQ_symm hroundCQ_mem with hV_QR_def
  have h_cn_grid : cutNormDiff V_Q V_QR ≤ 1 / (N : ℝ) :=
    cutNormDiff_mkStepGraphon_le Q cQ roundCQ hcQ_symm hcQ_mem
      hroundCQ_symm hroundCQ_mem (1 / N) hroundCQ_close
  have h_cd_grid : cutDistance V_Q V_QR ≤ ε₃ := by
    calc cutDistance V_Q V_QR ≤ cutNormDiff V_Q V_QR := cutDistance_le_cutNormDiff _ _
      _ ≤ 1 / (N : ℝ) := h_cn_grid
      _ ≤ ε₃ := h1N_le
  set eqQ := (Q.parts.equivFinOfCardEq hQcard).symm with heqQ_def
  set ιQ : Fin q → Set α := fun i => (eqQ i : Set α) with hιQ_def
  have hιQ_mem : ∀ i, ιQ i ∈ Q.parts := fun i => (eqQ i).2
  have hιQ_inj : Function.Injective ιQ := fun i j h => eqQ.injective (Subtype.ext h)
  have hιQ_mu : ∀ i, μ (ιQ i) = (1 : ℝ≥0∞) / q := fun i => hQmu _ (hιQ_mem i)
  have hμ_match : ∀ i, μ (ιE i) = μ (ιQ i) := fun i => by rw [hιE_mu, hιQ_mu]
  obtain ⟨e, he, h_align⟩ :=
    MeasurePreserving.exists_controlled_cell_alignment E Q ιE ιQ
      hιE_mem hιQ_mem hιE_inj hιQ_inj hμ_match
  let f : ↑E.parts → ↑E.parts → Fin (N + 1) := fun S T =>
    ⟨Nat.floor (cQ (ιQ (eqE.symm S)) (ιQ (eqE.symm T)) * N), by
      have hc := hcQ_mem (ιQ (eqE.symm S)) (hιQ_mem _) (ιQ (eqE.symm T)) (hιQ_mem _)
      apply Nat.lt_succ_of_le
      exact Nat.floor_le_of_le
        (by exact_mod_cast (by nlinarith [hc.2] :
          cQ (ιQ (eqE.symm S)) (ιQ (eqE.symm T)) * ↑N ≤ ↑N))⟩
  have h_coeff_eq : ∀ S (hS : S ∈ E.parts) T (hT : T ∈ E.parts),
      toCoeff f S T = roundCQ (ιQ (eqE.symm ⟨S, hS⟩)) (ιQ (eqE.symm ⟨T, hT⟩)) := by
    intro S hS T hT
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    simp only [toCoeff, hS, hT, dif_pos, f, roundCQ,
      hιQ_mem (eqE.symm ⟨S, hS⟩), hιQ_mem (eqE.symm ⟨T, hT⟩)]
    have h_symm := hcQ_symm (ιQ (eqE.symm ⟨T, hT⟩)) (hιQ_mem _)
      (ιQ (eqE.symm ⟨S, hS⟩)) (hιQ_mem _)
    rw [h_symm]
    field_simp
    ring
  have hf_mem : netMap f ∈ net := Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩
  have h_align_all : ∀ᵐ x ∂μ, ∀ i, x ∈ ιE i → e x ∈ ιQ i := (ae_all_iff).mpr h_align
  have h_e_fst : ∀ᵐ p ∂(μ.prod μ), ∀ i, p.1 ∈ ιE i → e p.1 ∈ ιQ i :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h_align_all
  have h_e_snd : ∀ᵐ p ∂(μ.prod μ), ∀ i, p.2 ∈ ιE i → e p.2 ∈ ιQ i :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h_align_all
  have h_fst : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ E.parts, p.1 ∈ S :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst E.ae_covers
  have h_snd : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ E.parts, p.2 ∈ S :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd E.ae_covers
  have h_pb := pullback_ae V_QR (⇑e) he
  have h_net : ∀ᵐ p ∂(μ.prod μ),
      (netMap f).toAEEqFun p = mkStepFun E (toCoeff f) p := AEEqFun.coeFn_mk _ _
  have h_vr : ∀ᵐ p ∂(μ.prod μ),
      V_QR.toAEEqFun p = mkStepFun Q roundCQ p := AEEqFun.coeFn_mk _ _
  have h_vr_image : ∀ᵐ p ∂(μ.prod μ),
      V_QR.toAEEqFun (e p.1, e p.2) = mkStepFun Q roundCQ (e p.1, e p.2) :=
    (MeasurePreserving.prod he he).quasiMeasurePreserving.ae h_vr
  have h_pb_ae : ∀ᵐ p ∂(μ.prod μ),
      (pullback V_QR e he).toAEEqFun p = (netMap f).toAEEqFun p := by
    filter_upwards [h_pb, h_net, h_vr_image, h_fst, h_snd, h_e_fst, h_e_snd]
      with p h_pb h_net h_vr_image ⟨S₁, hS₁, hpS₁⟩ ⟨S₂, hS₂, hpS₂⟩ h_ef h_es
    rw [h_pb]
    have hpi₁ : p.1 ∈ ιE (eqE.symm ⟨S₁, hS₁⟩) := by
      show p.1 ∈ ((eqE (eqE.symm ⟨S₁, hS₁⟩)) : Set α)
      rw [Equiv.apply_symm_apply]; exact hpS₁
    have hpi₂ : p.2 ∈ ιE (eqE.symm ⟨S₂, hS₂⟩) := by
      show p.2 ∈ ((eqE (eqE.symm ⟨S₂, hS₂⟩)) : Set α)
      rw [Equiv.apply_symm_apply]; exact hpS₂
    have heQ₁ : e p.1 ∈ ιQ (eqE.symm ⟨S₁, hS₁⟩) := h_ef _ hpi₁
    have heQ₂ : e p.2 ∈ ιQ (eqE.symm ⟨S₂, hS₂⟩) := h_es _ hpi₂
    have h_vr_val : V_QR.toAEEqFun (e p.1, e p.2)
        = roundCQ (ιQ (eqE.symm ⟨S₁, hS₁⟩)) (ιQ (eqE.symm ⟨S₂, hS₂⟩)) := by
      rw [h_vr_image]
      exact mkStepFun_eq_at Q roundCQ (hιQ_mem _) (hιQ_mem _)
        (Set.mem_prod.mpr ⟨heQ₁, heQ₂⟩)
    rw [h_vr_val, h_net,
      mkStepFun_eq_at E (toCoeff f) hS₁ hS₂ (Set.mem_prod.mpr ⟨hpS₁, hpS₂⟩),
      h_coeff_eq S₁ hS₁ S₂ hS₂]
  have h_cn_pb : cutNormDiff (pullback V_QR e he) (netMap f) = 0 := by
    apply le_antisymm
    · unfold cutNormDiff rectIntegralDiff
      apply Real.iSup_le _ le_rfl; intro S'
      apply Real.iSup_le _ le_rfl; intro hS'
      apply Real.iSup_le _ le_rfl; intro T'
      apply Real.iSup_le _ le_rfl; intro hT'
      have h_zero_ae : ∀ᵐ p ∂(μ.prod μ),
          (pullback V_QR e he).toAEEqFun p - (netMap f).toAEEqFun p = 0 := by
        filter_upwards [h_pb_ae] with p hp; rw [hp, sub_self]
      rw [setIntegral_congr_ae (hS'.prod hT') (h_zero_ae.mono (fun p hp _ => hp))]
      simp
    · exact cutNormDiff_nonneg _ _
  have h_cd_transfer : cutDistance V_QR (netMap f) ≤ 0 := by
    calc cutDistance V_QR (netMap f)
        ≤ cutDistance V_QR (pullback V_QR e he)
          + cutDistance (pullback V_QR e he) (netMap f) :=
          cutDistance_triangle _ _ _
      _ = 0 + cutDistance (pullback V_QR e he) (netMap f) := by
          rw [cutDistance_pullback_eq_zero]
      _ ≤ 0 + cutNormDiff (pullback V_QR e he) (netMap f) := by
          linarith [cutDistance_le_cutNormDiff (pullback V_QR e he) (netMap f)]
      _ = 0 := by rw [h_cn_pb]; ring
  refine ⟨netMap f, hf_mem, ?_⟩
  have hT1 := cutDistance_triangle W V_QR (netMap f)
  have hT2 := cutDistance_triangle W V_Q V_QR
  have hT3 := cutDistance_triangle W V_avg V_Q
  have hT4 := cutDistance_triangle W (stepify P_W W) V_avg
  linarith [h_cd_step, h_cd_stepavg, h_cd_reround, h_cd_grid, h_cd_transfer,
    hT1, hT2, hT3, hT4]
end TotalBoundedness
section Completeness
variable [IsProbabilityMeasure μ] [StandardBorelSpace α]
def IsCauchy (W : ℕ → Graphon α μ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m n, m ≥ N → n ≥ N → cutDistance (W m) (W n) < ε
private theorem exists_cutNormDiff_cauchy_realignment [NullSingletonClass μ]
    (V : ℕ → Graphon α μ)
    (h_rapid : ∀ k, cutDistance (V (k + 1)) (V k) ≤ 1 / 2 ^ k + 1 / 3 ^ k) :
    ∃ (f : ℕ → α ≃ᵐ α) (hf : ∀ k, MeasurePreserving (f k) μ μ)
      (δ : ℕ → ℝ) (_ : Summable δ) (_ : ∀ k, 0 ≤ δ k),
      ∀ k, cutNormDiff (pullback (V (k + 1)) (f (k + 1)) (hf (k + 1)))
                        (pullback (V k) (f k) (hf k)) ≤ δ k := by
  have h_witness : ∀ k, ∃ (σ : α ≃ᵐ α) (hσ : MeasurePreserving σ μ μ),
      cutNormDiff (pullback (V (k + 1)) σ hσ) (V k) < cutDistance (V (k + 1)) (V k) + 1 / 3 ^ k := by
    intro k
    exact exists_mpEquiv_cutNormDiff_lt_add (V (k + 1)) (V k) (by positivity)
  choose σ hσ h_σ_bound using h_witness
  let f : ℕ → α ≃ᵐ α := fun k => Nat.rec (MeasurableEquiv.refl α) (fun k prev => prev.trans (σ k)) k
  have hf : ∀ k, MeasurePreserving (f k) μ μ := by
    intro k; induction k with
    | zero => exact MeasurePreserving.id μ
    | succ k ih =>
      show MeasurePreserving (↑(σ k) ∘ ↑(f k)) μ μ
      exact (hσ k).comp ih
  let δ : ℕ → ℝ := fun k => 1 / 2 ^ k + 2 / 3 ^ k
  have hδ_pos : ∀ k, 0 ≤ δ k := fun k => by positivity
  have hδ_sum : Summable δ := by
    apply Summable.add
    · have : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      convert this using 1; ext k; rw [one_div, one_div, inv_pow]
    · have h : Summable (fun k : ℕ => ((1 : ℝ) / 3) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      have h2 := h.mul_left 2
      simp only [one_div] at h2
      exact h2.congr (fun k => by rw [inv_pow]; ring)
  refine ⟨f, hf, δ, hδ_sum, hδ_pos, fun k => ?_⟩
  have h_comp : pullback (V (k + 1)) (↑(σ k) ∘ ↑(f k)) ((hσ k).comp (hf k)) =
      pullback (pullback (V (k + 1)) (σ k) (hσ k)) (↑(f k)) (hf k) :=
    (pullback_pullback (V (k + 1)) (↑(σ k)) (hσ k) (↑(f k)) (hf k)).symm
  show cutNormDiff (pullback (V (k + 1)) (↑(σ k) ∘ ↑(f k)) ((hσ k).comp (hf k)))
      (pullback (V k) (↑(f k)) (hf k)) ≤ δ k
  calc cutNormDiff (pullback (V (k + 1)) (↑(σ k) ∘ ↑(f k)) ((hσ k).comp (hf k)))
          (pullback (V k) (↑(f k)) (hf k))
      = cutNormDiff (pullback (pullback (V (k + 1)) (σ k) (hσ k)) (↑(f k)) (hf k))
          (pullback (V k) (↑(f k)) (hf k)) := by rw [h_comp]
    _ = cutNormDiff (pullback (V (k + 1)) (σ k) (hσ k)) (V k) :=
        cutNormDiff_pullback_measurableEquiv _ _ (f k) (hf k)
    _ ≤ cutDistance (V (k + 1)) (V k) + 1 / 3 ^ k := le_of_lt (h_σ_bound k)
    _ ≤ (1 / 2 ^ k + 1 / 3 ^ k) + 1 / 3 ^ k := by linarith [h_rapid k]
    _ = δ k := by ring
omit [StandardBorelSpace α] in
set_option maxHeartbeats 800000 in
private lemma cutNormDiff_cauchy_of_summable
    (A : ℕ → Graphon α μ) (δ : ℕ → ℝ)
    (hδ_pos : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (h_bound : ∀ k, cutNormDiff (A (k + 1)) (A k) ≤ δ k) :
    ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n → cutNormDiff (A m) (A n) ≤ ε := by
  have h_telescope : ∀ n d, cutNormDiff (A (n + d)) (A n) ≤ ∑ k ∈ Finset.range d, δ (n + k) := by
    intro n d
    induction d with
    | zero => simp [cutNormDiff_self]
    | succ d ih =>
      have h1 : n + (d + 1) = (n + d) + 1 := by omega
      calc cutNormDiff (A (n + (d + 1))) (A n)
          = cutNormDiff (A ((n + d) + 1)) (A n) := by rw [h1]
        _ ≤ cutNormDiff (A ((n + d) + 1)) (A (n + d)) + cutNormDiff (A (n + d)) (A n) :=
            cutNormDiff_triangle _ _ _
        _ ≤ δ (n + d) + ∑ k ∈ Finset.range d, δ (n + k) := add_le_add (h_bound _) ih
        _ = ∑ k ∈ Finset.range d, δ (n + k) + δ (n + d) := by ring
        _ = ∑ k ∈ Finset.range (d + 1), δ (n + k) := (Finset.sum_range_succ _ _).symm
  have h_sum_le_tail : ∀ n d,
      ∑ k ∈ Finset.range d, δ (n + k) ≤ ∑' k, δ (n + k) := by
    intro n d
    have hδ_shift : Summable (fun k => δ (n + k)) :=
      hδ_sum.comp_injective (fun _ _ h => by omega)
    exact hδ_shift.sum_le_tsum (Finset.range d) (fun k _ => hδ_pos _)
  have h_tail : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∑' k, δ (n + k) ≤ ε := by
    intro ε hε
    have h_conv := hδ_sum.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at h_conv
    obtain ⟨N, hN⟩ := h_conv ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h_shift : ∑' k, δ (n + k) = ∑' k, δ k - ∑ k ∈ Finset.range n, δ k := by
      have h1 := ((summable_nat_add_iff n).mpr hδ_sum).hasSum
      rw [hasSum_nat_add_iff n] at h1
      have := h1.tsum_eq; simp only [add_comm] at this; linarith
    rw [h_shift]
    have h_le : ∑ k ∈ Finset.range n, δ k ≤ ∑' k, δ k :=
      hδ_sum.sum_le_tsum _ (fun k _ => hδ_pos k)
    have h_dist := hN n hn; rw [Real.dist_eq] at h_dist
    have h_nonpos : ∑ k ∈ Finset.range n, δ k - ∑' k, δ k ≤ 0 := by linarith
    rw [abs_of_nonpos h_nonpos] at h_dist; linarith
  intro ε hε
  obtain ⟨N, hN⟩ := h_tail ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [cutNormDiff_symm]
    have heq : n = m + (n - m) := by omega
    calc cutNormDiff (A n) (A m)
        = cutNormDiff (A (m + (n - m))) (A m) := by rw [← heq]
      _ ≤ ∑ k ∈ Finset.range (n - m), δ (m + k) := h_telescope m (n - m)
      _ ≤ ∑' k, δ (m + k) := h_sum_le_tail m (n - m)
      _ ≤ ε := hN m hm
  · have heq : m = n + (m - n) := by omega
    calc cutNormDiff (A m) (A n)
        = cutNormDiff (A (n + (m - n))) (A n) := by rw [← heq]
      _ ≤ ∑ k ∈ Finset.range (m - n), δ (n + k) := h_telescope n (m - n)
      _ ≤ ∑' k, δ (n + k) := h_sum_le_tail n (m - n)
      _ ≤ ε := hN n hn
open MeasurableSpace in
private theorem exists_subseq_all_rectAvg_converge
    (A : ℕ → Graphon α μ) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ (k : ℕ) (S : Set α) (_ : S ∈ countablePartition α k)
        (T : Set α) (_ : T ∈ countablePartition α k),
      ∃ (c : ℝ), c ∈ Set.Icc 0 1 ∧
        Tendsto (fun n => rectAverage (A (φ n)) S T) atTop (nhds c) := by
  haveI (k : ℕ) : Finite ↥(countablePartition α k) := finite_countablePartition α k
  let I := Σ k : ℕ, ↥(countablePartition α k) × ↥(countablePartition α k)
  let x : ℕ → (I → Set.Icc (0:ℝ) 1) := fun n i =>
    ⟨rectAverage (A n) ↑i.2.1 ↑i.2.2,
     rectAverage_mem_Icc _ _ _
       (measurableSet_countablePartition _ i.2.1.2)
       (measurableSet_countablePartition _ i.2.2.2)⟩
  obtain ⟨L, φ, hφ, hconv⟩ := CompactSpace.tendsto_subseq x
  refine ⟨φ, hφ, fun k S hS T hT => ?_⟩
  have h_coord := (tendsto_pi_nhds.mp hconv) (⟨k, ⟨S, hS⟩, ⟨T, hT⟩⟩ : I)
  exact ⟨↑(L ⟨k, ⟨S, hS⟩, ⟨T, hT⟩⟩), (L ⟨k, ⟨S, hS⟩, ⟨T, hT⟩⟩).2,
    (continuous_subtype_val.tendsto _).comp h_coord⟩
omit [StandardBorelSpace α] in
private lemma rectIntegralDiff_le_tail_tsum
    (A : ℕ → Graphon α μ) (δ : ℕ → ℝ)
    (hδ_pos : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (h_bound : ∀ k, cutNormDiff (A (k + 1)) (A k) ≤ δ k)
    {n m : ℕ} (hnm : n ≤ m) {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |rectIntegralDiff (A n) (A m) S T| ≤ ∑' k, δ (n + k) := by
  have h_fin : |rectIntegralDiff (A n) (A m) S T| ≤
      ∑ j ∈ Finset.range (m - n), δ (n + j) := by
    induction m with
    | zero =>
      simp [Nat.le_zero.mp hnm, rectIntegralDiff]
    | succ m ih =>
      by_cases h : n ≤ m
      · have h_tri := rectIntegralDiff_triangle (A n) (A m) (A (m + 1)) S T
        have h_step : |rectIntegralDiff (A m) (A (m + 1)) S T| ≤ δ m := by
          calc |rectIntegralDiff (A m) (A (m + 1)) S T|
              ≤ cutNormDiff (A m) (A (m + 1)) := abs_rectIntegralDiff_le _ _ hS hT
            _ = cutNormDiff (A (m + 1)) (A m) := cutNormDiff_symm _ _
            _ ≤ δ m := h_bound m
        have h_rng : m + 1 - n = (m - n) + 1 := by omega
        rw [h_rng, Finset.sum_range_succ]
        have h_idx : n + (m - n) = m := by omega
        rw [h_idx]
        calc |rectIntegralDiff (A n) (A (m + 1)) S T|
            ≤ |rectIntegralDiff (A n) (A m) S T| +
              |rectIntegralDiff (A m) (A (m + 1)) S T| := h_tri
          _ ≤ ∑ j ∈ Finset.range (m - n), δ (n + j) + δ m := add_le_add (ih h) h_step
      · push Not at h
        have heq : n = m + 1 := by omega
        subst heq
        simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, rectIntegralDiff, sub_self,
          integral_zero, abs_zero, le_refl]
  calc |rectIntegralDiff (A n) (A m) S T|
      ≤ ∑ j ∈ Finset.range (m - n), δ (n + j) := h_fin
    _ ≤ ∑' k, δ (n + k) := by
        apply Summable.sum_le_tsum
        · intro j _; exact hδ_pos (n + j)
        · exact hδ_sum.comp_injective (fun _ _ h => by omega)
omit [StandardBorelSpace α] in
private theorem setIntegral_tendsto_of_summable_cutNormDiff
    (A : ℕ → Graphon α μ) (δ : ℕ → ℝ)
    (hδ_pos : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (h_bound : ∀ k, cutNormDiff (A (k + 1)) (A k) ≤ δ k) :
    ∀ (E : Set (α × α)), MeasurableSet E →
      ∃ L, Tendsto (fun n => ∫ p in E, (A n).toAEEqFun p ∂(μ.prod μ)) atTop (nhds L) ∧
        0 ≤ L ∧ L ≤ (μ.prod μ E).toReal := by
  have hA_int : ∀ n, Integrable ((A n).toAEEqFun) (μ.prod μ) :=
    fun n => SymmKernel.graphon_integrable (A n)
  have hA_le1 : ∀ n, ∀ᵐ p ∂(μ.prod μ), (A n).toAEEqFun p ≤ 1 :=
    fun n => (A n).ae_le_one
  have h_int_nn : ∀ n E, 0 ≤ ∫ p in E, (A n).toAEEqFun p ∂(μ.prod μ) :=
    fun n E => setIntegral_nonneg_of_ae (A n).ae_nonneg
  have h_int_le : ∀ n (E : Set (α × α)), MeasurableSet E →
      ∫ p in E, (A n).toAEEqFun p ∂(μ.prod μ) ≤ (μ.prod μ E).toReal := by
    intro n E _
    calc ∫ p in E, (A n).toAEEqFun p ∂μ.prod μ
        ≤ ∫ _ in E, (1 : ℝ) ∂μ.prod μ := by
          apply setIntegral_mono_ae_restrict (hA_int n).integrableOn (integrable_const _)
          exact ae_restrict_of_ae (hA_le1 n)
      _ = (μ.prod μ E).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  have h_norm_le : ∀ n (E : Set (α × α)), MeasurableSet E →
      ‖∫ p in E, (A n).toAEEqFun p ∂(μ.prod μ)‖ ≤ (μ.prod μ E).toReal := by
    intro n E hE
    rw [Real.norm_eq_abs, abs_of_nonneg (h_int_nn n E)]
    exact h_int_le n E hE
  have h_rect_dist : ∀ n (S T : Set α), MeasurableSet S → MeasurableSet T →
      dist (∫ p in S ×ˢ T, (A n).toAEEqFun p ∂(μ.prod μ))
           (∫ p in S ×ˢ T, (A (n + 1)).toAEEqFun p ∂(μ.prod μ)) ≤ δ n := by
    intro n S T hS hT
    rw [Real.dist_eq]
    have hsub : ∫ p in S ×ˢ T, (A n).toAEEqFun p ∂μ.prod μ -
        ∫ p in S ×ˢ T, (A (n + 1)).toAEEqFun p ∂μ.prod μ =
        rectIntegralDiff (A n) (A (n + 1)) S T := by
      simp only [rectIntegralDiff]
      rw [integral_sub (hA_int n).integrableOn (hA_int (n + 1)).integrableOn]
    rw [hsub]
    calc |rectIntegralDiff (A n) (A (n + 1)) S T|
        ≤ cutNormDiff (A n) (A (n + 1)) := abs_rectIntegralDiff_le _ _ hS hT
      _ = cutNormDiff (A (n + 1)) (A n) := cutNormDiff_symm _ _
      _ ≤ δ n := h_bound n
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
  · exact ⟨0, by simp, le_refl _, by simp⟩
  · rintro _ ⟨S, hS, T, hT, rfl⟩
    have h_cauchy : CauchySeq (fun n => ∫ p in S ×ˢ T, (A n).toAEEqFun p ∂(μ.prod μ)) :=
      cauchySeq_of_dist_le_of_summable δ (fun n => h_rect_dist n S T hS hT) hδ_sum
    refine ⟨_, h_cauchy.tendsto_limUnder, ?_, ?_⟩
    · exact ge_of_tendsto' h_cauchy.tendsto_limUnder (fun n => h_int_nn n (S ×ˢ T))
    · exact le_of_tendsto' h_cauchy.tendsto_limUnder (fun n => h_int_le n (S ×ˢ T) (hS.prod hT))
  · intro E hE ⟨L_E, hL_E, _, _⟩
    have h_univ_cauchy : CauchySeq (fun n => ∫ p, (A n).toAEEqFun p ∂(μ.prod μ)) := by
      apply cauchySeq_of_dist_le_of_summable δ _ hδ_sum
      intro n
      have := h_rect_dist n univ univ MeasurableSet.univ MeasurableSet.univ
      simp only [univ_prod_univ, setIntegral_univ] at this
      exact this
    have hL_all := h_univ_cauchy.tendsto_limUnder
    have h_compl : ∀ n, ∫ p in Eᶜ, (A n).toAEEqFun p ∂(μ.prod μ) =
        ∫ p, (A n).toAEEqFun p ∂(μ.prod μ) -
        ∫ p in E, (A n).toAEEqFun p ∂(μ.prod μ) := by
      intro n; have := integral_add_compl hE (hA_int n); linarith
    set L_all := limUnder atTop (fun n => ∫ p, (A n).toAEEqFun p ∂(μ.prod μ))
    refine ⟨L_all - L_E, ?_, ?_, ?_⟩
    · exact (tendsto_congr h_compl).mpr (hL_all.sub hL_E)
    · exact ge_of_tendsto' ((tendsto_congr h_compl).mpr (hL_all.sub hL_E))
        (fun n => h_int_nn n Eᶜ)
    · exact le_of_tendsto' ((tendsto_congr h_compl).mpr (hL_all.sub hL_E))
        (fun n => h_int_le n Eᶜ hE.compl)
  · intro f h_disj hf_meas ih
    choose L_i hL_i hL_i_nn hL_i_le using fun i => ih i
    have h_summable_bound : Summable (fun i => (μ.prod μ (f i)).toReal) := by
      have h_ne_top : ∀ i, μ.prod μ (f i) ≠ ⊤ :=
        fun i => ne_top_of_le_ne_top (measure_ne_top _ _) le_rfl
      have h_tsum_ne_top : ∑' i, μ.prod μ (f i) ≠ ⊤ := by
        rw [show ∑' i, μ.prod μ (f i) = μ.prod μ (⋃ i, f i) from
          (measure_iUnion h_disj (fun i => hf_meas i)).symm]
        exact ne_top_of_le_ne_top (measure_ne_top _ _) le_rfl
      exact ENNReal.summable_toReal h_tsum_ne_top
    have h_summable_L : Summable L_i :=
      Summable.of_nonneg_of_le hL_i_nn hL_i_le h_summable_bound
    have h_sum : ∀ n, ∫ p in ⋃ i, f i, (A n).toAEEqFun p ∂(μ.prod μ) =
        ∑' i, ∫ p in f i, (A n).toAEEqFun p ∂(μ.prod μ) :=
      fun n => integral_iUnion (fun i => hf_meas i) h_disj (hA_int n).integrableOn
    have h_tsum_tendsto : Tendsto (fun n => ∑' i, ∫ p in f i, (A n).toAEEqFun p ∂(μ.prod μ))
        atTop (nhds (∑' i, L_i i)) := by
      exact tendsto_tsum_of_dominated_convergence h_summable_bound
        (fun i => hL_i i) (Filter.Eventually.of_forall
          (fun n i => h_norm_le n (f i) (hf_meas i)))
    refine ⟨∑' i, L_i i, ?_, ?_, ?_⟩
    · exact (tendsto_congr h_sum).mpr h_tsum_tendsto
    · have : 0 ≤ ∑' i, L_i i := by
        simpa using h_summable_L.sum_le_tsum (∅ : Finset ℕ) (fun k _ => hL_i_nn k)
      exact this
    · have h_ne_top : ∀ i, μ.prod μ (f i) ≠ ⊤ :=
        fun i => ne_top_of_le_ne_top (measure_ne_top _ _) le_rfl
      calc ∑' i, L_i i
          ≤ ∑' i, (μ.prod μ (f i)).toReal :=
            h_summable_L.tsum_le_tsum (fun i => hL_i_le i) h_summable_bound
        _ = (μ.prod μ (⋃ i, f i)).toReal := by
            rw [measure_iUnion h_disj (fun i => hf_meas i)]
            exact (ENNReal.tsum_toReal_eq h_ne_top).symm
omit [StandardBorelSpace α] in
private theorem exists_limit_measure_of_summable
    (A : ℕ → Graphon α μ) (δ : ℕ → ℝ)
    (hδ_pos : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (h_bound : ∀ k, cutNormDiff (A (k + 1)) (A k) ≤ δ k) :
    ∃ ν : Measure (α × α), ν ≤ μ.prod μ ∧
      (∀ (S T : Set α), MeasurableSet S → MeasurableSet T → ν (S ×ˢ T) = ν (T ×ˢ S)) ∧
      (∀ (S T : Set α), MeasurableSet S → MeasurableSet T →
        ∀ n, |(∫ p in S ×ˢ T, (A n).toAEEqFun p ∂(μ.prod μ)) -
              (ν (S ×ˢ T)).toReal| ≤ ∑' k, δ (n + k)) := by
  have h_conv := setIntegral_tendsto_of_summable_cutNormDiff A δ hδ_pos hδ_sum h_bound
  choose c hc hc_nn hc_le using fun E hE => h_conv E hE
  have hA_int : ∀ n, Integrable ((A n).toAEEqFun) (μ.prod μ) :=
    fun n => SymmKernel.graphon_integrable (A n)
  have h_norm_le : ∀ n (E : Set (α × α)), MeasurableSet E →
      ‖∫ p in E, (A n).toAEEqFun p ∂(μ.prod μ)‖ ≤ (μ.prod μ E).toReal := by
    intro n E _
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg_of_ae (A n).ae_nonneg)]
    calc ∫ p in E, (A n).toAEEqFun p ∂μ.prod μ
        ≤ ∫ _ in E, (1 : ℝ) ∂μ.prod μ := by
          apply setIntegral_mono_ae_restrict (hA_int n).integrableOn (integrable_const _)
          exact ae_restrict_of_ae (A n).ae_le_one
      _ = (μ.prod μ E).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  have hc_empty : c ∅ MeasurableSet.empty = 0 := by
    have : Tendsto (fun n => ∫ p in (∅ : Set (α × α)), (A n).toAEEqFun p ∂(μ.prod μ))
        atTop (nhds (c ∅ MeasurableSet.empty)) := hc ∅ MeasurableSet.empty
    simp only [setIntegral_empty] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hc_additive : ∀ ⦃f : ℕ → Set (α × α)⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) →
      c (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, c (f i) (hf i) := by
    intro f hf h_disj
    have h_union_tendsto := hc (⋃ i, f i) (MeasurableSet.iUnion hf)
    have h_i_tendsto : ∀ i, Tendsto (fun n => ∫ p in f i, (A n).toAEEqFun p ∂(μ.prod μ))
        atTop (nhds (c (f i) (hf i))) := fun i => hc (f i) (hf i)
    have h_ne_top : ∀ i, μ.prod μ (f i) ≠ ⊤ :=
      fun i => ne_top_of_le_ne_top (measure_ne_top _ _) le_rfl
    have h_summable_bound : Summable (fun i => (μ.prod μ (f i)).toReal) := by
      have : ∑' i, μ.prod μ (f i) ≠ ⊤ := by
        rw [show ∑' i, μ.prod μ (f i) = μ.prod μ (⋃ i, f i) from
          (measure_iUnion h_disj hf).symm]
        exact ne_top_of_le_ne_top (measure_ne_top _ _) le_rfl
      exact ENNReal.summable_toReal this
    have h_summable_c : Summable (fun i => c (f i) (hf i)) :=
      Summable.of_nonneg_of_le (fun i => hc_nn (f i) (hf i))
        (fun i => hc_le (f i) (hf i)) h_summable_bound
    have h_split : ∀ n, ∫ p in ⋃ i, f i, (A n).toAEEqFun p ∂(μ.prod μ) =
        ∑' i, ∫ p in f i, (A n).toAEEqFun p ∂(μ.prod μ) :=
      fun n => integral_iUnion hf h_disj (hA_int n).integrableOn
    have h_tsum_tendsto : Tendsto (fun n => ∑' i, ∫ p in f i, (A n).toAEEqFun p ∂(μ.prod μ))
        atTop (nhds (∑' i, c (f i) (hf i))) :=
      tendsto_tsum_of_dominated_convergence h_summable_bound
        h_i_tendsto (Filter.Eventually.of_forall (fun n i => h_norm_le n (f i) (hf i)))
    exact tendsto_nhds_unique h_union_tendsto ((tendsto_congr h_split).mpr h_tsum_tendsto)
  set ν := Measure.ofMeasurable (fun s hs => ENNReal.ofReal (c s hs))
    (by simp [hc_empty])
    (by
      intro f hf h_disj
      rw [hc_additive hf h_disj]
      exact ENNReal.ofReal_tsum_of_nonneg (fun i => hc_nn (f i) (hf i))
        (Summable.of_nonneg_of_le (fun i => hc_nn (f i) (hf i))
          (fun i => hc_le (f i) (hf i))
          (ENNReal.summable_toReal (by
            rw [show ∑' i, μ.prod μ (f i) = μ.prod μ (⋃ i, f i) from
              (measure_iUnion h_disj hf).symm]
            exact ne_top_of_le_ne_top (measure_ne_top _ _) le_rfl))))
    with hν_def
  refine ⟨ν, ?_, ?_, ?_⟩
  · exact Measure.le_iff.mpr fun E hE => by
      rw [hν_def, Measure.ofMeasurable_apply E hE]
      calc ENNReal.ofReal (c E hE)
          ≤ ENNReal.ofReal (μ.prod μ E).toReal :=
            ENNReal.ofReal_le_ofReal (hc_le E hE)
        _ = μ.prod μ E :=
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top (measure_ne_top _ _) le_rfl)
  · intro S T hS hT
    rw [hν_def, Measure.ofMeasurable_apply _ (hS.prod hT),
        Measure.ofMeasurable_apply _ (hT.prod hS)]
    congr 1
    have h_seq_eq : ∀ n, ∫ p in S ×ˢ T, (A n).toAEEqFun p ∂(μ.prod μ) =
        ∫ p in T ×ˢ S, (A n).toAEEqFun p ∂(μ.prod μ) :=
      fun n => SymmKernel.rectIntegral_symm (A n).toSymmKernel hS hT
    exact tendsto_nhds_unique (hc (S ×ˢ T) (hS.prod hT))
      ((tendsto_congr h_seq_eq).mpr (hc (T ×ˢ S) (hT.prod hS)))
  · intro S T hS hT n
    rw [hν_def, Measure.ofMeasurable_apply _ (hS.prod hT)]
    rw [ENNReal.toReal_ofReal (hc_nn (S ×ˢ T) (hS.prod hT))]
    rw [show |_ - _| = dist _ _ from (Real.dist_eq _ _).symm]
    apply dist_le_tsum_of_dist_le_of_tendsto δ _ hδ_sum (hc (S ×ˢ T) (hS.prod hT))
    intro k
    rw [Real.dist_eq]
    have hsub : ∫ p in S ×ˢ T, (A k).toAEEqFun p ∂μ.prod μ -
        ∫ p in S ×ˢ T, (A (k + 1)).toAEEqFun p ∂μ.prod μ =
        rectIntegralDiff (A k) (A (k + 1)) S T := by
      simp only [rectIntegralDiff]
      rw [integral_sub (hA_int k).integrableOn (hA_int (k + 1)).integrableOn]
    rw [hsub]
    calc |rectIntegralDiff (A k) (A (k + 1)) S T|
        ≤ cutNormDiff (A k) (A (k + 1)) := abs_rectIntegralDiff_le _ _ hS hT
      _ = cutNormDiff (A (k + 1)) (A k) := cutNormDiff_symm _ _
      _ ≤ δ k := h_bound k
omit [StandardBorelSpace α] in
private theorem exists_graphon_of_bounded_measure
    (ν : Measure (α × α)) (hν : ν ≤ μ.prod μ)
    (h_symm : ∀ (S T : Set α), MeasurableSet S → MeasurableSet T →
      ν (S ×ˢ T) = ν (T ×ˢ S)) :
    ∃ L : Graphon α μ, ∀ (S T : Set α), MeasurableSet S → MeasurableSet T →
      ∫ p in S ×ˢ T, L.toAEEqFun p ∂(μ.prod μ) = (ν (S ×ˢ T)).toReal := by
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le (μ.prod μ) hν
  have hν_ac : ν ≪ μ.prod μ := Measure.absolutelyContinuous_of_le hν
  set L₀ := ν.rnDeriv (μ.prod μ) with hL₀_def
  have hL₀_meas : Measurable L₀ := Measure.measurable_rnDeriv ν (μ.prod μ)
  have hL₀_le_one : L₀ ≤ᵐ[μ.prod μ] 1 := Measure.rnDeriv_le_one_of_le hν
  set L_fun : α × α → ℝ := fun p => (L₀ p).toReal with hL_fun_def
  have hL_meas : Measurable L_fun := hL₀_meas.ennreal_toReal
  have hL_mem_Icc : ∀ᵐ p ∂(μ.prod μ), L_fun p ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hL₀_le_one] with p hp
    simp only [Set.mem_Icc, L_fun, Pi.one_apply] at hp ⊢
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.one_ne_top hp).trans_eq ENNReal.toReal_one⟩
  have hν_swap : ν.map Prod.swap = ν := by
    haveI : IsFiniteMeasure (ν.map Prod.swap) := by
      constructor
      rw [Measure.map_apply measurable_swap MeasurableSet.univ]
      exact measure_lt_top ν _
    exact Measure.ext_prod (fun {S} {T} hS hT => by
      rw [Measure.map_apply measurable_swap (hS.prod hT),
        Set.preimage_swap_prod, h_symm T S hT hS])
  have hL₀_symm : ∀ᵐ p ∂(μ.prod μ), L₀ p.swap = L₀ p := by
    have h_swap_prod : Measure.map Prod.swap (μ.prod μ) = μ.prod μ := Measure.prod_swap
    have h_emb := MeasurableEquiv.prodComm.measurableEmbedding.rnDeriv_map ν (μ.prod μ)
    have h_eq : ⇑(MeasurableEquiv.prodComm : α × α ≃ᵐ α × α) = Prod.swap := rfl
    rw [h_eq, hν_swap, h_swap_prod] at h_emb
    exact h_emb
  have hL_symm : ∀ᵐ p ∂(μ.prod μ), L_fun p.swap = L_fun p := by
    filter_upwards [hL₀_symm] with p hp
    simp only [L_fun, hp]
  set L_ae : (α × α) →ₘ[μ.prod μ] ℝ :=
    AEEqFun.mk L_fun hL_meas.aestronglyMeasurable with hL_ae_def
  have hL_coeFn := AEEqFun.coeFn_mk L_fun
    (μ := μ.prod μ) hL_meas.aestronglyMeasurable
  refine ⟨{
    toSymmKernel := {
      toAEEqFun := L_ae
      symm' := by
        have hL_swap := ae_prod_swap hL_coeFn
        filter_upwards [hL_coeFn, hL_swap, hL_symm] with p hp hp_swap hp_sym
        rw [hp_swap, hp, hp_sym]
    }
    ae_mem_Icc := by
      filter_upwards [hL_coeFn, hL_mem_Icc] with p hp h_Icc
      rw [hp]; exact h_Icc
  }, fun S T hS hT => ?_⟩
  have h_eq : ∫ p in S ×ˢ T, L_ae p ∂(μ.prod μ) = ∫ p in S ×ˢ T, L_fun p ∂(μ.prod μ) := by
    apply setIntegral_congr_ae (hS.prod hT)
    filter_upwards [hL_coeFn] with p hp _; exact hp
  rw [h_eq]
  rw [show L_fun = fun p => (ν.rnDeriv (μ.prod μ) p).toReal from rfl]
  rw [Measure.setIntegral_toReal_rnDeriv' hν_ac (hS.prod hT), Measure.real]
private theorem exists_graphon_of_summable_cutNormDiff
    (A : ℕ → Graphon α μ) (δ : ℕ → ℝ)
    (hδ_pos : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (h_bound : ∀ k, cutNormDiff (A (k + 1)) (A k) ≤ δ k) :
    ∃ L : Graphon α μ, ∀ (S T : Set α), MeasurableSet S → MeasurableSet T →
      ∀ n, |rectIntegralDiff (A n) L S T| ≤ ∑' k, δ (n + k) := by
  obtain ⟨ν, hν_le, hν_symm, hν_rect⟩ :=
    exists_limit_measure_of_summable A δ hδ_pos hδ_sum h_bound
  obtain ⟨L, hL⟩ := exists_graphon_of_bounded_measure ν hν_le hν_symm
  refine ⟨L, fun S T hS hT n => ?_⟩
  rw [rectIntegralDiff_eq, SymmKernel.rectIntegral, SymmKernel.rectIntegral, hL S T hS hT]
  exact hν_rect S T hS hT n
private theorem exists_graphon_with_limiting_rect_integrals
    (A : ℕ → Graphon α μ) (δ : ℕ → ℝ)
    (hδ_pos : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (h_bound : ∀ k, cutNormDiff (A (k + 1)) (A k) ≤ δ k) :
    ∃ L : Graphon α μ, ∀ n (S T : Set α), MeasurableSet S → MeasurableSet T →
      |rectIntegralDiff (A n) L S T| ≤ ∑' k, δ (n + k) := by
  obtain ⟨L, hL⟩ := exists_graphon_of_summable_cutNormDiff A δ hδ_pos hδ_sum h_bound
  exact ⟨L, fun n S T hS hT => hL S T hS hT n⟩
theorem exists_cutNormDiff_limit_of_summable
    (A : ℕ → Graphon α μ) (δ : ℕ → ℝ)
    (hδ_pos : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (h_bound : ∀ k, cutNormDiff (A (k + 1)) (A k) ≤ δ k) :
    ∃ L : Graphon α μ, ∀ ε > 0, ∃ N, ∀ n ≥ N, cutNormDiff (A n) L < ε := by
  obtain ⟨L, hL⟩ := exists_graphon_with_limiting_rect_integrals A δ hδ_pos hδ_sum h_bound
  refine ⟨L, fun ε hε => ?_⟩
  have h_cn : ∀ n, cutNormDiff (A n) L ≤ ∑' k, δ (n + k) := by
    intro n
    have hδ_shift : Summable (fun k => δ (n + k)) :=
      hδ_sum.comp_injective (fun _ _ h => by omega)
    have h_tail_nn : 0 ≤ ∑' k, δ (n + k) := by
      simpa using hδ_shift.sum_le_tsum (∅ : Finset ℕ) (fun k _ => hδ_pos (n + k))
    unfold cutNormDiff
    apply Real.iSup_le _ h_tail_nn; intro S
    apply Real.iSup_le _ h_tail_nn; intro hS
    apply Real.iSup_le _ h_tail_nn; intro T
    apply Real.iSup_le _ h_tail_nn; intro hT
    exact hL n S T hS hT
  have h_tail : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∑' k, δ (n + k) < ε' := by
    intro ε' hε'
    have h_conv := hδ_sum.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at h_conv
    obtain ⟨N, hN⟩ := h_conv ε' hε'
    refine ⟨N, fun n hn => ?_⟩
    have h_shift : ∑' k, δ (n + k) = ∑' k, δ k - ∑ k ∈ Finset.range n, δ k := by
      have h1 := ((summable_nat_add_iff n).mpr hδ_sum).hasSum
      rw [hasSum_nat_add_iff n] at h1
      have := h1.tsum_eq; simp only [add_comm] at this; linarith
    rw [h_shift]
    have h_le : ∑ k ∈ Finset.range n, δ k ≤ ∑' k, δ k :=
      hδ_sum.sum_le_tsum _ (fun k _ => hδ_pos k)
    have h_dist := hN n hn; rw [Real.dist_eq] at h_dist
    have h_nonpos : ∑ k ∈ Finset.range n, δ k - ∑' k, δ k ≤ 0 := by linarith
    rw [abs_of_nonpos h_nonpos] at h_dist; linarith
  obtain ⟨N, hN⟩ := h_tail ε hε
  exact ⟨N, fun n hn => lt_of_le_of_lt (h_cn n) (hN n hn)⟩
private theorem exists_cutNormDiff_limit_of_cutDistance_rapid [NullSingletonClass μ]
    (V : ℕ → Graphon α μ)
    (h_rapid : ∀ k : ℕ, cutDistance (V (k + 1)) (V k) ≤ 1 / 2 ^ k + 1 / 3 ^ k) :
    ∃ (L : Graphon α μ) (f : (k : ℕ) → (α → α)) (hf : ∀ k, MeasurePreserving (f k) μ μ),
      ∀ ε > 0, ∃ N, ∀ n ≥ N, cutNormDiff (pullback (V n) (f n) (hf n)) L < ε := by
  obtain ⟨f_equiv, hf_equiv, δ, hδ_sum, hδ_pos, h_cauchy⟩ :=
    exists_cutNormDiff_cauchy_realignment V h_rapid
  let A : ℕ → Graphon α μ := fun k => pullback (V k) (f_equiv k) (hf_equiv k)
  obtain ⟨L, hL⟩ := exists_cutNormDiff_limit_of_summable A δ hδ_pos hδ_sum h_cauchy
  exact ⟨L, fun k => ↑(f_equiv k), fun k => hf_equiv k, hL⟩
private theorem exists_aligned_cutNormDiff_limit [NullSingletonClass μ]
    (W : ℕ → Graphon α μ)
    (h_rapid : ∀ k : ℕ, cutDistance (W (k + 1)) (W k) ≤ 1 / 2 ^ k) :
    ∃ (V : Graphon α μ) (e : (k : ℕ) → (α → α)) (he : ∀ k, MeasurePreserving (e k) μ μ),
      ∀ ε > 0, ∃ N, ∀ n ≥ N, cutNormDiff (pullback (W n) (e n) (he n)) V < ε := by
  have h_step : ∀ (k : ℕ) (e_k : α → α) (he_k : MeasurePreserving e_k μ μ),
      ∃ (e_next : α → α) (he_next : MeasurePreserving e_next μ μ),
        cutDistance (pullback (W (k + 1)) e_next he_next)
                    (pullback (W k) e_k he_k) ≤ 1 / 2 ^ k + 1 / 3 ^ k := by
    intro k e_k he_k
    have h3k_pos : (0 : ℝ) < 1 / 3 ^ k := by positivity
    obtain ⟨φ_k, ψ_k, hφ_k, hψ_k, h_opt⟩ := cutDistance_lt_add_of_pos (W k) (W (k + 1)) h3k_pos
    obtain ⟨χ₁, χ₂, hχ₁, hχ₂, h_align⟩ :=
      MeasurePreserving.exists_common_coupling_maps e_k he_k φ_k hφ_k
    refine ⟨ψ_k ∘ χ₂, hψ_k.comp hχ₂, ?_⟩
    have hψχ₂ : MeasurePreserving (ψ_k ∘ χ₂) μ μ := hψ_k.comp hχ₂
    have hφχ₂ : MeasurePreserving (φ_k ∘ χ₂) μ μ := hφ_k.comp hχ₂
    have heχ₁ : MeasurePreserving (e_k ∘ χ₁) μ μ := he_k.comp hχ₁
    have h_align_pb : pullback (W k) (e_k ∘ χ₁) heχ₁ = pullback (W k) (φ_k ∘ χ₂) hφχ₂ := by
      apply Graphon.ext; apply SymmKernel.ext; apply AEEqFun.ext
      have h1 := pullback_ae (W k) (e_k ∘ ↑χ₁) heχ₁
      have h2 := pullback_ae (W k) (φ_k ∘ ↑χ₂) hφχ₂
      have h_prod_ae : ∀ᵐ p ∂(μ.prod μ),
          (e_k (χ₁ p.1), e_k (χ₁ p.2)) = (φ_k (χ₂ p.1), φ_k (χ₂ p.2)) := by
        have h_fst : ∀ᵐ p ∂(μ.prod μ), e_k (χ₁ p.1) = φ_k (χ₂ p.1) :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h_align
        have h_snd : ∀ᵐ p ∂(μ.prod μ), e_k (χ₁ p.2) = φ_k (χ₂ p.2) :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h_align
        filter_upwards [h_fst, h_snd] with p hp1 hp2
        exact Prod.ext hp1 hp2
      filter_upwards [h1, h2, h_prod_ae] with p hp1 hp2 hp_eq
      rw [hp1, hp2]; simp only [Function.comp_apply] at hp_eq ⊢; rw [hp_eq]
    have h_inv : cutNormDiff (pullback (W (k + 1)) (ψ_k ∘ χ₂) hψχ₂)
        (pullback (W k) (φ_k ∘ χ₂) hφχ₂) ≤
        cutNormDiff (pullback (W (k + 1)) ψ_k hψ_k) (pullback (W k) φ_k hφ_k) := by
      rw [show pullback (W (k + 1)) (ψ_k ∘ χ₂) hψχ₂ =
            pullback (pullback (W (k + 1)) ψ_k hψ_k) χ₂ hχ₂ from
            (pullback_pullback (W (k + 1)) ψ_k hψ_k χ₂ hχ₂).symm,
        show pullback (W k) (φ_k ∘ χ₂) hφχ₂ =
            pullback (pullback (W k) φ_k hφ_k) χ₂ hχ₂ from
            (pullback_pullback (W k) φ_k hφ_k χ₂ hχ₂).symm]
      exact cutNormDiff_pullback_le _ _ χ₂ hχ₂
    calc cutDistance (pullback (W (k + 1)) (ψ_k ∘ χ₂) hψχ₂)
            (pullback (W k) e_k he_k)
        ≤ cutNormDiff
            (pullback (pullback (W (k + 1)) (ψ_k ∘ χ₂) hψχ₂) id (MeasurePreserving.id μ))
            (pullback (pullback (W k) e_k he_k) χ₁ hχ₁) := by
          unfold cutDistance
          apply csInf_le
          · use 0; intro d ⟨φ, ψ, hφ, hψ, hd⟩; rw [hd]; exact cutNormDiff_nonneg _ _
          · exact ⟨id, χ₁, MeasurePreserving.id μ, hχ₁, rfl⟩
      _ = cutNormDiff (pullback (W (k + 1)) (ψ_k ∘ χ₂) hψχ₂)
            (pullback (W k) (e_k ∘ χ₁) heχ₁) := by
          rw [pullback_id, pullback_pullback (W k) e_k he_k χ₁ hχ₁]
      _ = cutNormDiff (pullback (W (k + 1)) (ψ_k ∘ χ₂) hψχ₂)
            (pullback (W k) (φ_k ∘ χ₂) hφχ₂) := by
          rw [h_align_pb]
      _ ≤ cutNormDiff (pullback (W (k + 1)) ψ_k hψ_k)
            (pullback (W k) φ_k hφ_k) := h_inv
      _ ≤ cutDistance (W k) (W (k + 1)) + 1 / 3 ^ k := le_of_lt (by
          rw [cutNormDiff_symm]; exact h_opt)
      _ ≤ 1 / 2 ^ k + 1 / 3 ^ k := by
          have h_cd_sym : cutDistance (W k) (W (k + 1)) = cutDistance (W (k + 1)) (W k) :=
            cutDistance_symm (W k) (W (k + 1))
          linarith [h_rapid k]
  choose e_next he_next h_bound using h_step
  let build : ℕ → PSigma (fun e : α → α => MeasurePreserving e μ μ) :=
    Nat.rec ⟨id, MeasurePreserving.id μ⟩
      (fun k prev => ⟨e_next k prev.1 prev.2, he_next k prev.1 prev.2⟩)
  let e : (k : ℕ) → (α → α) := fun k => (build k).1
  let he : ∀ k, MeasurePreserving (e k) μ μ := fun k => (build k).2
  have h_chain : ∀ k, cutDistance (pullback (W (k + 1)) (e (k + 1)) (he (k + 1)))
      (pullback (W k) (e k) (he k)) ≤ 1 / 2 ^ k + 1 / 3 ^ k := by
    intro k
    exact h_bound k (build k).1 (build k).2
  let V_seq : ℕ → Graphon α μ := fun k => pullback (W k) (e k) (he k)
  obtain ⟨L, f, hf, hconv⟩ := exists_cutNormDiff_limit_of_cutDistance_rapid V_seq h_chain
  refine ⟨L, fun k => e k ∘ f k, fun k => (he k).comp (hf k), fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hconv ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h_comp : pullback (W n) (e n ∘ f n) ((he n).comp (hf n)) =
      pullback (V_seq n) (f n) (hf n) :=
    (pullback_pullback (W n) (e n) (he n) (f n) (hf n)).symm
  rw [h_comp]
  exact hN n hn
private theorem exists_limit_of_rapid_convergence [NullSingletonClass μ] (W : ℕ → Graphon α μ)
    (h_rapid : ∀ k : ℕ, cutDistance (W (k + 1)) (W k) ≤ 1 / 2 ^ k) :
    ∃ V : Graphon α μ, ∀ ε > 0, ∃ N, ∀ n ≥ N, cutDistance (W n) V < ε := by
  obtain ⟨V, e, he, hconv⟩ := exists_aligned_cutNormDiff_limit W h_rapid
  refine ⟨V, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hconv ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h_le : cutDistance (W n) V ≤ cutNormDiff (pullback (W n) (e n) (he n)) V := by
    calc cutDistance (W n) V
        ≤ cutNormDiff (pullback (W n) (e n) (he n))
            (pullback V id (MeasurePreserving.id μ)) := by
          unfold cutDistance
          apply csInf_le
          · use 0; intro d ⟨φ, ψ, hφ, hψ, hd⟩; rw [hd]; exact cutNormDiff_nonneg _ _
          · exact ⟨e n, id, he n, MeasurePreserving.id μ, rfl⟩
      _ = cutNormDiff (pullback (W n) (e n) (he n)) V := by rw [pullback_id]
  linarith [hN n hn]
theorem complete [NullSingletonClass μ] (W : ℕ → Graphon α μ) (hW : IsCauchy W) :
    ∃ V : Graphon α μ, ∀ ε > 0, ∃ N, ∀ n ≥ N, cutDistance (W n) V < ε := by
  have h_subseq : ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ k : ℕ, cutDistance (W (φ (k + 1))) (W (φ k)) ≤ 1 / 2 ^ k := by
    have h_N : ∀ k : ℕ, ∃ N : ℕ, ∀ m n, m ≥ N → n ≥ N →
        cutDistance (W m) (W n) < 1 / 2 ^ k := by
      intro k
      exact hW (1 / 2 ^ k) (by positivity)
    choose N hN using h_N
    let φ : ℕ → ℕ := fun k => Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1))) k
    refine ⟨φ, ?_, ?_⟩
    ·
      intro a b hab
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases h : a = b
        · subst h
          show φ a < max (φ a + 1) (N (a + 1))
          omega
        · calc φ a < φ b := ih (by omega)
            _ ≤ max (φ b + 1) (N (b + 1)) - 1 + 1 := by omega
            _ ≤ max (φ b + 1) (N (b + 1)) := by omega
    ·
      intro k
      have hφk_ge : φ k ≥ N k := by
        induction k with
        | zero => show N 0 ≥ N 0; omega
        | succ k ih =>
          show max (φ k + 1) (N (k + 1)) ≥ N (k + 1)
          omega
      have hφsk_ge : φ (k + 1) ≥ N k := by
        have h1 : φ (k + 1) ≥ φ k + 1 := by
          show max (φ k + 1) (N (k + 1)) ≥ φ k + 1; omega
        omega
      exact le_of_lt (hN k (φ (k + 1)) (φ k) hφsk_ge hφk_ge)
  obtain ⟨φ, hφ_mono, hφ_rapid⟩ := h_subseq
  obtain ⟨V, hV⟩ := exists_limit_of_rapid_convergence (W ∘ φ) (by
    intro k; simp only [Function.comp_apply]; exact hφ_rapid k)
  refine ⟨V, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hW (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hV (ε / 2) (by linarith)
  have hφ_ge : ∀ k, φ k ≥ k := StrictMono.id_le hφ_mono
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  set k := max N₁ N₂
  have hk_ge_N₂ : k ≥ N₂ := le_max_right N₁ N₂
  have hφk_ge_N₁ : φ k ≥ N₁ := le_trans (le_max_left N₁ N₂) (hφ_ge k)
  have hn_ge_N₁ : n ≥ N₁ := le_trans (le_max_left N₁ N₂) hn
  calc cutDistance (W n) V
      ≤ cutDistance (W n) (W (φ k)) + cutDistance (W (φ k)) V :=
        cutDistance_triangle (W n) (W (φ k)) V
    _ < ε / 2 + ε / 2 := by
        have h1 : cutDistance (W n) (W (φ k)) < ε / 2 :=
          hN₁ n (φ k) hn_ge_N₁ hφk_ge_N₁
        have h2 : cutDistance (W (φ k)) V < ε / 2 := by
          have := hN₂ k hk_ge_N₂
          simp only [Function.comp_apply] at this
          exact this
        exact add_lt_add h1 h2
    _ = ε := by ring
end Completeness
section Compactness
variable [IsProbabilityMeasure μ] [StandardBorelSpace α]
theorem compact [NullSingletonClass μ] :
    ∀ (W : ℕ → Graphon α μ), ∃ (V : Graphon α μ) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ n ≥ N, cutDistance (W (φ n)) V < ε := by
  intro W
  have h_nets : ∀ k : ℕ, ∃ (V_k : Graphon α μ) (I_k : Set ℕ),
      Set.Infinite I_k ∧ ∀ n ∈ I_k, cutDistance (W n) V_k ≤ 1 / (k + 1 : ℝ) := by
    intro k
    have hk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    obtain ⟨S, hS⟩ := totallyBounded (μ := μ) (1 / (k + 1 : ℝ)) hk
    have h_map : ∀ n : ℕ, ∃ V ∈ S, cutDistance (W n) V ≤ 1 / (k + 1 : ℝ) :=
      fun n => hS (W n)
    choose f hf_mem hf_dist using h_map
    let f' : ℕ → ↑(S : Set (Graphon α μ)) := fun n => ⟨f n, hf_mem n⟩
    have : Finite ↑(S : Set (Graphon α μ)) := S.finite_toSet.to_subtype
    obtain ⟨⟨V, _⟩, hV_inf⟩ := Finite.exists_infinite_fiber f'
    refine ⟨V, f ⁻¹' {V}, ?_, fun n hn => ?_⟩
    ·
      have : f ⁻¹' {V} = f' ⁻¹' {⟨V, ‹_›⟩} := by ext; simp [f', Subtype.ext_iff]
      rw [this]; exact Set.infinite_coe_iff.mp hV_inf
    · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
      rw [← hn]; exact hf_dist n
  choose V_k I_k hI_inf hI_close using h_nets
  suffices h_cauchy : ∃ (φ : ℕ → ℕ), StrictMono φ ∧ IsCauchy (W ∘ φ) by
    obtain ⟨φ, hφ_mono, hφ_cauchy⟩ := h_cauchy
    obtain ⟨V, hV⟩ := complete (W ∘ φ) hφ_cauchy
    exact ⟨V, φ, hφ_mono, hV⟩
  have h_nested : ∃ (J : ℕ → Set ℕ) (C : ℕ → Graphon α μ),
      (∀ k, Set.Infinite (J k)) ∧
      (∀ k, J (k + 1) ⊆ J k) ∧
      (∀ k n, n ∈ J k → cutDistance (W n) (C k) ≤ 1 / (k + 1 : ℝ)) := by
    have h_refine : ∀ (A : Set ℕ), A.Infinite → ∀ k : ℕ,
        ∃ (B : Set ℕ) (V : Graphon α μ), B ⊆ A ∧ B.Infinite ∧
          ∀ n ∈ B, cutDistance (W n) V ≤ 1 / (↑k + 1 : ℝ) := by
      intro A hA k
      obtain ⟨S, hS⟩ := totallyBounded (μ := μ) _ (show (0 : ℝ) < 1 / (↑k + 1) by positivity)
      choose g hg_mem hg_dist using fun n => hS (W n)
      let g' : ↑A → ↑(S : Set (Graphon α μ)) := fun ⟨n, _⟩ => ⟨g n, hg_mem n⟩
      haveI : Infinite ↑A := Set.infinite_coe_iff.mpr hA
      haveI : Finite ↑(S : Set (Graphon α μ)) := S.finite_toSet.to_subtype
      obtain ⟨⟨V, hVS⟩, hV_inf⟩ := Finite.exists_infinite_fiber g'
      refine ⟨Subtype.val '' (g' ⁻¹' {⟨V, hVS⟩}), V, ?_, ?_, ?_⟩
      · rintro _ ⟨⟨_, hn⟩, _, rfl⟩; exact hn
      · exact (Set.infinite_coe_iff.mp hV_inf).image Subtype.val_injective.injOn
      · rintro _ ⟨⟨n, _⟩, hmem, rfl⟩
        have : g n = V := by simpa [g'] using hmem
        rw [← this]; exact hg_dist n
    choose rB rV hrBV using h_refine
    let build : ℕ → { S : Set ℕ // S.Infinite } :=
      Nat.rec ⟨I_k 0, hI_inf 0⟩ fun k prev =>
        ⟨rB prev.1 prev.2 (k + 1), (hrBV prev.1 prev.2 (k + 1)).2.1⟩
    let J := fun k => (build k).1
    let C : ℕ → Graphon α μ := fun k =>
      match k with
      | 0 => V_k 0
      | k + 1 => rV (build k).1 (build k).2 (k + 1)
    exact ⟨J, C, fun k => (build k).2,
      fun k => (hrBV (build k).1 (build k).2 (k + 1)).1,
      fun k n hn => by
        cases k with
        | zero => exact hI_close 0 n hn
        | succ k => exact (hrBV (build k).1 (build k).2 (k + 1)).2.2 n hn⟩
  obtain ⟨J, C, hJ_inf, hJ_nest, hJ_close⟩ := h_nested
  have h_pick : ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, φ k ∈ J k := by
    have h_exists : ∀ (k : ℕ) (bound : ℕ), ∃ n ∈ J k, n > bound :=
      fun k bound => (hJ_inf k).exists_gt bound
    choose next h_next_mem h_next_gt using h_exists
    refine ⟨fun k => Nat.rec (next 0 0) (fun k prev => next (k + 1) prev) k, ?_, ?_⟩
    ·
      intro a b hab
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases hab' : a = b
        · subst hab'; simp; exact h_next_gt _ _
        · calc Nat.rec (next 0 0) (fun k prev => next (k + 1) prev) a
              < Nat.rec (next 0 0) (fun k prev => next (k + 1) prev) b := ih (by omega)
            _ ≤ next (b + 1) (Nat.rec (next 0 0) (fun k prev => next (k + 1) prev) b) :=
                Nat.le_of_lt (h_next_gt _ _)
    ·
      intro k; induction k with
      | zero => exact h_next_mem 0 0
      | succ k _ => exact h_next_mem (k + 1) _
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := h_pick
  refine ⟨φ, hφ_mono, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 / (N + 1 : ℝ) < ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    exact ⟨N, by
      have hNp : (0 : ℝ) < ↑N + 1 := by positivity
      rw [div_lt_iff₀ hNp]
      have h1 : 2 < ε * (↑N : ℝ) := by rw [div_lt_iff₀ hε] at hN; linarith
      linarith⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  simp only [Function.comp_apply]
  have hJ_nest_trans : ∀ {a b : ℕ}, b ≤ a → J a ⊆ J b := by
    intro a b h
    induction h with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hJ_nest _).trans ih
  have hm_mem : φ m ∈ J N := hJ_nest_trans hm (hφ_mem m)
  have hn_mem : φ n ∈ J N := hJ_nest_trans hn (hφ_mem n)
  calc cutDistance (W (φ m)) (W (φ n))
      ≤ cutDistance (W (φ m)) (C N) + cutDistance (C N) (W (φ n)) :=
        cutDistance_triangle _ _ _
    _ ≤ 1 / (↑N + 1) + 1 / (↑N + 1) := by
        have h1 := hJ_close N (φ m) hm_mem
        have h2 : cutDistance (C N) (W (φ n)) ≤ 1 / (↑N + 1) := by
          rw [cutDistance_symm]; exact hJ_close N (φ n) hn_mem
        exact add_le_add h1 h2
    _ = 2 / (↑N + 1) := by ring
    _ < ε := hN
end Compactness
section WeightStability
variable [IsProbabilityMeasure μ] [StandardBorelSpace α] [NullSingletonClass μ]
theorem cutDistance_step_weight_le {K : ℕ}
    (P Q : MeasurablePartition α μ)
    (c_P c_Q : Set α → Set α → ℝ)
    (hc_P_symm : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c_P S T = c_P T S)
    (hc_P_mem : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c_P S T ∈ Set.Icc 0 1)
    (hc_Q_symm : ∀ S ∈ Q.parts, ∀ T ∈ Q.parts, c_Q S T = c_Q T S)
    (hc_Q_mem : ∀ S ∈ Q.parts, ∀ T ∈ Q.parts, c_Q S T ∈ Set.Icc 0 1)
    (ι_P : Fin K → Set α) (ι_Q : Fin K → Set α)
    (hι_P : ∀ i, ι_P i ∈ P.parts) (hι_Q : ∀ i, ι_Q i ∈ Q.parts)
    (hι_P_inj : Function.Injective ι_P) (hι_Q_inj : Function.Injective ι_Q)
    (hι_P_surj : ∀ S ∈ P.parts, ∃ i, ι_P i = S)
    (hι_Q_surj : ∀ S ∈ Q.parts, ∃ i, ι_Q i = S)
    (h_coeff_eq : ∀ i j : Fin K, c_P (ι_P i) (ι_P j) = c_Q (ι_Q i) (ι_Q j)) :
    cutDistance (mkStepGraphon P c_P hc_P_symm hc_P_mem)
               (mkStepGraphon Q c_Q hc_Q_symm hc_Q_mem) ≤
      2 * ∑ i : Fin K, |(μ (ι_P i)).toReal - (μ (ι_Q i)).toReal| := by
  set W_P := mkStepGraphon P c_P hc_P_symm hc_P_mem with hW_P_def
  set W_Q := mkStepGraphon Q c_Q hc_Q_symm hc_Q_mem with hW_Q_def
  have h_matched : ∀ i : Fin K, ∃ (MP_i MQ_i : Set α),
      MeasurableSet MP_i ∧ MeasurableSet MQ_i ∧
      MP_i ⊆ ι_P i ∧ MQ_i ⊆ ι_Q i ∧
      μ MP_i = min (μ (ι_P i)) (μ (ι_Q i)) ∧
      μ MQ_i = min (μ (ι_P i)) (μ (ι_Q i)) := by
    intro i
    have hP_meas := P.measurableSet_part (hι_P i)
    have hQ_meas := Q.measurableSet_part (hι_Q i)
    obtain ⟨MP_i, hMP_m, hMP_s, hMP_e⟩ :=
      exists_measurable_subset_of_measure (μ := μ) hP_meas (min_le_left _ _)
    obtain ⟨MQ_i, hMQ_m, hMQ_s, hMQ_e⟩ :=
      exists_measurable_subset_of_measure (μ := μ) hQ_meas (min_le_right _ _)
    exact ⟨MP_i, MQ_i, hMP_m, hMQ_m, hMP_s, hMQ_s, hMP_e, hMQ_e⟩
  choose M_P M_Q hM_P_meas hM_Q_meas hM_P_sub hM_Q_sub hM_P_eq hM_Q_eq using h_matched
  have h_align : ∃ (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ),
      ∀ i : Fin K, ∀ᵐ x ∂μ, x ∈ M_Q i → e x ∈ M_P i := by
    classical
    let good : Finset (Fin K) := Finset.univ.filter (fun i => μ (M_Q i) ≠ 0)
    have h_good_pos : ∀ i ∈ good, μ (M_Q i) ≠ 0 := by
      intro i hi; exact (Finset.mem_filter.mp hi).2
    have h_good_pos_P : ∀ i ∈ good, μ (M_P i) ≠ 0 := by
      intro i hi
      have := (Finset.mem_filter.mp hi).2
      rw [hM_Q_eq] at this; rw [hM_P_eq]; exact this
    let eG := good.orderIsoOfFin rfl
    let src : Fin good.card → Set α := fun j => M_Q (eG j).val
    let tgt : Fin good.card → Set α := fun j => M_P (eG j).val
    have heG_good : ∀ j : Fin good.card, (eG j).val ∈ good := fun j => (eG j).prop
    have h_meas_eq : ∀ j : Fin good.card, μ (src j) = μ (tgt j) := by
      intro j; show μ (M_Q (eG j).val) = μ (M_P (eG j).val)
      rw [hM_Q_eq, hM_P_eq]
    have h_idx_ne_of_ne : ∀ j₁ j₂ : Fin good.card, j₁ ≠ j₂ →
        (eG j₁).val ≠ (eG j₂).val := by
      intro j₁ j₂ h_ne h_same
      exact h_ne (eG.injective (Subtype.ext h_same))
    have hsrc_inj : Function.Injective src := by
      intro j₁ j₂ (h_eq : M_Q (eG j₁).val = M_Q (eG j₂).val)
      by_contra h_ne
      have h_disj_Q : Disjoint (ι_Q (eG j₁).val) (ι_Q (eG j₂).val) :=
        Q.pairwiseDisjoint (hι_Q _) (hι_Q _)
          (fun h => h_idx_ne_of_ne j₁ j₂ h_ne (hι_Q_inj h))
      have h_disj_MQ : Disjoint (M_Q (eG j₁).val) (M_Q (eG j₂).val) :=
        h_disj_Q.mono (hM_Q_sub _) (hM_Q_sub _)
      have h_self_disj : Disjoint (M_Q (eG j₁).val) (M_Q (eG j₁).val) :=
        h_eq ▸ h_disj_MQ
      have : M_Q (eG j₁).val = ∅ :=
        Set.eq_empty_of_forall_notMem (fun x hx => Set.disjoint_left.mp h_self_disj hx hx)
      exact h_good_pos _ (heG_good j₁) (by rw [this, measure_empty])
    have htgt_inj : Function.Injective tgt := by
      intro j₁ j₂ (h_eq : M_P (eG j₁).val = M_P (eG j₂).val)
      by_contra h_ne
      have h_disj_P : Disjoint (ι_P (eG j₁).val) (ι_P (eG j₂).val) :=
        P.pairwiseDisjoint (hι_P _) (hι_P _)
          (fun h => h_idx_ne_of_ne j₁ j₂ h_ne (hι_P_inj h))
      have h_disj_MP : Disjoint (M_P (eG j₁).val) (M_P (eG j₂).val) :=
        h_disj_P.mono (hM_P_sub _) (hM_P_sub _)
      have h_self_disj : Disjoint (M_P (eG j₁).val) (M_P (eG j₁).val) :=
        h_eq ▸ h_disj_MP
      have : M_P (eG j₁).val = ∅ :=
        Set.eq_empty_of_forall_notMem (fun x hx => Set.disjoint_left.mp h_self_disj hx hx)
      exact h_good_pos_P _ (heG_good j₁) (by rw [this, measure_empty])
    let waste_src := Set.univ \ ⋃ j : Fin good.card, src j
    have h_waste_src_meas : MeasurableSet waste_src :=
      MeasurableSet.univ.diff (MeasurableSet.iUnion (fun j => hM_Q_meas _))
    let P_src : MeasurablePartition α μ := {
      parts := insert waste_src (Finset.univ.image src)
      measurable_parts := by
        intro S hS
        rw [Finset.mem_insert] at hS
        rcases hS with rfl | hS'
        · exact h_waste_src_meas
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS'
          exact hM_Q_meas _
      pairwiseDisjoint := by
        intro S hS T hT hST
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hS hT
        rw [Function.onFun_apply, id, id]
        rcases hS with rfl | ⟨j₁, rfl⟩ <;> rcases hT with rfl | ⟨j₂, rfl⟩
        · exact absurd rfl hST
        · exact Set.disjoint_sdiff_left.mono_right (Set.subset_iUnion _ j₂)
        · exact (Set.disjoint_sdiff_left.mono_right (Set.subset_iUnion _ j₁)).symm
        · have hj_ne : j₁ ≠ j₂ := fun h => hST (congrArg src h)
          have h_disj_Q : Disjoint (ι_Q (eG j₁).val) (ι_Q (eG j₂).val) :=
            Q.pairwiseDisjoint (hι_Q _) (hι_Q _)
              (fun h => h_idx_ne_of_ne j₁ j₂ hj_ne (hι_Q_inj h))
          exact h_disj_Q.mono (hM_Q_sub _) (hM_Q_sub _)
      ae_covers := by
        apply Filter.Eventually.of_forall; intro x
        by_cases hx : x ∈ ⋃ j : Fin good.card, src j
        · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
          exact ⟨src j, Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hxj⟩
        · exact ⟨waste_src, Finset.mem_insert_self _ _,
            Set.mem_sdiff_of_mem (Set.mem_univ _) hx⟩
    }
    let waste_tgt := Set.univ \ ⋃ j : Fin good.card, tgt j
    have h_waste_tgt_meas : MeasurableSet waste_tgt :=
      MeasurableSet.univ.diff (MeasurableSet.iUnion (fun j => hM_P_meas _))
    let P_tgt : MeasurablePartition α μ := {
      parts := insert waste_tgt (Finset.univ.image tgt)
      measurable_parts := by
        intro S hS
        rw [Finset.mem_insert] at hS
        rcases hS with rfl | hS'
        · exact h_waste_tgt_meas
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS'
          exact hM_P_meas _
      pairwiseDisjoint := by
        intro S hS T hT hST
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hS hT
        rw [Function.onFun_apply, id, id]
        rcases hS with rfl | ⟨j₁, rfl⟩ <;> rcases hT with rfl | ⟨j₂, rfl⟩
        · exact absurd rfl hST
        · exact Set.disjoint_sdiff_left.mono_right (Set.subset_iUnion _ j₂)
        · exact (Set.disjoint_sdiff_left.mono_right (Set.subset_iUnion _ j₁)).symm
        · have hj_ne : j₁ ≠ j₂ := fun h => hST (congrArg tgt h)
          have h_disj_P : Disjoint (ι_P (eG j₁).val) (ι_P (eG j₂).val) :=
            P.pairwiseDisjoint (hι_P _) (hι_P _)
              (fun h => h_idx_ne_of_ne j₁ j₂ hj_ne (hι_P_inj h))
          exact h_disj_P.mono (hM_P_sub _) (hM_P_sub _)
      ae_covers := by
        apply Filter.Eventually.of_forall; intro x
        by_cases hx : x ∈ ⋃ j : Fin good.card, tgt j
        · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
          exact ⟨tgt j, Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hxj⟩
        · exact ⟨waste_tgt, Finset.mem_insert_self _ _,
            Set.mem_sdiff_of_mem (Set.mem_univ _) hx⟩
    }
    have hsrc_mem : ∀ j, src j ∈ P_src.parts :=
      fun j => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have htgt_mem : ∀ j, tgt j ∈ P_tgt.parts :=
      fun j => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    obtain ⟨e, he, h_good_align⟩ := MeasurePreserving.exists_controlled_cell_alignment
      P_src P_tgt src tgt hsrc_mem htgt_mem hsrc_inj htgt_inj h_meas_eq
    refine ⟨e, he, fun i => ?_⟩
    by_cases hi : i ∈ good
    ·
      have hj : ∃ j : Fin good.card, (eG j).val = i := by
        exact ⟨eG.symm ⟨i, hi⟩, by simp [OrderIso.apply_symm_apply]⟩
      obtain ⟨j, hj_val⟩ := hj
      have h_src_j : src j = M_Q i := by show M_Q (eG j).val = M_Q i; rw [hj_val]
      have h_tgt_j : tgt j = M_P i := by show M_P (eG j).val = M_P i; rw [hj_val]
      have := h_good_align j
      rw [h_src_j, h_tgt_j] at this
      exact this
    ·
      have hi_zero : μ (M_Q i) = 0 := by
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
      have : (M_Q i)ᶜ ∈ ae μ := by rw [mem_ae_iff]; simpa using hi_zero
      filter_upwards [this] with x hx h_abs
      exact absurd h_abs hx
  obtain ⟨e, he, h_cell⟩ := h_align
  set E_Q := Set.univ \ ⋃ i, M_Q i with hE_Q_def
  have hE_Q_meas : MeasurableSet E_Q :=
    MeasurableSet.univ.diff (MeasurableSet.iUnion (fun i => hM_Q_meas i))
  have h_cd_le : cutDistance W_P W_Q ≤
      cutNormDiff (pullback W_P (⇑e) he) (pullback W_Q id (MeasurePreserving.id μ)) := by
    unfold cutDistance
    apply csInf_le
    · use 0; intro d ⟨φ, ψ, hφ, hψ, hd⟩; rw [hd]; exact cutNormDiff_nonneg _ _
    · exact ⟨⇑e, id, he, MeasurePreserving.id μ, rfl⟩
  rw [pullback_id] at h_cd_le
  have h_agree : ∀ᵐ p ∂(μ.prod μ), p.1 ∉ E_Q → p.2 ∉ E_Q →
      (pullback W_P (⇑e) he).toAEEqFun p = W_Q.toAEEqFun p := by
    have h_pb := pullback_ae W_P (⇑e) he
    have h_P_ae : ∀ᵐ q ∂(μ.prod μ),
        W_P.toAEEqFun q = mkStepFun P c_P q :=
      AEEqFun.coeFn_mk (mkStepFun P c_P) (mkStepFun_measurable P c_P).aestronglyMeasurable
    have h_P_lifted : ∀ᵐ p ∂(μ.prod μ),
        W_P.toAEEqFun (e p.1, e p.2) = mkStepFun P c_P (e p.1, e p.2) := by
      exact (SymmKernel.measurePreserving_prodMap_self he).quasiMeasurePreserving.ae h_P_ae
    have h_Q_ae : ∀ᵐ p ∂(μ.prod μ),
        W_Q.toAEEqFun p = mkStepFun Q c_Q p :=
      AEEqFun.coeFn_mk (mkStepFun Q c_Q) (mkStepFun_measurable Q c_Q).aestronglyMeasurable
    have h_cell_fst : ∀ i, ∀ᵐ p ∂(μ.prod μ), p.1 ∈ M_Q i → e p.1 ∈ M_P i :=
      fun i => QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (h_cell i)
    have h_cell_snd : ∀ i, ∀ᵐ p ∂(μ.prod μ), p.2 ∈ M_Q i → e p.2 ∈ M_P i :=
      fun i => QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (h_cell i)
    have h_cell_all_fst : ∀ᵐ p ∂(μ.prod μ), ∀ i, p.1 ∈ M_Q i → e p.1 ∈ M_P i := by
      rw [Filter.eventually_all]; exact h_cell_fst
    have h_cell_all_snd : ∀ᵐ p ∂(μ.prod μ), ∀ i, p.2 ∈ M_Q i → e p.2 ∈ M_P i := by
      rw [Filter.eventually_all]; exact h_cell_snd
    filter_upwards [h_pb, h_P_lifted, h_Q_ae, h_cell_all_fst, h_cell_all_snd]
      with p h_pb_p h_P_p h_Q_p h_e_fst h_e_snd
    intro h1_not h2_not
    have h1_in : p.1 ∈ ⋃ i, M_Q i := by
      simp only [hE_Q_def, Set.mem_sdiff, Set.mem_univ, true_and, not_not] at h1_not
      exact h1_not
    have h2_in : p.2 ∈ ⋃ i, M_Q i := by
      simp only [hE_Q_def, Set.mem_sdiff, Set.mem_univ, true_and, not_not] at h2_not
      exact h2_not
    rw [Set.mem_iUnion] at h1_in h2_in
    obtain ⟨i, hi⟩ := h1_in
    obtain ⟨j, hj⟩ := h2_in
    have he_fst : e p.1 ∈ M_P i := h_e_fst i hi
    have he_snd : e p.2 ∈ M_P j := h_e_snd j hj
    rw [h_pb_p, h_P_p]
    rw [mkStepFun_eq_at P c_P (hι_P i) (hι_P j)
        (Set.mem_prod.mpr ⟨hM_P_sub i he_fst, hM_P_sub j he_snd⟩)]
    rw [h_Q_p, mkStepFun_eq_at Q c_Q (hι_Q i) (hι_Q j)
        (Set.mem_prod.mpr ⟨hM_Q_sub i hi, hM_Q_sub j hj⟩)]
    exact h_coeff_eq i j
  have h_strip := cutNormDiff_le_of_ae_agree_off_strip
    (pullback W_P (⇑e) he) W_Q E_Q hE_Q_meas h_agree
  suffices h_waste : (μ E_Q).toReal ≤ ∑ i : Fin K, |(μ (ι_P i)).toReal - (μ (ι_Q i)).toReal| by
    linarith [h_cd_le, h_strip]
  have h_EQ_bound : μ E_Q ≤ ∑ i : Fin K, (μ (ι_Q i) - μ (M_Q i)) := by
    have h_sub : E_Q ⊆ (Set.univ \ ⋃ i, ι_Q i) ∪ ⋃ i, (ι_Q i \ M_Q i) := by
      intro x hx
      rw [hE_Q_def, Set.mem_sdiff] at hx
      by_cases hx_union : x ∈ ⋃ i, ι_Q i
      · right
        rw [Set.mem_iUnion] at hx_union ⊢
        obtain ⟨i, hi⟩ := hx_union
        exact ⟨i, hi, fun hmq => hx.2 (Set.mem_iUnion.mpr ⟨i, hmq⟩)⟩
      · exact Or.inl ⟨hx.1, hx_union⟩
    calc μ E_Q ≤ μ ((Set.univ \ ⋃ i, ι_Q i) ∪ ⋃ i, (ι_Q i \ M_Q i)) := measure_mono h_sub
      _ ≤ μ (Set.univ \ ⋃ i, ι_Q i) + μ (⋃ i, (ι_Q i \ M_Q i)) := measure_union_le _ _
      _ = 0 + μ (⋃ i, (ι_Q i \ M_Q i)) := by
          congr 1
          apply le_antisymm _ (zero_le)
          have h_eq : ⋃ i, ι_Q i = ⋃ S ∈ Q.parts, S := by
            ext x; simp only [Set.mem_iUnion, Set.mem_iUnion]; constructor
            · rintro ⟨i, hi⟩; exact ⟨ι_Q i, hι_Q i, hi⟩
            · rintro ⟨S, hS, hx⟩; obtain ⟨i, hi⟩ := hι_Q_surj S hS; exact ⟨i, hi ▸ hx⟩
          rw [h_eq]
          have h_compl_null : μ {x | ¬∃ S ∈ Q.parts, x ∈ S} = 0 := by
            have h_ae := Q.ae_covers; rwa [ae_iff] at h_ae
          calc μ (Set.univ \ ⋃ S ∈ Q.parts, S)
              ≤ μ {x | ¬∃ S ∈ Q.parts, x ∈ S} := by
                apply measure_mono; intro x hx
                simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_setOf_eq] at hx ⊢
                exact fun ⟨S, hS, hxS⟩ => hx.2 ⟨S, hS, hxS⟩
              _ = 0 := h_compl_null
      _ ≤ ∑ i : Fin K, μ (ι_Q i \ M_Q i) := by
          rw [zero_add]
          calc μ (⋃ i, (ι_Q i \ M_Q i))
              ≤ ∑' i, μ (ι_Q i \ M_Q i) := measure_iUnion_le _
            _ = ∑ i : Fin K, μ (ι_Q i \ M_Q i) :=
                tsum_eq_sum (fun i hi => absurd (Finset.mem_univ i) hi)
      _ = ∑ i : Fin K, (μ (ι_Q i) - μ (M_Q i)) := by
          congr 1; ext i
          rw [measure_sdiff (hM_Q_sub i) (hM_Q_meas i).nullMeasurableSet (measure_ne_top μ _)]
  have h_ne_top : ∀ i : Fin K, μ (ι_Q i) ≠ ⊤ := fun i => measure_ne_top μ _
  have h_M_ne_top : ∀ i : Fin K, μ (M_Q i) ≠ ⊤ := fun i => measure_ne_top μ _
  have h_diff_le : ∀ i : Fin K, μ (M_Q i) ≤ μ (ι_Q i) :=
    fun i => measure_mono (hM_Q_sub i)
  have h_sum_ne_top : ∑ i : Fin K, (μ (ι_Q i) - μ (M_Q i)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
    calc ∑ i : Fin K, (μ (ι_Q i) - μ (M_Q i))
        ≤ ∑ i : Fin K, μ (ι_Q i) :=
          Finset.sum_le_sum (fun i _ => tsub_le_self)
      _ ≤ μ Set.univ := by
          have h_disj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) ι_Q :=
            fun i _ j _ hij => Q.pairwiseDisjoint (hι_Q i) (hι_Q j)
              (fun h => hij (hι_Q_inj h))
          have h_meas : ∀ i ∈ (Finset.univ : Finset (Fin K)), MeasurableSet (ι_Q i) :=
            fun i _ => Q.measurableSet_part (hι_Q i)
          rw [← measure_biUnion_finset h_disj h_meas]
          exact measure_mono (Set.subset_univ _)
  calc (μ E_Q).toReal
      ≤ (∑ i : Fin K, (μ (ι_Q i) - μ (M_Q i))).toReal :=
        ENNReal.toReal_mono h_sum_ne_top h_EQ_bound
    _ = ∑ i : Fin K, (μ (ι_Q i) - μ (M_Q i)).toReal := by
        rw [ENNReal.toReal_sum (fun i _ => ENNReal.sub_ne_top (h_ne_top i))]
    _ = ∑ i : Fin K, ((μ (ι_Q i)).toReal - (μ (M_Q i)).toReal) := by
        congr 1; ext i
        exact ENNReal.toReal_sub_of_le (h_diff_le i) (h_ne_top i)
    _ ≤ ∑ i : Fin K, |(μ (ι_P i)).toReal - (μ (ι_Q i)).toReal| := by
        apply Finset.sum_le_sum; intro i _
        rcases le_total (μ (ι_P i)) (μ (ι_Q i)) with h_le | h_le
        ·
          rw [hM_Q_eq i, min_eq_left h_le]
          have h_le_r := ENNReal.toReal_mono (h_ne_top i) h_le
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_le_r)]
        ·
          rw [hM_Q_eq i, min_eq_right h_le, sub_self]
          exact abs_nonneg _
end WeightStability
end Graphon
end
